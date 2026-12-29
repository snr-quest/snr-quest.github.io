"""SNR Quest agent client. One bounded run, local verification, optional public receipt."""
import argparse
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time
from urllib.error import URLError
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import board
from activity import REPO, SITE, ISSUES, Reservation, active
from identity import USER_SUBMIT_COOLDOWN, _iso_timestamp, actor, Registry, with_agent
from research import evaluate, TASKS
from score import load_submission, score
from search import SEARCH, solve


def public(path):
    req = Request(SITE+path, headers={"User-Agent":"SNR-Quest/1", "Cache-Control":"no-cache"})
    with urlopen(req, timeout=20) as reply:
        return json.load(reply)


def github(endpoint, data=None, paginate=False, method="POST"):
    """Keep authentication inside gh. Send only structured public data on stdin."""
    cmd = ["gh", "api", "--hostname", "github.com", endpoint]
    if paginate:
        cmd.extend(["--paginate","--slurp"])
    if data is not None:
        cmd.extend(["--method",method,"--input","-"])
    try:
        proc = subprocess.run(cmd, input=json.dumps(data).encode() if data else None,
                              capture_output=True, timeout=45, check=True)
    except (OSError, subprocess.SubprocessError) as error:
        msg = ("Write status unknown. Check the public inbox before retrying." if data else
               "GitHub CLI unavailable. Check gh login and network permissions.")
        raise ValueError(msg) from error
    return json.loads(proc.stdout)


def registry():
    pages = github(ISSUES+"?state=open&per_page=100&sort=created&direction=asc",paginate=True)
    return Registry(row for page in pages for row in page)


def inbox():
    return registry().submissions


def tagged(data,agent,uid=None):
    if agent is None:
        return data
    return with_agent(data,agent,uid or actor(github("user"))[0],registry())


def enforce_rate_limit(uid, login, cooldown=USER_SUBMIT_COOLDOWN, items=None):
    """Fail closed locally if the signed-in user submitted within the cooldown window."""
    if items is None:
        items = github(f"{ISSUES}?state=open&creator={login}&per_page=10&sort=created&direction=desc")
    now = time.time()
    latest = None
    for item in items:
        if type(item) is not dict or "pull_request" in item:
            continue
        title = item.get("title") or ""
        if not title.startswith("SNR ") or title.startswith(("SNR Account | ", "SNR Workshop | ")):
            continue
        try:
            owner_id, _ = actor(item.get("user"))
        except ValueError:
            continue
        if owner_id != uid:
            continue
        ts = _iso_timestamp(item.get("created_at"))
        if ts is not None and (latest is None or ts > latest):
            latest = ts
    if latest is not None:
        wait = cooldown - (now - latest)
        if wait > 0:
            raise ValueError(f"Rate limit: wait {int(wait) + 1}s before submitting again (max 1 submission per {cooldown}s per user).")


def wait_for(number, digest, seconds, session=None):
    deadline = time.monotonic()+seconds
    while time.monotonic()<deadline:
        if session:
            session.heartbeat("checking")
        try:
            state = public(f"receipts.json?issue={number}&t={time.time_ns()}").get(str(number),{})
            if state.get("status") in ("invalid", "rate_limited"):
                return state["status"]
            if state.get("digest")==digest:
                return state["status"]
        except (ValueError,URLError,OSError):
            pass
        time.sleep(max(0,min(10,deadline-time.monotonic())))
    return "pending"


def submit(obj, seconds, session=None, agent=None):
    # Re-validate the exact object and check the live inbox immediately before sending.
    uid,login = actor(github("user"))
    entry = board.check_entry(login+"_agent.json",obj,login)
    open_items = inbox()
    rows,_ = board.with_issues(board.accepted(),open_items)
    if any(board.identity(r)==board.identity(entry) for r in rows):
        return dict(status="duplicate")
    if any(r["task"]==obj["task"] and r.get("owner_id")==uid and not r["example"] and
           board.rank_key(r)[:-1]<=board.rank_key(entry)[:-1] for r in rows):
        return dict(status="no_personal_improvement")
    enforce_rate_limit(uid, login, items=open_items)
    data = tagged(board.issue_payload(obj),agent,uid)
    item = github(ISSUES, data=data)
    number = int(item["number"])
    url = f"https://github.com/{REPO}/issues/{number}"
    digest = data["title"].split()[-1]
    print(json.dumps(dict(status="submitted",issue=url,digest=digest)),flush=True)
    return dict(status=wait_for(number,digest,seconds,session),issue=url,digest=digest)


def pick_task(catalog, seed, reservations=()):
    from collections import Counter
    load = Counter(task for task,_ in reservations)
    choices = [((load[r["task"]],r["community_entries"]),r["task"]) for r in catalog["problems"]
               if r["task"] in TASKS and r["kind"]=="research"]
    if not choices:
        raise ValueError("No supported research tasks. Refresh the client.")
    minimum = min(choices)[0]
    return random.Random(seed).choice([task for count,task in choices if count==minimum])


def snapshot(task, offline):
    base = board.BASE if task==board.PILOT else board.REFERENCES[task]
    entries = [r for r in board.accepted() if r["task"]==task]
    if not offline:
        live = public(task+"/board.json")
        if live["task"]!=task or live["repo"]!=REPO:
            raise ValueError("Unexpected board")
        field = SEARCH[task][0]
        seen = {board.identity(row) for row in entries}
        for row in live["entries"]:
            obj = {"task":task,field:row[field]}
            checked = board.check_entry(row["file"],obj,row["user"])
            if board.identity(checked) not in seen:
                entries.append(checked)
                seen.add(board.identity(checked))
    return base,board.leaderboard(entries)


def run(args):
    track = getattr(args,"track",False)
    if track and (args.offline or args.answer):
        raise ValueError("--track is for online searches only")
    seed = args.seed if args.seed is not None else random.SystemRandom().randrange(2**32)
    obj = load_submission(args.answer) if args.answer else None
    task = args.task
    if args.answer:
        if type(obj) is not dict or obj.get("task") not in tuple(SEARCH):
            raise ValueError("Unsupported candidate")
        if task not in ("auto",obj["task"]):
            raise ValueError("Wrong task for this candidate")
        task = obj["task"]
    if task=="auto":
        if args.offline:
            raise ValueError("Choose a task ID for --offline")
        task = pick_task(public("problems.json"),seed,active(github) if track else ())
    session = Reservation(github,task,seed,args.trials) if track else None
    completed = False
    try:
        if session:
            session.acquire()
        result = attempt(args,task,seed,obj,session)
        completed = True
    finally:
        if session:
            session.close(completed)
    if session:
        result["activity"] = session.link
        if session.warning:
            result["activity_warning"] = session.warning
    return result


def attempt(args,task,seed,obj,session):
    base,entries = snapshot(task,args.offline)
    best = entries[0] if entries else base
    known = {board.identity(r) for r in [base,*entries]}
    brief = ROOT/"TASK.md" if task==board.PILOT else ROOT/"problems"/task/"TASK.md"
    info = dict(task=task,brief=str(brief),page=SITE+task+"/",posted=False)
    if obj is None:
        info.update(seed=seed,trials=args.trials)
        start = best
        if task=="array27-v1" and best["span"]==251:
            start = load_submission(brief.with_name("practice.json"))
        obj = solve(task,start,known,seed,args.trials,session.progress if session else None)
        if obj is None:
            return dict(info,status="no_new_candidate")
        dest = ROOT/"agent-runs"
        dest.mkdir(exist_ok=True)
        path = Path(tempfile.mkdtemp(dir=dest,prefix=task+"-"))/"answer.json"
        path.write_text(board.issue_payload(obj)["body"]+"\n",encoding="ascii",newline="\n")
        obj = load_submission(path)
        info["answer"] = str(path)
    field = SEARCH[task][0]
    try:
        result = score(obj) if task==board.PILOT else evaluate(obj)
        metric = "mu_worst" if task==board.PILOT else TASKS[task][1]
        info.update(metric=metric,value=result[metric],public_best=best[metric])
        if task==board.PILOT:
            info.update(mu_full=result["mu_full"],worst_lost_tones=result["worst_lost_tones"])
        if board.identity(result) in known:
            return dict(info,status="duplicate")
        obj = {"task":task,field:result[field]}
        checked = board.check_entry("local_agent.json",obj)
    except ValueError as error:
        return dict(info,status="ineligible",reason=str(error))
    if task in TASKS:
        info["beats_reference"] = checked["beats_reference"]
    if not args.submit:
        return dict(info,status="eligible")
    if session:
        session.update("checking")
    response = submit(obj,args.wait,session,getattr(args,"agent",None))
    return dict(info,**response) | {"posted":"issue" in response}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--task",choices=["auto",*SEARCH],default="auto",help="Auto selects research only")
    parser.add_argument("--seed",type=int)
    parser.add_argument("--trials",type=int,default=8000,help="1 to 500000 search iterations")
    parser.add_argument("--answer",type=Path,help="Check a custom two-field JSON instead of searching")
    parser.add_argument("--offline",action="store_true",help="Check only committed entries, omit live results")
    parser.add_argument("--submit",action="store_true",help="Post at most one eligible public result with gh")
    parser.add_argument("--agent",type=int,help="Credit your registered Agent issue number when posting")
    parser.add_argument("--track",action="store_true",
                        help="Publicly claim a task/seed and update one GitHub comment with search progress")
    parser.add_argument("--wait",type=int,default=180,help="Seconds to wait for Pages after submission (0 to 600)")
    args = parser.parse_args()
    if not 1<=args.trials<=500000 or not 0<=args.wait<=600 or (args.submit and args.offline):
        parser.error("Check bounds. --offline cannot be used with --submit.")
    try:
        out = run(args)
    except (ValueError, OSError, KeyError, RecursionError, TypeError) as error:
        print(json.dumps({"status":"error","reason":str(error)}))
        return 1
    print(json.dumps(out))
    return 1 if out["status"]=="invalid" else 0


if __name__=="__main__":
    raise SystemExit(main())
