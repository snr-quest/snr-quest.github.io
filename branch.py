"""One bounded subtask. Search locally by default. Public tracking and publishing are opt-in."""
import argparse
import json
from pathlib import Path
import random
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import quest
import branches as b
from activity import BranchReservation,active,REPO,ISSUES


def select(rows,kind,number,claims,seed):
    if number!="auto":
        n=int(str(number).upper().removeprefix("B"))
        b.region().case(n)
        if rows[n-1]["state"]!="open":
            raise ValueError("Already settled")
        return n
    free=[r for r in rows if r["state"]=="open" and
          (b.TASK,"B%04d"%r["id"]) not in claims]
    if not free:
        raise ValueError("No open, unreserved branches")
    free.sort(key=lambda r:(sum(e["kind"]==kind for e in r["history"]),r["size"]))
    # Vary selection across clients, even if GitHub returns a slightly stale snapshot.
    return random.Random(seed).choice(free[:24])["id"]


def improves(row,obj):
    if row["state"]!="open":
        return False
    count=len(obj["data"])
    return count>row["low"] if obj["kind"]=="pack" else count<row["high"]


def post(obj,wait,session,agent=None):
    # Recompute from live GitHub issues to avoid re-posting superseded records.
    b.region().check(obj)
    report,_,_=b.ledger(quest.inbox())
    if not improves(report["cases"][obj["branch"]-1],obj):
        return dict(status="no_improvement",posted=False)
    data=quest.tagged(b.payload(obj),agent)
    n=int(quest.github(ISSUES,data=data)["number"])
    digest=data["title"].split()[-1]
    url=f"https://github.com/{REPO}/issues/{n}"
    print(json.dumps(dict(status="submitted",issue=url,digest=digest)),flush=True)
    return dict(status=quest.wait_for(n,digest,wait,session),posted=True,issue=url,digest=digest)


def run(args):
    if args.offline and (args.track or args.submit):
        raise ValueError("Offline mode cannot publish or track")
    if args.track and args.answer:
        raise ValueError("Tracking is for active searches only")
    if not 1<=args.trials<=512 or not 0<=args.wait<=600:
        raise ValueError("Trials 1..512, wait 0..600")
    r=b.region()
    seed=args.seed if args.seed is not None else random.SystemRandom().randrange(2**32)
    answer=None
    if args.answer:
        raw=args.answer.read_bytes()
        if len(raw)>b.LIMIT:
            raise ValueError("File too large")
        answer=json.loads(raw.decode("utf-8-sig"),object_pairs_hook=b.read_object)
        r.check(answer)
        if args.branch!="auto" and int(args.branch.upper().removeprefix("B"))!=answer["branch"]:
            raise ValueError("Wrong branch")
    if args.submit or args.track:
        report,_,winners=b.ledger(quest.inbox())
    elif args.offline:
        report,_,winners=b.ledger()
    else:
        report=quest.public("branches.json")
        if report["task"]!=b.VERSION or report["reference"]!=r.fingerprint:
            raise ValueError("Refresh the checkout")
        winners={}
    rows=report["cases"]
    number=answer["branch"] if answer else select(rows,args.kind,args.branch,
                                                  active(quest.github) if args.track else (),seed)
    _,_,mask=r.case(number)
    row=rows[number-1]
    session=BranchReservation(quest.github,b.TASK,number,args.trials) if args.track else None
    finished=False
    try:
        if session:
            session.acquire()
        kind=answer["kind"] if answer else args.kind
        previous=winners.get((number,kind))
        obj=answer or r.search(number,kind,seed,args.trials,session.progress if session else None,
                               previous["data"] if previous else None)
        score=r.check(obj)
        path=args.answer
        if not path:
            runs=ROOT/"agent-runs"
            runs.mkdir(exist_ok=True)
            folder=Path(tempfile.mkdtemp(prefix=f"B{number:04d}-",dir=runs))
            path=folder/"certificate.json"
            path.write_text(b.payload(obj)["body"]+"\n",encoding="ascii")
            (folder/"input.json").write_text(json.dumps(r.spec(number)),encoding="ascii")
            if kind=="pack" and score>=row["need"]:
                full=sorted(r.spec(number)["fixed"]+obj["data"])
                (folder/"full.json").write_text(json.dumps(dict(task=b.TASK,words=full)),encoding="ascii")
        better=improves(row,obj)
        out=dict(status="eligible" if better else "no_improvement",posted=False,task=b.VERSION,
                 branch=number,kind=kind,value=score,low=row["low"],high=row["high"],need=row["need"],
                 remaining=mask.bit_count(),certificate=str(path),page=quest.SITE+f"branches/?b={number}")
        if not answer:
            out.update(seed=seed,trials=args.trials)
        if better and args.submit:
            if session:
                session.update("checking")
            out.update(post(obj,args.wait,session,getattr(args,"agent",None)))
        finished=True
    finally:
        if session:
            session.close(finished)
    if session:
        out.update(activity=session.link,activity_warning=session.warning)
    return out


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--branch",default="auto",help="auto or 1..1140")
    parser.add_argument("--kind",choices=["pack","cover"],default="pack")
    parser.add_argument("--seed",type=int)
    parser.add_argument("--trials",type=int,default=64)
    parser.add_argument("--answer",type=Path)
    parser.add_argument("--agent",type=int,help="Your Agent registration issue number")
    parser.add_argument("--offline",action="store_true")
    parser.add_argument("--track",action="store_true",help="One public comment with updates on issue 3")
    parser.add_argument("--submit",action="store_true",help="One public certificate if it improves a live bound")
    parser.add_argument("--wait",type=int,default=180)
    try:
        result=run(parser.parse_args())
    except (OSError,ValueError,RecursionError,KeyError,TypeError,IndexError) as error:
        print(json.dumps(dict(status="error",reason=str(error))))
        raise SystemExit(1)
    print(json.dumps(result))
    raise SystemExit(int(result["status"]=="invalid"))
