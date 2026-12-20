"""MA-007 client. Local by default. Only --track and --submit write to GitHub."""
import argparse
import json
from pathlib import Path
import random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import activity
from identity import actor
import quest
import ris
from score import read_object


def key(role,case):
    return role[0].upper()+case[1:]


class Claim(activity.Reservation):
    def __init__(self,role,case,total):
        self.label = key(role,case)
        seed = list(ris.LIMITS).index(case)+1+(4 if role=="defender" else 0)
        super().__init__(quest.github,ris.TASK,seed,total)

    def key(self):
        return self.task,self.label

    def payload(self,state):
        return dict(body=f"SNRQ1 | {self.task} | mirror {self.seed} | {self.done}/{self.total} | {state}")


def search(case,trials,seed,records=(),session=None):
    """Evaluate every contiguous sub-band in each sampled sector."""
    best = None
    choices = random.Random(seed).sample(range(31*31),trials)
    for step,index in enumerate(choices,1):
        left,right = index//31-360,index%31-270
        for x,result in ris.options(case,left,right):
            rank = result["count"],result["value"]
            if (not best or best[0]<rank) and ris.improved(x,result,records):
                best = rank,x
        if session:
            session.progress(step)
    return best[1] if best else None


def choose(args,records,uid,claims):
    def free(role,case):
        return (not args.case or args.case==case) and (ris.TASK,key(role,case)) not in claims
    if args.role!="challenger":
        for row in ris.pending(records):
            if (row["owner_id"]!=uid and free("defender",row["case"])
                    and (not args.issue or row["issue"]==args.issue)):
                return "defender",row["case"],row
        if args.role=="defender" or args.issue:
            return None
    options = [c for c in ris.LIMITS if free("challenger",c)]
    random.Random(args.seed).shuffle(options)
    options.sort(key=lambda c:sum(r["case"]==c and r["role"]=="challenger" for r in records))
    for case in options:
        if ris.available(case,records):
            return "challenger",case,None
    return None


def submit(x,agent,wait,session):
    msg = ris.payload(x)
    user = quest.github("user")
    uid,_ = actor(user)
    items = quest.inbox()
    n = max((r["number"] for r in items),default=0)+1
    rec = ris.ledger(items+[dict(msg,number=n,user=user)])[1][str(n)]
    if rec["status"]!="verified":
        return dict(status=rec["status"],submitted=False)
    tagged = quest.tagged(msg,agent,uid)
    if session:
        holder = activity.active(quest.github).get(session.key())
        if not holder or holder["id"]!=session.ident:
            raise ValueError("Lost claim. No answer posted.")
        session.update("checking")
    number = quest.github(quest.ISSUES,data=tagged)["number"]
    link = dict(issue=f"https://github.com/{quest.REPO}/issues/{number}",digest=rec["digest"])
    print(json.dumps(dict(link,status="submitted")),flush=True)
    return dict(link,status=quest.wait_for(number,rec["digest"],wait,session))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--role",choices=["auto","challenger","defender"],default="auto")
    cli.add_argument("--case",choices=list(ris.LIMITS))
    cli.add_argument("--issue",type=int,help="Defend a specific open challenge")
    cli.add_argument("--live",action="store_true",help="Read the current GitHub inbox via gh")
    cli.add_argument("--check",type=Path,help="Check a JSON submission")
    cli.add_argument("--replay",action="store_true",help="Local reference pair only")
    cli.add_argument("--trials",type=int,default=96)
    cli.add_argument("--seed",type=int,default=random.SystemRandom().randrange(2**32))
    cli.add_argument("--track",action="store_true",help="Public claim on GitHub #3")
    cli.add_argument("--submit",action="store_true",help="Open at most one qualifying Issue")
    cli.add_argument("--agent",type=int)
    cli.add_argument("--wait",type=int,default=240)
    args = cli.parse_args()
    if not (1<=args.trials<=961 and 0<=args.seed<2**32 and 0<=args.wait<=600):
        cli.error("Use 1..961 trials, uint32 seed and 0..600 seconds")
    if args.agent is not None and not args.submit:
        cli.error("--agent requires --submit")
    if args.issue is not None and (args.issue<1 or args.role=="challenger" or args.check):
        cli.error("--issue requires a positive challenge ID in defender or auto mode")
    if args.replay:
        if args.track or args.submit or args.check or args.issue or args.live:
            cli.error("Reference pair is local only")
        print(json.dumps(ris.manifest([])["demo"]))
        return
    if args.check:
        if args.track:
            cli.error("Tracking is for new searches")
        with args.check.open("rb") as f:
            raw = f.read(1025)
        if len(raw)>1024:
            raise ValueError("Use at most 1024 bytes")
        x = json.loads(raw.decode("utf-8-sig"),object_pairs_hook=read_object)
        ris.validate(x)
        if args.role not in ("auto",x["role"]) or args.case and args.case!=x["case"]:
            cli.error("Candidate does not match selected role or case")
    live = args.live or args.track or args.submit or args.issue or (args.check and x["role"]=="defender")
    records = ris.ledger(quest.inbox())[0] if live else []
    session = None
    ok = False
    try:
        if not args.check:
            uid = actor(quest.github("user"))[0] if live else None
            claims = activity.active(quest.github) if args.track else {}
            job = choose(args,records,uid,claims)
            if not job:
                print(json.dumps(dict(status="no_eligible_target",submitted=False)))
                if args.role=="defender" and not args.issue:
                    print(json.dumps(dict(local_demo_only=ris.stress(ris.DEMO))))
                return
            role,case,parent = job
            total = 21 if parent else args.trials
            print(json.dumps(dict(role=role,case=case,seed=args.seed,trials=total)),flush=True)
            if args.track:
                session = Claim(role,case,total)
                session.acquire()
            if parent:
                x = ris.defense(parent)
                if session:
                    session.progress(21)
            else:
                x = search(case,total,args.seed,records,session)
                if not x:
                    print(json.dumps(dict(status="not_improved",submitted=False)))
                    ok = True
                    return
        result = ris.evaluate(x,records)
        print(json.dumps(x,separators=(",",":")))
        print(json.dumps(dict(result,unit="mdB")))
        if args.submit:
            status = submit(x,args.agent,args.wait,session)
            print(json.dumps(status))
            if status["status"] not in ("verified","pending","not_improved","duplicate"):
                raise ValueError("Result not accepted")
        ok = True
    finally:
        if session:
            session.close(ok)


if __name__=="__main__":
    try:
        main()
    except (ValueError,RecursionError,OSError) as exc:
        raise SystemExit(str(exc)) from None
