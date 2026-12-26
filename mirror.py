"""Challenge client. Local by default. Only --track and --submit write to GitHub."""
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


def key(case):
    return case if case.startswith("R") else "C"+case[1:]


class Claim(activity.Reservation):
    def __init__(self,case,total,lab=ris):
        self.scope = lab.SCOPE
        self.label = key(case)
        super().__init__(quest.github,lab.TASK,list(lab.LIMITS).index(case)+1,total)

    def key(self):
        return self.task,self.label

    def payload(self,state):
        return dict(body=f"SNRQ1 | {self.task} | {self.scope} {self.seed} | {self.done}/{self.total} | {state}")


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


def choose(args,records,claims,lab=ris):
    options = [c for c in lab.LIMITS if (not args.case or args.case==c)
               and (lab.TASK,key(c)) not in claims]
    random.Random(args.seed).shuffle(options)
    preferred=getattr(lab,"PREFERRED",lab.LIMITS)
    options.sort(key=lambda c:(c not in preferred,sum(r["case"]==c for r in records)))
    return next((c for c in options if lab.available(c,records)),None)


def submit(x,agent,wait,session,lab=ris):
    if getattr(lab,"FROZEN",False):
        return dict(status="frozen",submitted=False)
    msg = lab.payload(x)
    user = quest.github("user")
    uid,_ = actor(user)
    items = quest.inbox()
    n = max((r["number"] for r in items),default=0)+1
    rec = lab.ledger(items+[dict(msg,number=n,user=user)])[1][str(n)]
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


def main(lab=ris,searcher=search):
    cli = argparse.ArgumentParser(description=lab.__doc__)
    cli.add_argument("--role",choices=["auto","challenger"],default="auto")
    cli.add_argument("--case",choices=list(lab.LIMITS))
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
    if not (1<=args.trials<=lab.MAX_TRIALS and 0<=args.seed<2**32 and 0<=args.wait<=600):
        cli.error(f"Use 1..{lab.MAX_TRIALS} trials, uint32 seed and 0..600 seconds")
    if args.agent is not None and not args.submit:
        cli.error("--agent requires --submit")
    if args.replay:
        if args.track or args.submit or args.check or args.live:
            cli.error("Reference replay is local only")
        demo=lab.manifest([])["demo"]
        if hasattr(lab,"comparison"):
            demo=dict(demo,robust=lab.comparison(lab.DEMO))
        print(json.dumps(demo))
        return
    if args.check:
        if args.track:
            cli.error("Tracking is for new searches")
        with args.check.open("rb") as f:
            raw = f.read(1025)
        if len(raw)>1024:
            raise ValueError("Use at most 1024 bytes")
        x = json.loads(raw.decode("utf-8-sig"),object_pairs_hook=read_object)
        lab.validate(x)
        if args.role not in ("auto",x["role"]) or args.case and args.case!=x["case"]:
            cli.error("Candidate does not match selected role or case")
    live = args.live or args.track or args.submit
    from challenge_ledger import ranked
    records = ranked(lab.ledger(quest.inbox())[0]) if live else []
    session = None
    ok = False
    try:
        if not args.check:
            claims = activity.active(quest.github) if args.track else {}
            case = choose(args,records,claims,lab)
            if not case:
                print(json.dumps(dict(status="no_eligible_target",submitted=False)))
                return
            print(json.dumps(dict(role="challenger",case=case,seed=args.seed,trials=args.trials)),flush=True)
            if args.track:
                session = Claim(case,args.trials,lab)
                session.acquire()
            x = searcher(case,args.trials,args.seed,records,session)
            if not x:
                print(json.dumps(dict(status="not_improved",submitted=False)))
                ok = True
                return
        result = lab.challenge(x)
        print(json.dumps(x,separators=(",",":")))
        if hasattr(lab,"comparison"):
            result=dict(result,comparison=lab.comparison(x),benchmark=lab.reference(x["case"]))
        print(json.dumps(dict(result,unit=lab.UNIT)))
        if args.submit:
            status = submit(x,args.agent,args.wait,session,lab)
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
