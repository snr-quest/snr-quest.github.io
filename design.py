"""Search operating points for C-MA-003-Quadratic-Wavefront-Loss or C-MA-004-Amplitude-Phase-Shortcuts. Public operations are opt-in."""
import argparse
import json
from pathlib import Path
import random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import activity
import quest
import design_loss as lab
from score import read_object


class Claim(activity.Reservation):
    def __init__(self,task,key,total):
        super().__init__(quest.github,task,lab.cases(task).index(key)+1,total)
    def key(self):
        return self.task,lab.cases(self.task)[self.seed-1]
    def payload(self,state):
        return {"body":f"SNRQ1 | {self.task} | design {self.seed} | {self.done}/{self.total} | {state}"}


def search(key,trials,rng,claim=None):
    lo,hi = lab.BANDS[int(key[1:])]
    best,high = None,-1
    for i in range(trials):
        if i<trials//2 or not best or rng.random()<.2:
            r,s = rng.randint(lo,hi),rng.randint(-7500,7500)
        else:
            scale = rng.choice((1,10,100,500))
            r=max(lo,min(hi,best["range100"]+rng.randint(-scale,scale)))
            s=max(-7500,min(7500,best["sin10000"]+rng.randint(-scale,scale)))
        x=lab.candidate(key,r,s)
        value=lab.evaluate(x)["value"]
        if value>high:
            best,high=x,value
        if claim:
            claim.progress(i+1)
    return best


def submit(x,agent,wait,claim=None):
    msg=lab.payload(x)
    limit=lab.target(x["case"],lab.ledger(quest.inbox())[0])
    if lab.evaluate(x)["value"]<=limit:
        return dict(status="not_improved",target=limit)
    if claim:
        if activity.active(quest.github).get(claim.key(),{}).get("id")!=claim.ident:
            raise ValueError("Claim no longer active")
        claim.update("checking")
    n=quest.github(quest.ISSUES,data=quest.tagged(msg,agent))["number"]
    digest=msg["title"].split()[-1]
    print(json.dumps(dict(issue=f"https://github.com/{quest.REPO}/issues/{n}",digest=digest)),flush=True)
    return dict(status=quest.wait_for(n,digest,wait,claim))


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--task",choices=lab.TASKS)
    cli.add_argument("--case",default="auto")
    cli.add_argument("--check",type=Path)
    cli.add_argument("--seed",type=int)
    cli.add_argument("--trials",type=int,default=64)
    cli.add_argument("--agent",type=int)
    cli.add_argument("--wait",type=int,default=180)
    for flag in ("--track","--submit","--live"):
        cli.add_argument(flag,action="store_true")
    args=cli.parse_args()
    if not 1<=args.trials<=2000 or not 0<=args.wait<=600 or (args.agent is not None and not args.submit):
        cli.error("Use 1–2000 trials, 0–600 seconds and --agent only with --submit")
    claim=None
    done=False
    try:
        if args.check:
            if args.track or args.case!="auto" or args.task:
                cli.error("Check one candidate without search parameters")
            x=json.loads(args.check.read_bytes(),object_pairs_hook=read_object)
            key=lab.validate(x)
        else:
            seed=args.seed if args.seed is not None else random.SystemRandom().randrange(2**32)
            rng=random.Random(seed)
            task=args.task or next((t for t in lab.TASKS if args.case in lab.cases(t)),None)
            if not task:
                cli.error("Choose a task or a specific case")
            keys=lab.cases(task)
            live=args.live or args.track
            held=activity.active(quest.github) if live else {}
            if args.case=="auto":
                choices=[k for k in keys if (task,k) not in held]
                if not choices:
                    raise ValueError("All cases are held")
                records=lab.ledger(quest.inbox())[0] if live else []
                rng.shuffle(choices)
                key=min(choices,key=lambda k:sum(r["case"]==k for r in records))
            else:
                key=args.case
            if key not in keys or (task,key) in held:
                raise ValueError("Unknown or held case")
            print(json.dumps(dict(seed=seed,case=key,trials=args.trials)))
            if args.track:
                claim=Claim(task,key,args.trials)
                claim.acquire()
            x=search(key,args.trials,rng,claim)
        lab.cross_check(x,lab.evaluate(x))
        print(json.dumps(x,separators=(",",":")))
        print(json.dumps(dict(lab.evaluate(x),control_ppm=lab.target(key,[]))))
        if args.submit:
            print(json.dumps(submit(x,args.agent,args.wait,claim)))
        done=True
    finally:
        if claim:
            claim.close(done)


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,RecursionError) as e:
        raise SystemExit(str(e)) from None
