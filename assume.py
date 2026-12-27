"""C-MA-004-Amplitude-Phase-Shortcuts. Reproduce a control, audit one comparison or check one pair of arrays."""
import argparse
import json
from pathlib import Path
import random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import activity
import assumptions as aa
import quest
from score import read_object


class AuditClaim(activity.Reservation):
    def __init__(self,key,total):
        super().__init__(quest.github,aa.TASK,aa.IDS.index(key)+1,total)

    def key(self):
        return self.task,aa.IDS[self.seed-1]

    def payload(self,state):
        return {"body":f"SNRQ1 | {self.task} | study {self.seed} | {self.done}/{self.total} | {state}"}


def choose(seed,claims,records):
    free = [k for k in aa.IDS if (aa.TASK,k) not in claims]
    if not free:
        raise ValueError("All cases have active claims")
    def priority(k):
        return sum(v["case"]==k for v in records),len(aa.CASES[k])
    target = min(map(priority,free))
    return random.Random(seed).choice([k for k in free if priority(k)==target])


def submit(obj,agent,wait,session):
    msg = aa.payload(obj)
    aa.cross_check(obj)
    key = obj["case"]
    records,_ = aa.ledger(quest.inbox())
    threshold = max([aa.FLOORS[key]]+[v["value"] for v in records if v["case"]==key])
    if aa.score(obj)<=threshold:
        return dict(status="not_improved",target=threshold)
    if session:
        holder = activity.active(quest.github).get(session.key())
        if not holder or holder["id"]!=session.ident:
            raise ValueError("Claim expired or a different claim won")
        session.update("checking")
    tagged = quest.tagged(msg,agent)
    n = quest.github(quest.ISSUES,data=tagged)["number"]
    digest = msg["title"].split()[-1]
    link = dict(issue=f"https://github.com/{quest.REPO}/issues/{n}",digest=digest)
    print(json.dumps(dict(link,status="submitted")),flush=True)
    return dict(link,status=quest.wait_for(n,digest,wait,session))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--case",choices=["auto",*aa.IDS],help="One fixed comparison, default auto")
    mode.add_argument("--check",type=Path,help="Verify your own JSON candidate")
    mode.add_argument("--replay",action="store_true",help="Local six-model controls at three ranges")
    cli.add_argument("--trials",type=int,default=5000)
    cli.add_argument("--seed",type=int)
    cli.add_argument("--track",action="store_true",help="Publish a claim on issue #3")
    cli.add_argument("--submit",action="store_true",help="Open one Issue for a strict improvement")
    cli.add_argument("--agent",type=int,help="Owned registration Issue")
    cli.add_argument("--wait",type=int,default=180)
    args=cli.parse_args()
    if args.track or args.submit:
        cli.error("Archive only. Use python -I design.py --task nf-design-v2 for active research.")
    if not 2<=args.trials<=100000 or not 0<=args.wait<=600:
        cli.error("Use 2..100000 trials and 0..600 seconds")
    if args.seed is not None and not 0<=args.seed<2**32:
        cli.error("Use a 32-bit unsigned seed")
    if args.agent is not None and not args.submit:
        cli.error("--agent requires --submit")
    if args.replay:
        if args.track or args.submit:
            cli.error("Reproductions are local only")
        obj = aa.candidate("GALL",*aa.DEMO)
        table = aa.cross_check(obj,control=True)
        print(json.dumps(dict(status="reproduced",public=False,a=obj["a"],b=obj["b"],
                              free_phase_invariant=True,rows=table),indent=2))
        return
    session = None
    ok = False
    try:
        if args.check:
            if args.track:
                cli.error("Tracking is for searches only")
            with args.check.open("rb") as f:
                raw = f.read(1025)
            if len(raw)>1024:
                raise ValueError("Use at most 1024 bytes")
            obj = json.loads(raw.decode("utf-8-sig"),object_pairs_hook=read_object)
            key = aa.validate(obj)
        else:
            seed = args.seed if args.seed is not None else random.SystemRandom().randrange(2**32)
            key = args.case or "auto"
            if key=="auto":
                claims = activity.active(quest.github) if args.track else {}
                records = aa.ledger(quest.inbox())[0] if args.track or args.submit else []
                key = choose(seed,claims,records)
            print(json.dumps(dict(case=key,trials=args.trials,seed=seed,distances=aa.CASES[key])))
            if args.track:
                session = AuditClaim(key,args.trials)
                session.acquire()
            obj = aa.search(key,args.trials,seed,session)
        result = aa.evaluate(obj)
        aa.cross_check(obj)
        print(json.dumps(obj,separators=(",",":")))
        print(json.dumps(dict(result,reference=aa.FLOORS[key],reversal=result["ppm"]>0,
                              full_matrix_check=True)))
        if args.submit:
            status = (submit(obj,args.agent,args.wait,session) if result["ppm"]>aa.FLOORS[key]
                      else dict(status="not_improved",reference=aa.FLOORS[key]))
            print(json.dumps(status))
            if status["status"] not in ("verified","pending","not_improved"):
                raise ValueError("Submission failed")
        ok = True
    finally:
        if session:
            session.close(ok)


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,RecursionError) as exc:
        raise SystemExit(str(exc)) from None
