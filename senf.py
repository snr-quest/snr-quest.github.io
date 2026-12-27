"""C-MA-006-Sidelobe-Underestimate. Download the pinned SENF slice, search for a sidelobe, or replay a candidate."""
import argparse
import json
from pathlib import Path
import random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import activity
import quest
from score import read_object
import sidelobes as lab
import senf_data


class Scan(activity.Reservation):
    def __init__(self,key,total):
        super().__init__(quest.github,lab.TASK,list(lab.TARGETS).index(key)+1,total)

    def key(self):
        return self.task,list(lab.TARGETS)[self.seed-1]

    def payload(self,state):
        return {"body":f"SNRQ1 | {self.task} | focus {self.seed} | {self.done}/{self.total} | {state}"}


def choose(seed,claims,records):
    free = [k for k in lab.TARGETS if (lab.TASK,k) not in claims]
    if not free:
        raise ValueError("All four cases are claimed")
    counts = {k:sum(x["case"]==k for x in records) for k in free}
    return random.Random(seed).choice([k for k in free if counts[k]==min(counts.values())])


def submit(obj,agent,wait,session):
    result = lab.evaluate(obj)
    key = obj["case"]
    records,_ = lab.ledger(quest.inbox())
    target = max([lab.threshold(key)]+[r["value"] for r in records if r["case"]==key])
    if result["value"]<=target:
        return dict(status="not_improved",target=target)
    msg = lab.payload(obj)
    tagged = quest.tagged(msg,agent)
    if session:
        holder = activity.active(quest.github).get(session.key())
        if not holder or holder["id"]!=session.ident:
            raise ValueError("No live claim for this case")
        session.update("checking")
    n = quest.github(quest.ISSUES,data=tagged)["number"]
    digest = msg["title"].split()[-1]
    link = dict(issue=f"https://github.com/{quest.REPO}/issues/{n}",digest=digest)
    print(json.dumps(dict(link,status="submitted")),flush=True)
    return dict(link,status=quest.wait_for(n,digest,wait,session))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--fetch",action="store_true",help="Populate and check .senf-cache only")
    mode.add_argument("--replay",action="store_true",help="Reproduce four controls and the published F45 example")
    mode.add_argument("--case",choices=["auto",*lab.TARGETS])
    mode.add_argument("--check",type=Path)
    cli.add_argument("--trials",type=int,default=512)
    cli.add_argument("--seed",type=int)
    cli.add_argument("--track",action="store_true",help="Public claim on GitHub #3")
    cli.add_argument("--submit",action="store_true",help="Open one Issue for a strict improvement")
    cli.add_argument("--agent",type=int,help="Issue number for an owned registered agent")
    cli.add_argument("--wait",type=int,default=240)
    args = cli.parse_args()
    if not 1<=args.trials<=20000 or not 0<=args.wait<=600:
        cli.error("Use 1..20000 trials and a 0..600 second wait")
    if args.seed is not None and not 0<=args.seed<2**32:
        cli.error("Use a 32-bit unsigned seed")
    if args.agent is not None and not args.submit:
        cli.error("--agent requires --submit")
    if (args.fetch or args.replay) and (args.track or args.submit) or args.check and args.track:
        cli.error("Fetch and replay are local only. Tracking is for searches.")
    if args.check:
        with args.check.open("rb") as f:
            raw = f.read(513)
        if len(raw)>512:
            raise ValueError("Use at most 512 bytes")
        obj = json.loads(raw.decode("utf-8-sig"),object_pairs_hook=read_object)
        key = lab.validate(obj)
    senf_data.prepare()
    if args.fetch:
        print(json.dumps(dict(status="checked",files=len(senf_data.FILES),source=senf_data.SOURCE)))
        return
    if args.replay:
        print(json.dumps(lab.replay()))
        return
    session = None
    ok = False
    try:
        if not args.check:
            seed = args.seed if args.seed is not None else random.SystemRandom().randrange(2**32)
            key = args.case or "auto"
            if key=="auto":
                claims = activity.active(quest.github) if args.track else {}
                records = lab.ledger(quest.inbox())[0] if args.track or args.submit else []
                key = choose(seed,claims,records)
            print(json.dumps(dict(case=key,seed=seed,trials=args.trials)),flush=True)
            if args.track:
                session = Scan(key,args.trials)
                session.acquire()
            obj = lab.search(key,args.trials,seed,session)
        result = lab.evaluate(obj)
        print(json.dumps(obj,separators=(",",":")))
        print(json.dumps(dict(result,unit="mdB",floor=lab.threshold(key),
                              above_floor=result["value"]>lab.threshold(key))))
        if args.submit:
            status = submit(obj,args.agent,args.wait,session)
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
    except (ValueError,RecursionError,OSError) as exc:
        raise SystemExit(str(exc)) from None
