"""One bounded search for a SIM ranking reversal. Public writes are opt-in."""
import argparse
import json
from pathlib import Path
import random
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import diffraction as rs
import crosscheck
import quest
from activity import AuditReservation, ISSUES, REPO, active
from score import load_submission


def search(layer,start,seed,trials,progress=None):
    """Small stochastic baseline. Participants can replace this with their own search."""
    rng=random.Random(seed)
    best=rs.evaluate(layer,start)
    current=best
    for t in range(trials):
        if t%29==28:
            mask="0"+"".join(rng.choices("0123",k=48))
        else:
            base=best if t%7==0 else current
            digits=list(base["mask"])
            for i in rng.sample(range(1,49),rng.choice((1,1,2,3,6,12))):
                digits[i]=str((int(digits[i])+rng.randrange(1,4))%4)
            mask="".join(digits)
        try:
            candidate=rs.evaluate(layer,mask)
        except ValueError:
            candidate=None
        if candidate and candidate["stable"]:
            if t%29==28 or candidate["ppm"]>current["ppm"]:
                current=candidate
            if candidate["ppm"]>best["ppm"]:
                best=candidate
        if progress:
            progress(t+1)
    return dict(task=rs.TASK,layer=layer,mask=best["mask"])


def select(rows,claims,seed):
    free=[row for row in rows if (rs.TASK,"L"+str(row["layer"])) not in claims]
    if not free:
        raise ValueError("All spacings currently claimed. Try later.")
    low=min(len(row["history"]) for row in free)
    return random.Random(seed).choice([r for r in free if len(r["history"])==low])["layer"]


def post(obj,wait,session,agent=None):
    cert=rs.verify(obj)
    if not crosscheck.compare(cert)["agrees"]:
        return dict(status="integration_disagreement",posted=False)
    live,_=rs.ledger(quest.inbox())
    if cert["ppm"]<=live[obj["layer"]-2]["best"]:
        return dict(status="no_improvement",posted=False)
    payload=quest.tagged(rs.payload(obj),agent)
    number=int(quest.github(ISSUES,data=payload)["number"])
    digest=payload["title"].split()[-1]
    url=f"https://github.com/{REPO}/issues/{number}"
    print(json.dumps(dict(status="submitted",issue=url,digest=digest)),flush=True)
    return dict(status=quest.wait_for(number,digest,wait,session),issue=url,digest=digest,posted=True)


def run(args):
    if args.offline and (args.submit or args.track):
        raise ValueError("Offline mode cannot track or submit")
    if args.answer and args.track:
        raise ValueError("File verification cannot claim a search")
    if not 1<=args.trials<=10000 or not 0<=args.wait<=600:
        raise ValueError("Trials 1..10000, wait 0..600")
    seed=args.seed if args.seed is not None else random.SystemRandom().randrange(2**32)
    layer=args.layer
    answer=None
    if args.answer:
        answer=load_submission(args.answer)
        rs.verify(answer)
        if layer is not None and layer!=answer["layer"]:
            raise ValueError("Wrong spacing for this witness")
        layer=answer["layer"]
    if args.offline:
        rows=rs.ledger()[0]
    elif args.track or args.submit:
        rows=rs.ledger(quest.inbox())[0]
    else:
        data=quest.public("audits/rs.json")
        if data["task"]!=rs.TASK or data["repo"]!=REPO:
            raise ValueError("Unexpected repository or benchmark version")
        rows=data["tracks"]
    if layer is None:
        layer=select(rows,active(quest.github) if args.track else (),seed)
    rs.check_layer(layer)
    row=rows[layer-2]
    leader=row["history"][-1] if row["history"] else row["reference"]
    start=leader["mask"]
    if row["layer"]!=layer or rs.evaluate(layer,start)["ppm"]!=row["best"]:
        raise ValueError("Board did not reproduce. Refresh the checkout.")
    session=AuditReservation(quest.github,rs.TASK,layer,args.trials) if args.track else None
    finished=False
    try:
        if session:
            session.acquire()
        obj=answer or search(layer,start,seed,args.trials,session.progress if session else None)
        cert=rs.verify(obj)
        better=cert["ppm"]>row["best"]
        out=dict(status="eligible" if better else "no_improvement",posted=False,task=rs.TASK,
                 scope=rs.SCOPE,layer=layer,previous_ppm=row["best"],result=cert,
                 page=quest.SITE+"audits/?layer="+str(layer))
        if not answer:
            runs=ROOT/"agent-runs"
            runs.mkdir(exist_ok=True)
            folder=Path(tempfile.mkdtemp(prefix=f"RS-L{layer}-",dir=runs))
            path=folder/"witness.json"
            path.write_text(rs.payload(obj)["body"]+"\n",encoding="ascii")
            out.update(seed=seed,trials=args.trials,starting_mask=start,witness=str(path))
            (folder/"run.json").write_text(json.dumps(out)+"\n",encoding="ascii")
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
    parser.add_argument("--layer",type=int,choices=rs.LAYERS,help="Spacing index L, default auto")
    parser.add_argument("--trials",type=int,default=512)
    parser.add_argument("--seed",type=int)
    parser.add_argument("--answer",type=Path)
    parser.add_argument("--agent",type=int,help="Your Agent registration issue number")
    parser.add_argument("--offline",action="store_true")
    parser.add_argument("--track",action="store_true",help="One public claim with updates on issue 3")
    parser.add_argument("--submit",action="store_true",help="Post at most one strictly stronger witness")
    parser.add_argument("--wait",type=int,default=180)
    try:
        result=run(parser.parse_args())
    except (ValueError,OSError,KeyError,TypeError,IndexError,RecursionError,OverflowError) as error:
        print(json.dumps(dict(status="error",reason=str(error))))
        raise SystemExit(1)
    print(json.dumps(result))
    raise SystemExit(int(result["status"]=="invalid"))
