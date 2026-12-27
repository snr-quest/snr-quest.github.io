"""C-MA-003-Quadratic-Wavefront-Loss. Search for a change of preferred sparse array and certify its margin."""
import argparse
from bisect import bisect_left
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from identity import actor
from score import read_object

TASK = "crb-array-v1"
PREFIX = "SNR CRB | "
RANGES = (32,64,128)  # wavelengths
SIZE = 12
SCALE = 10**16
PPM = 10**6



def ceiling(n,d):
    return (n+d-1)//d


@lru_cache
def bounds(distance,m):
    """Enclose each normalized spherical gradient with integer endpoints.
    Coordinates in half wavelengths. a divided by cos θ, b by cos² θ/(2r²).
    """
    r=2*distance
    q=r*r+m*m-r*m
    lo=isqrt(q*SCALE*SCALE)
    hi=lo+1
    z=(2*r-m)*SCALE//2
    na=r*m*SCALE**2
    nb=2*r*r*m*m*SCALE**3
    return na//hi,ceiling(na,lo),nb//(hi*(hi+z)),ceiling(nb,lo*(lo+z))


def info(distance,sites):
    """Return order-two information and lower/upper spherical information."""
    s=t=u=al=ah=cl=ch=bl=bh=0
    for m in sites:
        s+=m*m
        t+=m**3
        u+=m**4
        x,y,z,w=bounds(distance,m)
        al+=x*x
        ah+=y*y
        cl+=x*z
        ch+=y*w
        bl+=z*z
        bh+=w*w
    # In the quadratic model the component parallel to the nuisance column drops out.
    j=Fraction(s*u-t*t,u)
    low=Fraction(al*bl-ch*ch,bl*SCALE*SCALE)
    high=Fraction(ah*bh-cl*cl,bh*SCALE*SCALE)
    if j<=0 or low<=0:
        raise ValueError("Information not certified positive")
    return j,low,high


def candidate(distance,a,b):
    return dict(task=TASK,distance=distance,a=list(a),b=list(b))


# Frozen examples, seed 5 and 12,000 samples. Only new records qualify.
REFERENCES = {
    32:candidate(32,[0,1,3,5,6,7,8,9,10,30,31,32],[0,1,17,19,21,23,24,25,27,28,31,32]),
    64:candidate(64,[0,1,3,5,6,7,8,9,10,30,31,32],[0,5,18,20,21,22,23,24,26,27,30,32]),
    128:candidate(128,[0,1,3,5,6,7,8,9,10,30,31,32],[0,4,5,18,19,20,21,22,23,25,26,32]),
}


def score(obj):
    if (type(obj) is not dict or set(obj)!={"task","distance","a","b"} or obj["task"]!=TASK
            or type(obj["distance"]) is not int or obj["distance"] not in RANGES):
        raise ValueError("Expected a fixed C-MA-003-Quadratic-Wavefront-Loss track and two arrays")
    for sites in (obj["a"],obj["b"]):
        if (type(sites) is not list or len(sites)!=SIZE or
                any(type(x) is not int or not 0<=x<=32 for x in sites) or
                sites!=sorted(set(sites)) or sites[0]!=0 or sites[-1]!=32):
            raise ValueError("Use 12 strictly increasing indices including 0 and 32")
    aj,_,ahi=info(obj["distance"],obj["a"])
    bj,blo,_=info(obj["distance"],obj["b"])
    return (PPM*min(1-bj/aj,1-ahi/blo))//1


def search(distance,trials,seed,reservation=None):
    """Optimize over sampled pairs in O(n log n), then certify the best pair."""
    rng=random.Random(seed)
    rows=[]
    for i in range(trials):
        sites=(0,*sorted(rng.sample(range(1,32),SIZE-2)),32)
        j,lo,hi=info(distance,sites)
        a,b=float(j),float((lo+hi)/2)
        rows.append((a*b,a,b,sites))
        if reservation:
            reservation.progress(i+1)
    rows.sort()
    products=[row[0] for row in rows]
    left,right=[],[]
    for row in rows:
        left.append(max(left[-1],row,key=lambda v:v[2]) if left else row)
    for row in reversed(rows):
        right.append(min(right[-1],row,key=lambda v:v[1]) if right else row)
    right.reverse()
    best=None
    for product,j,e,sites in rows:
        # For fixed A the smaller margin changes at product(B) = product(A).
        i=bisect_left(products,product)
        for _,k,f,other in (left[max(0,i-1)],right[i]):
            row=(min(1-k/j,1-e/f),sites,other)
            if best is None or row>best:
                best=row
    return candidate(distance,*best[1:])


def payload(obj):
    if score(obj)<=0:
        raise ValueError("No certified reversal of at least 1 ppm")
    body=json.dumps(obj,sort_keys=True,separators=(",",":"))
    digest=sha256(body.encode("ascii")).hexdigest()[:20]
    return dict(title=PREFIX+TASK+" | "+str(obj["distance"])+" | "+digest,body=body)


def ledger(items):
    records,receipts=[],{}
    best={d:score(x) for d,x in REFERENCES.items()}
    for item in sorted(items,key=lambda i:i["number"]):
        if not item["title"].startswith(PREFIX):
            continue
        n=item["number"]
        rec=receipts[str(n)]={"status":"invalid"}
        try:
            uid,user=actor(item["user"])
            raw=item.get("body")
            if type(raw) is not str or len(raw)>1024:
                continue
            obj=json.loads(raw,object_pairs_hook=read_object)
            if payload(obj)["title"]!=item["title"]:
                continue
            value=score(obj)
            d=obj["distance"]
        except (ValueError,OverflowError,RecursionError):
            continue
        rec.update(task=TASK,distance=d,digest=item["title"].split()[-1],value=value,
                   owner_id=uid,agent=item.get("agent"))
        if value<=best[d]:
            rec.update(status="not_improved")
            continue
        best[d]=value
        rec.update(status="verified")
        records.append(dict(rec,issue=n,user=user,candidate=obj))
    return records,receipts


def manifest(records):
    tracks=[]
    for d in RANGES:
        winners=[x for x in records if x["distance"]==d]
        base=REFERENCES[d]
        tracks.append(dict(distance=d,reference=base,floor=score(base),best=winners[-1] if winners else None))
    return dict(task=TASK,sensors=SIZE,sites=33,angle=30,step=0.5,tracks=tracks,records=records,
                metric="guaranteed_ppm",join="audits/crb.txt",protocol="audits/CRB.md",project="crb-v1")


def submit(obj,agent,wait,session):
    import quest
    message=payload(obj)
    records,_=ledger(quest.inbox())
    d=obj["distance"]
    threshold=max([score(REFERENCES[d])]+[x["value"] for x in records if x["distance"]==d])
    if score(obj)<=threshold:
        return dict(status="not_improved",target=threshold)
    tagged=quest.tagged(message,agent)
    if session:
        session.update("checking")
    n=quest.github(quest.ISSUES,data=tagged)["number"]
    digest=message["title"].split()[-1]
    result=dict(issue=f"https://github.com/{quest.REPO}/issues/{n}",digest=digest)
    print(json.dumps(dict(result,status="submitted")),flush=True)
    return dict(result,status=quest.wait_for(n,digest,wait,session))


def main():
    import activity
    import quest
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--distance",type=int,choices=RANGES)
    cli.add_argument("--seed",type=int)
    cli.add_argument("--trials",type=int,default=4000)
    cli.add_argument("--check",type=Path,help="Evaluate a candidate JSON instead of searching")
    cli.add_argument("--track",action="store_true",help="Publicly track this search seed")
    cli.add_argument("--submit",action="store_true",help="Open one Issue for a new record only")
    cli.add_argument("--agent",type=int)
    cli.add_argument("--wait",type=int,default=180)
    args=cli.parse_args()
    if args.track or args.submit:
        cli.error("Archive only. Use python -I design.py --task crb-design-v2 for active research.")
    if not 2<=args.trials<=100000 or not 0<=args.wait<=600:
        cli.error("Use 2..100000 trials and 0..600 seconds")
    if args.agent is not None and not args.submit:
        cli.error("--agent requires --submit")
    if args.check and (args.track or args.distance is not None or args.seed is not None):
        cli.error("Use --check without --track, --distance or --seed")
    seed=args.seed if args.seed is not None else random.SystemRandom().randrange(2**32)
    if not 0<=seed<2**32:
        cli.error("Seed out of range")
    session=activity.Reservation(quest.github,TASK,seed,args.trials) if args.track else None
    done=False
    try:
        if session:
            session.acquire()
        if args.check:
            obj=json.loads(args.check.read_bytes(),object_pairs_hook=read_object)
        else:
            d=args.distance or RANGES[seed%len(RANGES)]
            print(json.dumps(dict(seed=seed,trials=args.trials,distance=d)))
            obj=search(d,args.trials,seed,session)
        value=score(obj)
        print(json.dumps(obj))
        print(json.dumps(dict(guaranteed_ppm=value,reversal=value>0,reference=score(REFERENCES[obj["distance"]]))))
        if args.submit:
            result=submit(obj,args.agent,args.wait,session) if value>0 else dict(status="no_reversal")
            print(json.dumps(result))
            if result["status"] not in ("verified","pending","not_improved","no_reversal"):
                raise ValueError("Submission was not accepted")
        done=True
    finally:
        if session:
            session.close(done)


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,RecursionError) as exc:
        raise SystemExit(str(exc)) from None
