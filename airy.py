"""MA-008. Search visibility tapers or audit a frozen rule under obstacle-location error."""
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import random
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit_pairs
from audit_pairs import pending
from identity import valid_id

TASK = "airy-128-v1"
PREFIX = "SNR Airy | "
SCOPE,UNIT,STEPS,MAX_TRIALS = "shadow","ppm",5,5000
LIMITS = {"H70":700000,"H75":750000,"H80":800000,"H83":830000}
SHA = "a301b74f3d3e7f6655edfe6a2077454d1170c2d909edb4f88aecbac6eee612c9"
raw = Path(__file__).with_name("airy-metrics.json").read_bytes()
if sha256(raw).hexdigest()!=SHA:
    raise RuntimeError("MA-008 metrics changed. Verify against ETH SENF before publishing.")
DATA = json.loads(raw)
ROWS = DATA["rows"]
OFFSETS = DATA["offset_mm"]
MIN_UPPER = 2000000
DEMO = dict(task=TASK,role="challenger",case="H80",amps=[1]*8)


def validate(x):
    if (type(x) is not dict or x.get("task")!=TASK or type(x.get("case")) is not str
            or x["case"] not in LIMITS or x.get("role") not in ("challenger","defender")):
        raise ValueError("Expected an MA-008 case and role")
    if x["role"]=="challenger":
        if (set(x)!={"task","role","case","amps"} or type(x["amps"]) is not list
                or len(x["amps"])!=8 or any(type(v) is not int or not 1<=v<=16 for v in x["amps"])
                or gcd(*x["amps"])!=1):
            raise ValueError("Use eight integer amplitudes in 1..16 with gcd 1")
    elif (set(x)!={"task","role","case","issue","digest","shift","corrected"}
          or not valid_id(x["issue"]) or type(x["digest"]) is not str
          or not re.fullmatch("[0-9a-f]{20}",x["digest"]) or type(x["shift"]) is not int
          or x["shift"] not in OFFSETS or type(x["corrected"]) is not list
          or not 5<=len(x["corrected"])<=len(ROWS) or any(type(v) is not int for v in x["corrected"])):
        raise ValueError("Expected a challenge, shared offset in mm and full efficiency vector in ppm")


def payload(x):
    validate(x)
    body=json.dumps(x,sort_keys=True,separators=(",",":"))
    digest=sha256(body.encode("ascii")).hexdigest()[:20]
    return dict(title=PREFIX+TASK+" | "+x["case"]+" | "+digest,body=body)


def profile(a,shift=0):
    pair=[x*y for i,x in enumerate(a) for y in a[i:]]
    diag=[x*x for x in a]
    idx=OFFSETS.index(shift)
    values=[]
    for row in ROWS:
        m=row["masks"][idx]
        u=sum(v*w for v,w in zip(m["q"],pair))
        n=sum(v*w for v,w in zip(m["d"],diag))
        values.append(max(0,1000000*u//n))
    return values


def longest(values,limit,base=0):
    # Ties go to highest worst efficiency, then earliest sample.
    best=(0,0,0)
    start=0
    weakest=1000000
    for j,v in enumerate(values):
        if v<limit or ROWS[base+j]["upper_milli"]<MIN_UPPER:
            start=j+1
            weakest=1000000
            continue
        weakest=min(weakest,v)
        rank=(j-start+1,weakest,-start)
        best=max(best,rank)
    count,value,neg=best
    return dict(count=count,value=value,first=base-neg,last=base-neg+count-1)


def challenge(x):
    validate(x)
    if x["role"]!="challenger":
        raise ValueError("Expected a challenge")
    result=longest(profile(x["amps"]),LIMITS[x["case"]])
    if result["count"]<5:
        raise ValueError("At least five consecutive samples must qualify")
    return result


def stress(x):
    r=challenge(x)
    i,j=r["first"],r["last"]
    def trial(k):
        values=profile(x["amps"],k)[i:j+1]
        kept=longest(values,LIMITS[x["case"]],i)["count"]
        return (kept,min(values),abs(k),k),values
    (count,value,_,shift),values=min(trial(k) for k in OFFSETS)
    state="robust" if count==r["count"] else "narrowed" if count>=5 else "broken"
    return dict(value=value,count=count,shift=shift,corrected=values,state=state)


def defense(parent):
    x=parent["candidate"]
    s=stress(x)
    return dict(task=TASK,role="defender",case=x["case"],issue=parent["issue"],
                digest=parent["digest"],shift=s["shift"],corrected=s["corrected"])


def parent_of(x,records):
    p=next((r for r in records if r["issue"]==x["issue"]),None)
    if (not p or p["task"]!=TASK or p["candidate"]["role"]!="challenger"
            or p["candidate"]["case"]!=x["case"] or p["digest"]!=x["digest"]
            or payload(p["candidate"])["title"].split()[-1]!=x["digest"]):
        raise ValueError("Missing or stale challenge")
    return p


def evaluate(x,records=()):
    validate(x)
    if x["role"]=="challenger":
        return challenge(x)
    result=stress(parent_of(x,records)["candidate"])
    if any(x[k]!=result[k] for k in ("shift","corrected")):
        raise ValueError("Wrong worst-case shift or efficiency vector")
    return result


CONTROLS={k:longest(profile(DEMO["amps"]),t) for k,t in LIMITS.items()}


def rank(r):
    return r["count"],r["value"]


def improved(x,result,records):
    floor=rank(CONTROLS[x["case"]])
    return rank(result)>floor and all(rank(result)>rank(r) for r in records
        if r["role"]=="challenger" and r["case"]==x["case"])


def available(case,records):
    # This space is not exhaustively enumerated. A record is a lower bound only.
    return not any(r["case"]==case and r["role"]=="challenger"
                   and rank(r)==(len(ROWS),1000000) for r in records)


def search(case,trials,seed,records=(),session=None):
    rng=random.Random(seed)
    best=None
    current=[10]*8
    score=rank(CONTROLS[case])
    for step in range(trials):
        if step%80==79:
            current=[rng.randint(4,16) for _ in range(8)]
            score=(0,0)
        a=current.copy()
        idx=rng.randrange(8)
        a[idx]=rng.randint(1,16)
        trial=longest(profile(a),LIMITS[case])
        if rank(trial)>=score:
            current,score=a,rank(trial)
            if trial["count"]>=5 and (best is None or score>best[0]):
                scale=gcd(*a)
                x=dict(DEMO,case=case,amps=[v//scale for v in a])
                if improved(x,trial,records):
                    best=score,x
        if session:
            session.progress(step+1)
    return best[1] if best else None


def ledger(items):
    return audit_pairs.ledger(items,PREFIX,TASK,payload,parent_of,evaluate,improved)


def manifest(records):
    return dict(task=TASK,points=0,metric="min_efficiency_ppm",limits=LIMITS,controls=CONTROLS,
                records=records,pending=[r["issue"] for r in pending(records)],
                demo=dict(candidate=DEMO,**challenge(DEMO),stress=stress(DEMO)),
                source=DATA["source"],sha256=SHA,data="audits/airy-metrics.json",
                evidence="ETH SENF 10 GHz obstacle simulation",min_upper_milli=MIN_UPPER,
                join="audits/airy.txt",protocol="audits/AIRY.md",
                roles={r:"audits/airy-"+r+".txt" for r in ("challenger","defender")})


if __name__=="__main__":
    import mirror
    try:
        mirror.main(sys.modules[__name__],search)
    except (ValueError,RecursionError,OSError) as exc:
        raise SystemExit(str(exc)) from None
