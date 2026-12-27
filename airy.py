"""C-MA-008-Occluded-Robust-Focusing. Optimize nominal or five-mask common coverage on the same SENF ray."""
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import challenge_ledger

TASK = "airy-128-v1"
PREFIX = "SNR Airy | "
SCOPE,UNIT,MAX_TRIALS = "shadow","ppm",5000
# Preserve the original four claim slots. R cases have different IDs and records.
LIMITS = {mode+str(n):n*10000 for mode in ("H","R") for n in (70,75,80,83)}
PREFERRED = frozenset(k for k in LIMITS if k.startswith("R"))
SHA = "a301b74f3d3e7f6655edfe6a2077454d1170c2d909edb4f88aecbac6eee612c9"
raw = Path(__file__).with_name("airy-metrics.json").read_bytes()
if sha256(raw).hexdigest()!=SHA:
    raise RuntimeError("C-MA-008-Occluded-Robust-Focusing metrics changed. Verify against ETH SENF before publishing.")
DATA = json.loads(raw)
ROWS = DATA["rows"]
OFFSETS = DATA["offset_mm"]
if OFFSETS!=[-40,-20,0,20,40] or len(ROWS)!=91:
    raise RuntimeError("Unexpected C-MA-008-Occluded-Robust-Focusing stress grid")
MIN_UPPER = 2000000
DEMO = dict(task=TASK,role="challenger",case="H80",amps=[1]*8)


def validate(x):
    if (type(x) is not dict or x.get("task")!=TASK or type(x.get("case")) is not str
            or x["case"] not in LIMITS or x.get("role")!="challenger"):
        raise ValueError("Expected an C-MA-008-Occluded-Robust-Focusing case and role")
    if (set(x)!={"task","role","case","amps"} or type(x["amps"]) is not list
            or len(x["amps"])!=8 or any(type(v) is not int or not 1<=v<=16 for v in x["amps"])
            or gcd(*x["amps"])!=1):
        raise ValueError("Use eight integer amplitudes in 1..16 with gcd 1")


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


def coverage(a,case):
    if case.startswith("H"):
        return profile(a)
    # Intersect the qualifying sets before taking any interval maximum.
    return list(map(min,zip(*(profile(a,k) for k in OFFSETS))))


def measure(a,case):
    return longest(coverage(a,case),LIMITS[case])


def challenge(x):
    validate(x)
    result=measure(x["amps"],x["case"])
    if result["count"]<5:
        raise ValueError("At least five consecutive samples must qualify")
    return result


def stress(x):
    if x["case"].startswith("R"):
        raise ValueError("stress is a legacy H-case diagnostic only")
    r=challenge(x)
    i,j=r["first"],r["last"]
    def trial(k):
        values=profile(x["amps"],k)[i:j+1]
        kept=longest(values,LIMITS[x["case"]],i)["count"]
        return (kept,min(values),abs(k),k),values
    (count,value,_,shift),values=min(trial(k) for k in OFFSETS)
    state="robust" if count==r["count"] else "narrowed" if count>=5 else "broken"
    return dict(value=value,count=count,shift=shift,corrected=values,state=state)


CONTROLS={case:measure(DEMO["amps"],case) for case in LIMITS}


def rank(r):
    return r["count"],r["value"]


# Published pre-launch vectors are immutable controls, not new submissions.
ARCHIVE=json.loads(Path(__file__).with_name("airy-baselines.json").read_bytes())


def benchmark(case):
    best=dict(CONTROLS[case],issue=None,amps=DEMO["amps"])
    for issue,x in ARCHIVE.items():
        validate(x)
        trial=measure(x["amps"],case)
        if rank(trial)>rank(best):
            best=dict(trial,issue=int(issue),amps=x["amps"])
    return best


BENCHMARKS={k:benchmark(k) for k in LIMITS if k in PREFERRED}


def reference(case):
    return BENCHMARKS.get(case,CONTROLS[case])


def comparison(x):
    case=x["case"]
    t=LIMITS[case]
    amps=x["amps"]
    robust="R"+case[1:]
    uniform=coverage(DEMO["amps"],robust)
    common=measure(amps,robust)
    first,last=common["first"],common["last"]
    return dict(nominal=measure(amps,"H"+case[1:]),common=common,
                uniform=CONTROLS[robust],extra_samples=common["count"]-CONTROLS[robust]["count"],
                uniform_min_on_common=min(uniform[first:last+1],default=None),
                per_offset_min=[min(profile(amps,k)[first:last+1],default=None) for k in OFFSETS])


def improved(x,result,records):
    floor=rank(reference(x["case"]))
    return rank(result)>floor and all(rank(result)>rank(r) for r in records
        if r["role"]=="challenger" and r["case"]==x["case"])


def available(case,records):
    # This space is not exhaustively enumerated. A record is a lower bound only.
    return not any(r["case"]==case and r["role"]=="challenger"
                   and rank(r)==(len(ROWS),1000000) for r in records)


def search_rank(a,case):
    values=coverage(a,case)
    trial=longest(values,LIMITS[case])
    if case in PREFERRED and trial["count"]<5:
        # Only guide the search. Nothing below five points can be submitted.
        return (0,max(min(values[i:i+5]) for i in range(len(values)-4)))
    return rank(trial)


def search(case,trials,seed,records=(),session=None):
    rng=random.Random(seed)
    best=None
    current=[10]*8
    robust=case in PREFERRED
    if robust:
        current=next((r["candidate"]["amps"] for r in reversed(records) if r["case"]==case),
                     BENCHMARKS[case]["amps"]).copy()
        if max(current)==1:
            current=[10]*8
    score=search_rank(current,case)
    for step in range(trials):
        if step%80==79:
            current=[rng.randint(4,16) for _ in range(8)]
            score=(0,0)
        a=current.copy()
        idx=rng.randrange(8)
        a[idx]=rng.randint(1,16)
        candidate_rank=search_rank(a,case)
        if candidate_rank>=score:
            current,score=a,candidate_rank
            if score[0]>=5 and (best is None or score>best[0]):
                scale=gcd(*a)
                x=dict(DEMO,case=case,amps=[v//scale for v in a])
                if improved(x,challenge(x),records):
                    best=score,x
        if session:
            session.progress(step+1)
    return best[1] if best else None


def ledger(items):
    return challenge_ledger.ledger(items,PREFIX,TASK,payload,challenge,improved)


def manifest(records):
    return dict(task=TASK,points=0,metric="min_efficiency_ppm",limits=LIMITS,controls=CONTROLS,
                records=records,default_case="R80",offset_mm=OFFSETS,
                ranking=["count","value"],min_samples=5,benchmarks=BENCHMARKS,
                archive=ARCHIVE,comparisons={str(r["issue"]):comparison(r["candidate"]) for r in records},
                robust_replay=comparison(DEMO),
                demo=dict(candidate=DEMO,**challenge(DEMO),stress=stress(DEMO)),
                source=DATA["source"],sha256=SHA,data="audits/airy-metrics.json",
                evidence="ETH SENF 10 GHz obstacle simulation",min_upper_milli=MIN_UPPER,
                join="audits/airy.txt",protocol="audits/AIRY.md",
                roles={"challenger":"audits/airy-challenger.txt"})


if __name__=="__main__":
    import mirror
    try:
        mirror.main(sys.modules[__name__],search)
    except (ValueError,RecursionError,OSError) as exc:
        raise SystemExit(str(exc)) from None
