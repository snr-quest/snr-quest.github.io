"""SP-002. Two finite observation tests at fixed continuous energy floors."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import json
from math import factorial, isqrt
from pathlib import Path
import random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit_pairs
from audit_pairs import pending

TASK,PREFIX,SCOPE = "window-energy-v1","SNR Window | ","energy"
UNIT,MAX_TRIALS,STEPS = "Q: failure ppm, R: micro-gap, defense: energy ppm",2000,3
LIMITS = {f"E{level}{lane}":level for lane in "QR" for level in (90,95,99)}
S = 10**6
PL,PU = F("3.14159"),F("3.14160")


def square(a):
    return [sum(a[i]*a[k-i] for i in range(max(k-len(a)+1,0),min(k+1,len(a))))
            for k in range(2*len(a)-1)]


# On [0, 0.94*pi] the odd Taylor truncation is below sinc.
POLY = square(square([F((-1)**k,factorial(2*k+1)) for k in range(8)]))


@lru_cache(maxsize=231)
def concentration(width):
    d = F(width,10000)
    # Integrate only to a lower endpoint and enclose the divisor from above.
    # Integral of P7^4 from 0 to 20*pi_low*d, divided by pi_high.
    z = (20*PL*d)**2
    y = F(0)
    for k in reversed(range(len(POLY))):
        y = y*z + POLY[k]/(2*k+1)
    return int((120*d*PL/PU*y-1)*S)


def down(x):
    return x.numerator//x.denominator


def root(x,scale=S):
    return isqrt(down(x*scale**2))


def validate(x):
    if (type(x) is not dict or x.get("task")!=TASK or type(x.get("case")) is not str
            or x["case"] not in LIMITS or x.get("role") not in ("challenger","defender")):
        raise ValueError("Expected SP-002 case and role")
    if x["role"]=="challenger":
        a=x.get("shape")
        if (set(x)!={"task","case","role","shape"} or type(a) is not list or len(a)!=3
                or any(type(i) is not int for i in a) or not 18000<=a[0]<=29000
                or not 240<=a[1]<=470 or not 0<=a[2]<=90000
                or (a[2]==0)!=x["case"].endswith("Q")):
            raise ValueError("Invalid [carrier, envelope width, odd energy ppm]")
    elif (set(x)!={"task","case","role","issue","digest","checks"}
          or type(x["issue"]) is not int or not 0<x["issue"]<2**53
          or type(x["digest"]) is not str or len(x["digest"])!=20
          or any(i not in "0123456789abcdef" for i in x["digest"])
          or type(x["checks"]) is not list or len(x["checks"])!=3
          or any(type(i) is not int or not 0<=i<=S for i in x["checks"])):
        raise ValueError("Invalid defense")


def challenge(x):
    validate(x)
    carrier,width,odd=x["shape"]
    w,d,a=F(carrier,100000),F(width,10000),F(odd,S)
    lo,hi=w-2*d,w+2*d
    L=F(concentration(width),S)
    energy=down(S*L/(1+a))
    if energy<LIMITS[x["case"]]*10000:
        raise ValueError("Insufficient continuous energy inside the window")
    # q(lo) lower bound, hence a safe upper bound on the unit-peak RHS.
    q=(lo*PL/48)**2/6-(lo*PU/48)**4/120
    e2=(PU*hi/(24*1024))**2/(q*(2-q))
    rhs=root(e2)+1
    result=dict(energy=energy,rhs=rhs)
    if not odd:
        peak=1-(PU*d/(2*w))**2/3
        ratio=PU*hi*512/(24*24*peak)
        if w>hi*peak or ratio>=1:
            raise ValueError("Continuous range or two-code test failed")
        sinlo=2*PL*w/3-(2*PU*w/3)**3/6
        s2=((1+L)/(2*d)-1-1/sinlo)/122
        if s2<=e2:
            raise ValueError("No separation")
        value=S-1-root((F(122)/PL)**2*e2/(s2-e2))
        result.update(sigma=root(s2),step_ratio=down(S*ratio)+1)
    else:
        # 31 odd real modes, at most 30 homogeneous constraints.
        # The G energy is a times the F energy. Its peak is <= sqrt(4a/3).
        peak=root(4*a/3)+1
        if w+hi*F(peak,S)>hi:
            raise ValueError("Insufficient derivative headroom")
        half=root(a*PL/(3*d*61))
        rhs=root(e2*(1+F(peak,S))**2)+1
        value=half-rhs
        result.update(half=half,rhs=rhs)
    if value<=0:
        raise ValueError("No positive certificate")
    return dict(result,value=value)


def control(case):
    level=LIMITS[case]
    width={90:280,95:320,99:390}[level]
    a={90:15000,95:6000,99:1200}[level] if case.endswith("R") else 0
    return dict(task=TASK,role="challenger",case=case,shape=[21100,width,a])


DEMO=control("E99Q")
FLOORS={c:challenge(control(c))["value"] for c in LIMITS}


def payload(x):
    validate(x)
    body=json.dumps(x,sort_keys=True,separators=(",",":"))
    return dict(title=PREFIX+TASK+" | "+x["case"]+" | "+sha256(body.encode()).hexdigest()[:20],body=body)


def parent_of(x,records):
    p=next((r for r in records if r["issue"]==x["issue"]),None)
    if (not p or p["task"]!=TASK or p["candidate"]["role"]!="challenger"
            or p["candidate"]["case"]!=x["case"] or p["digest"]!=x["digest"]
            or payload(p["candidate"])["title"].split()[-1]!=x["digest"]):
        raise ValueError("Missing or stale challenge")
    return p


def stress(x):
    from window_replay import replay,audit
    score=challenge(x)
    checks=replay(x)
    audit(x,score)
    value=min(checks[:2])*S//(S+x["shape"][2])
    if value<score["energy"] or checks[2]>score["rhs"]:
        raise ValueError("Independent integration disagrees")
    return dict(checks=checks,value=value)


def defense(parent):
    x=parent["candidate"]
    return dict(task=TASK,role="defender",case=x["case"],issue=parent["issue"],
                digest=parent["digest"],checks=stress(x)["checks"])


def evaluate(x,records=()):
    validate(x)
    if x["role"]=="challenger":
        return challenge(x)
    result=stress(parent_of(x,records)["candidate"])
    if result["checks"]!=x["checks"]:
        raise ValueError("Incorrect measurements")
    return result


def threshold(case,records):
    return max([FLOORS[case]]+[r["value"] for r in records if r["case"]==case and r["role"]=="challenger"])


def improved(x,result,records):
    if result["value"]<=threshold(x["case"],records):
        return False
    stress(x)
    return True


def available(case,records):
    return threshold(case,records)<S


def search(case,trials,seed,records=(),session=None):
    rng=random.Random(seed)
    best=None
    top=threshold(case,records)
    level=LIMITS[case]
    for i in range(trials):
        width=rng.randint({90:245,95:282,99:347}[level],470)
        a=0
        if case.endswith("R"):
            room=max(1,min(90000,concentration(width)*100//level-S))
            a=rng.randint(1,room)
        x=dict(control(case),shape=[rng.randint(18000,29000),width,a])
        try:
            score=challenge(x)["value"]
            if score>top:
                top,best=score,x
        except ValueError:
            pass
        if session:
            session.progress(i+1)
    return best


def ledger(items):
    return audit_pairs.ledger(items,PREFIX,TASK,payload,parent_of,evaluate,improved)


def manifest(records):
    cases=[dict(candidate=control(c),**challenge(control(c)),stress=stress(control(c))) for c in LIMITS]
    from window_replay import raw_witness
    raw={}
    for row in cases+records:
        x=row["candidate"]
        if x["role"]=="challenger" and x["case"].endswith("R"):
            diff,share=raw_witness(tuple(x["shape"]))
            raw[",".join(map(str,x["shape"]))]=dict(max_difference=diff,min_share=share)
    return dict(task=TASK,points=0,limits=LIMITS,floors=FLOORS,records=records,witnesses=raw,
                pending=[r["issue"] for r in pending(records)],demo=cases[2],cases=cases,
                envelope_ppm=[concentration(i) for i in range(240,471)],
                window=[-30,30],samples=61,bits=9,join="signal/energy.txt",protocol="signal/ENERGY.md",
                roles={r:"signal/energy-"+r+".txt" for r in ("challenger","defender")},
                prompts={c:"signal/"+c+".txt" for c in LIMITS},
                source="https://eurasip.org/Proceedings/Eusipco/Eusipco2026/pdfs/0002636.pdf#page=4")


if __name__=="__main__":
    import mirror
    try:
        mirror.main(sys.modules[__name__],search)
    except (ValueError,RecursionError,OSError) as exc:
        raise SystemExit(str(exc)) from None
