"""SP-001. Same-code signal pairs and independent checks. See SENSING.md."""
from functools import lru_cache
from hashlib import sha256
import json
from math import ceil,cos,floor,fsum,pi,sin,sqrt
from pathlib import Path
import random
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit_pairs
from audit_pairs import pending
from identity import valid_id

TASK = "error-sensing-v1"
PREFIX = "SNR Sensing | "
SCOPE,UNIT,MAX_TRIALS = "residual","micro-RMSE gap or split samples",5000
LIMITS = {"B04":4,"B06":6,"B08":8,"B09":9}
# ADC half ranges in millionths. Index 0 is the only scored instrument.
RAILS = [60000,30000,15000,7500,3750,1875,1200,960,840,720,600,480]
STEPS = len(RAILS)
T,H,D = 2*pi/3,pi/24,.001
M = range(-30,31)
TIMES = [m*T for m in M]
DEMO = dict(task=TASK,role="challenger",case="B04",tones=[1000,225,100])
GUARD = 1e-10


def validate(x):
    if (type(x) is not dict or x.get("task")!=TASK or type(x.get("case")) is not str
            or x["case"] not in LIMITS or x.get("role") not in ("challenger","defender")):
        raise ValueError("Expected an SP-001 case and role")
    if x["role"]=="challenger":
        a=x.get("tones")
        if (set(x)!={"task","role","case","tones"} or type(a) is not list
                or len(a) not in (3,6,9,12) or any(type(v) is not int for v in a)
                or any(not 800<=v<=1200 for v in a[::3])
                or any(r-l<3 for l,r in zip(a[::3],a[3::3]))
                or any(not -1799<=v<=1800 for v in a[1::3])
                or min(a[2::3])<1 or sum(a[2::3])!=100):
            raise ValueError("Use 1..4 ordered [mrad/s, tenths of a degree, percent] triples")
    elif (set(x)!={"task","role","case","issue","digest","codes","splits"}
          or not valid_id(x["issue"]) or type(x["digest"]) is not str
          or not re.fullmatch("[0-9a-f]{20}",x["digest"])
          or type(x["codes"]) is not list or len(x["codes"])!=len(M)
          or type(x["splits"]) is not list or len(x["splits"])!=STEPS
          or any(type(v) is not int for v in x["codes"]+x["splits"])):
        raise ValueError("Expected an Issue, its digest, 61 codes and the range sweep")


def payload(x):
    validate(x)
    body=json.dumps(x,sort_keys=True,separators=(",",":"))
    digest=sha256(body.encode("ascii")).hexdigest()[:20]
    return dict(title=PREFIX+TASK+" | "+x["case"]+" | "+digest,body=body)


def sinc(z):
    return sin(z)/z if z else 1.


def q(u):
    return 1-sinc(H*u/2)


def unpack(a):
    return [(k/1000,p*pi/1800,w/100) for k,p,w in zip(a[::3],a[1::3],a[2::3])]


@lru_cache(maxsize=512)
def basis(k):
    u=k/1000
    return ([sinc(D*t)*cos(u*t) for t in TIMES],[sinc(D*t)*sin(u*t) for t in TIMES])


def codes(y,bits,rail):
    # Exclude borderline decisions, including the outer rails.
    r=rail/1e6
    step=2*r/(1<<bits)
    out=[]
    for v in y:
        if abs(v)>=r:
            return None
        z=(v+r)/step
        if abs(z-round(z))*step<=GUARD:
            return None
        out.append(floor(z))
    return out


def bounds(x):
    """Bound the actual input samples by replacing q(low)/q(u) with one."""
    a=x["tones"]
    tones=unpack(a)
    lo,hi=tones[0][0]-D,tones[-1][0]+D
    error=0.
    approx=[0.]*61
    residual=[0.]*61
    for k,(u,p,w) in zip(a[::3],tones):
        c=q(u-D)
        error+=w*(1-c/q(u+D))
        co,si=basis(k)
        cp,sp=w*cos(p),w*sin(p)
        for j in range(61):
            v=cp*co[j]-sp*si[j]
            approx[j]+=v
            residual[j]+=c*v
    peak=max(map(abs,approx))
    for u,p,_ in tones:
        t=-p/u
        peak=max(peak,abs(sinc(D*t)*sum(w*cos(v*t+phase) for v,phase,w in tones)))
    # Reflection makes the half-difference odd. DC removal does not affect it.
    rms=sqrt(fsum(((v-z)/2)**2 for v,z in zip(approx,reversed(approx)))/61)
    bits=LIMITS[x["case"]]
    lower=floor((rms-error-1e-8)*1e6)
    upper=ceil((H*hi/(2**(bits+1)*sqrt(1-sinc(lo*H/2)**2))+1e-8)*1e6)
    if H*hi*(peak-error)/2 < RAILS[0]/1e6+1e-8:
        raise ValueError("Cannot certify the quantizer error budget (6)")
    seq=codes(residual,bits,RAILS[0])
    if seq is None or seq!=seq[::-1]:
        raise ValueError("Clipping, ambiguous code boundary or unequal codes")
    if lower<=upper:
        raise ValueError("The lower bound must strictly exceed the tested RHS")
    return dict(lower=lower,upper=upper,value=lower-upper,codes=seq),residual


def challenge(x):
    validate(x)
    if x["role"]!="challenger":
        raise ValueError("Expected a challenger")
    return bounds(x)[0]


def sweep(y,bits):
    result=[]
    for r in RAILS:
        seq=codes(y,bits,r)
        result.append(-1 if seq is None else sum(a!=b for a,b in zip(seq,reversed(seq))))
    return result


def stress(x):
    validate(x)
    if x["role"]!="challenger":
        raise ValueError("Only an input pair can be replayed")
    target,y=bounds(x)
    splits=sweep(y,LIMITS[x["case"]])
    from sensing_replay import replay
    proof=replay(x)
    if (proof["codes"]!=target["codes"] or proof["splits"]!=splits
            or proof["half_rms"]<target["lower"]/1e6 or proof["rhs"]>target["upper"]/1e6):
        raise ValueError("Independent integration disagrees with the analytical check")
    return dict(value=max(splits),codes=target["codes"],splits=splits,
                state="separated" if max(splits) else "same")


def defense(parent):
    x=parent["candidate"]
    # Generate the reply from direct quadrature, independently of the search path.
    from sensing_replay import replay
    result=replay(x)
    return dict(task=TASK,role="defender",case=x["case"],issue=parent["issue"],
                digest=parent["digest"],codes=result["codes"],splits=result["splits"])


def parent_of(x,records):
    p=next((r for r in records if r["issue"]==x["issue"]),None)
    if (not p or p["task"]!=TASK or p["candidate"]["role"]!="challenger"
            or p["candidate"]["case"]!=x["case"] or p["digest"]!=x["digest"]
            or payload(p["candidate"])["title"].split()[-1]!=x["digest"]):
        raise ValueError("Missing or stale SP-001 challenge")
    return p


def evaluate(x,records=()):
    validate(x)
    if x["role"]=="challenger":
        return challenge(x)
    result=stress(parent_of(x,records)["candidate"])
    if any(x[k]!=result[k] for k in ("codes","splits")):
        raise ValueError("Code or range certificate mismatch")
    return result


def control(k):
    try:
        return challenge(dict(DEMO,case=k))["value"]
    except ValueError:
        return 0


FLOORS={k:control(k) for k in LIMITS}


def threshold(k,records):
    return max([FLOORS[k]]+[r["value"] for r in records if r["role"]=="challenger" and r["case"]==k])


def improved(x,result,records):
    if result["value"]<=threshold(x["case"],records):
        return False
    # Check every proposed record independently before adding it to the board.
    stress(x)
    return True


def available(case,records):
    return threshold(case,records)<1000000


def search(case,trials,seed,records=(),session=None):
    """Mix a narrow carrier with sidebands, with random restarts and phase refinement."""
    rng=random.Random(seed)
    winner=None
    high=threshold(case,records)
    records_here=[r for r in records if r["role"]=="challenger" and r["case"]==case]
    base=records_here[-1]["candidate"]["tones"] if records_here else None
    for step in range(trials):
        if (winner or base) and rng.random()<.45:
            a=(winner["tones"] if winner else base).copy()
            i=rng.randrange(len(a)//3)*3+rng.randrange(2)
            a[i]+=rng.choice([-1,1])*rng.randint(1,20)
        else:
            count=rng.randrange(4)
            side=sorted(rng.sample(range(800,1201,5),count))
            bands=[(k,rng.randint(-1799,1800),rng.randint(1,10)) for k in side]
            bands.append((rng.choice([1000,1000,1000,rng.randint(800,1200)]),
                          rng.randint(10,320),100-sum(t[2] for t in bands)))
            a=[v for row in sorted(bands) for v in row]
        x=dict(DEMO,case=case,tones=a)
        try:
            score=challenge(x)["value"]
            if score>high:
                winner,high=x,score
        except ValueError:
            pass
        if session:
            session.progress(step+1)
    return winner


def ledger(items):
    return audit_pairs.ledger(items,PREFIX,TASK,payload,parent_of,evaluate,improved)


def manifest(records):
    return dict(task=TASK,points=0,metric="gap_micro_RMSE_or_max_split_count",limits=LIMITS,
                floors=FLOORS,rails=RAILS,records=records,pending=[r["issue"] for r in pending(records)],
                demo=dict(candidate=DEMO,**challenge(DEMO),stress=stress(DEMO)),
                source="https://eurasip.org/Proceedings/Eusipco/Eusipco2026/pdfs/0002636.pdf#page=4",
                evidence="finite-window same-code test of a recovery bound",join="signal/join.txt",
                protocol="signal/SENSING.md",roles={r:"signal/"+r+".txt" for r in ("challenger","defender")})


if __name__=="__main__":
    import mirror
    try:
        mirror.main(sys.modules[__name__],search)
    except (ValueError,RecursionError,OSError) as exc:
        raise SystemExit(str(exc)) from None
