"""SP-001 v2. Audit Theorem 3 on finite observations. See SENSING.md."""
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
from sensing_certificate import reference

TASK = "error-sensing-v2"
PREFIX = "SNR Sensing | "
SCOPE,UNIT,MAX_TRIALS = "residual","micro-gap or first extra index",5000
LIMITS = {"B04":4,"B06":6,"B08":8,"B09":9}
RADII = {"B04":1,"B06":6,"B08":30,"B09":30}
STEPS = 12
T,H = 2*pi/3,pi/24
DEMO = dict(task=TASK,role="challenger",case="B09",shape=[31,1,125,1])


def validate(x):
    if (type(x) is not dict or x.get("task")!=TASK or type(x.get("case")) is not str
            or x["case"] not in LIMITS or x.get("role") not in ("challenger","defender")):
        raise ValueError("Expected a v2 task, role and case")
    k=RADII[x["case"]]
    if x["role"]=="challenger":
        a=x.get("shape")
        if (set(x)!={"task","role","case","shape"} or type(a) is not list
                or not 4<=len(a)<=15 or any(type(v) is not int for v in a)
                or a[0]!=k+len(a)-3 or not 1<=a[1]<=20 or not 25<=a[2]<=250
                or any(abs(v)>100 for v in a[3:]) or not any(a[3:])):
            raise ValueError("Use [N,width,anchor,w(K+1),...,w(N)] with K < N <= K+12")
    elif (set(x)!={"task","role","case","issue","digest","checks","probes"}
          or not valid_id(x["issue"]) or type(x["digest"]) is not str
          or not re.fullmatch("[0-9a-f]{20}",x["digest"])
          or type(x["checks"]) is not list or len(x["checks"])!=4
          or type(x["probes"]) is not list or not 1<=len(x["probes"])<=12
          or any(type(v) is not int for v in x["checks"]+x["probes"])):
        raise ValueError("Expected a frozen Issue, four measurements and signed extra probes")


def payload(x):
    validate(x)
    body=json.dumps(x,sort_keys=True,separators=(",",":"))
    digest=sha256(body.encode("ascii")).hexdigest()[:20]
    return dict(title=PREFIX+TASK+" | "+x["case"]+" | "+digest,body=body)


def sinc(z):
    return sin(z)/z if z else 1.


def q(v):
    # Alternating series, x <= 0.099. Avoid subtracting nearly equal numbers.
    z=(v*H/2)**2
    return z*(1/6-z*(1/120-z*(1/5040-z*(1/362880-z/39916800))))


@lru_cache(maxsize=64)
def sine_grid(n):
    return [[sin(m*(2*j+1)*pi/(2*n)) for j in range(n)] for m in range(n+1)]


def assumptions(x):
    validate(x)
    if x["role"]!="challenger":
        raise ValueError("Audit a challenger, not a reply")
    n,d,p,*w=x["shape"]
    k=RADII[x["case"]]
    u=3/(4*n)
    delta=u*d/1000
    lo,hi=u-delta,(2*n-1)*u+delta
    if not (0<delta<u and 0<lo<hi<pi/T and T/H==16 and hi*H/2<.1):
        raise ValueError("Support, alignment or sampling failed")
    return k,n,u,delta,p/1000,w,lo,hi


def proof_audit(k,n,weights):
    # Exact sine orthogonality, not an approximate zero test.
    # 1 <= ell-m <= ell+m < 2n for every m=1..k and active ell.
    if not (k<n and len(weights)==n-k and any(weights) and n+k<2*n):
        raise ValueError("Uncertified finite null direction")
    scale=sum(map(abs,weights))
    g=sine_grid(n)
    b=[fsum(w*g[i][j] for i,w in enumerate(weights,k+1))/scale for j in range(n)]
    return b,[int(w>0)-int(w<0) for w in weights]


def challenge(x):
    k,n,u,delta,anchor,weights,lo,hi=assumptions(x)
    b,probes=proof_audit(k,n,weights)
    c=q(lo)
    top=[c/q((2*j+1)*u-delta) for j in range(n)]
    bottom=[c/q((2*j+1)*u+delta) for j in range(n)]
    cap=anchor+fsum(abs(v)*t for v,t in zip(b,top))
    err=fsum(abs(v)*(t-z) for v,t,z in zip(b,top,bottom))/cap
    grid=sine_grid(n)
    count=2*k+1
    approx=[sinc(delta*T*m)*fsum(v*t*s for v,t,s in zip(b,top,grid[m]))/cap for m in range(1,k+1)]
    samples=sqrt(2*fsum(v*v for v in approx)/count)-err
    energy=sqrt(pi*fsum((v*z)**2 for v,z in zip(b,bottom))/(2*delta*count))/cap
    rhs=H*hi/(2**(LIMITS[x["case"]]+1)*sqrt(c*(2-c)))
    lower=floor(1e6*(samples-1e-8))
    continuous=floor(1e6*(energy-1e-8))
    upper=ceil(1e6*(rhs+1e-8))
    value=min(lower,continuous)-upper
    if value<=0:
        raise ValueError("Both half-distances must exceed the RHS")
    return dict(lower=lower,continuous=continuous,upper=upper,value=value,samples=count,
                first=k+1+next(i for i,v in enumerate(probes) if v))


def stress(x):
    score=challenge(x)
    k,n,u,delta,anchor,weights,lo,hi=assumptions(x)
    _,probes=proof_audit(k,n,weights)
    from sensing_replay import replay
    r=replay(x)
    if (r["probes"]!=probes or r["half_rms"]<score["lower"]/1e6
            or r["half_l2"]<score["continuous"]/1e6 or r["rhs"]>score["upper"]/1e6):
        raise ValueError("Independent integration disagrees with the certificate")
    return dict(value=score["first"],checks=r["checks"],probes=probes,state="finite_only")


def defense(parent):
    x=parent["candidate"]
    from sensing_replay import replay
    result=replay(x)
    return dict(task=TASK,role="defender",case=x["case"],issue=parent["issue"],
                digest=parent["digest"],checks=result["checks"],probes=result["probes"])


def evaluate(x,records=()):
    validate(x)
    if x["role"]=="challenger":
        return challenge(x)
    result=stress(parent_of(x,records)["candidate"])
    if any(x[k]!=result[k] for k in ("checks","probes")):
        raise ValueError("Independent measurements or extra probes disagree")
    return result


def control(case):
    return dict(DEMO,case=case,shape=[RADII[case]+1,1,125,1])


FLOORS={k:challenge(control(k))["value"] for k in LIMITS}


def parent_of(x,records):
    p=next((r for r in records if r["issue"]==x["issue"]),None)
    if (not p or p["task"]!=TASK or p["candidate"]["role"]!="challenger"
            or p["candidate"]["case"]!=x["case"] or p["digest"]!=x["digest"]
            or payload(p["candidate"])["title"].split()[-1]!=x["digest"]):
        raise ValueError("Missing or stale SP-001 challenge")
    return p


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
    rng=random.Random(seed)
    high=threshold(case,records)
    prior=[r["candidate"] for r in records if r["role"]=="challenger" and r["case"]==case]
    base=prior[-1] if prior else control(case)
    winner=None
    for step in range(trials):
        if rng.random()<.5:
            a=(winner or base)["shape"].copy()
            i=rng.randrange(1,len(a))
            a[i]+=rng.choice((-1,1))*rng.randint(1,20)
        else:
            size=rng.randint(1,12)
            a=[RADII[case]+size,rng.randint(1,20),rng.randint(25,150)]
            a.extend(rng.randint(-100,100) for _ in range(size))
        x=dict(DEMO,case=case,shape=a)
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
    return dict(task=TASK,points=0,metric="micro_gap_or_first_extra_index",limits=LIMITS,
                radii=RADII,floors=FLOORS,records=records,pending=[r["issue"] for r in pending(records)],
                demo=dict(candidate=DEMO,**challenge(DEMO),stress=stress(DEMO)),
                certificate=reference(),layers=["Assumption Audit","Proof Audit","Counterexample Search"],
                source="https://eurasip.org/Proceedings/Eusipco/Eusipco2026/pdfs/0002636.pdf#page=4",
                evidence="Exact finite residual collision, sample and continuous norm bounds",
                join="signal/join.txt",protocol="signal/SENSING.md",
                roles={r:"signal/"+r+".txt" for r in ("challenger","defender")})


if __name__=="__main__":
    import mirror
    try:
        mirror.main(sys.modules[__name__],search)
    except (ValueError,RecursionError,OSError) as exc:
        raise SystemExit(str(exc)) from None
