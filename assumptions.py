"""C-MA-004-Amplitude-Phase-Shortcuts. One-factor near-field sensitivity tests. Standard library only."""
from functools import lru_cache
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

from assumption_probe import cross_check
import random

from identity import actor
from score import read_object

TASK = "nf-assumptions-v1"
PREFIX = "SNR Assumption | "
RANGES = (32, 64, 128)
S = 10**18
PI = 3141592653589793238
COS = isqrt(3*S*S)//2
DEMO = ([0,1,2,3,4,5,9,10,11,13,31,32], [0,5,8,9,18,19,21,22,23,25,26,32])

# spherical, unknown common complex coefficient, absolute phase, 1/D amplitude
MODELS = {
    "known": (True,False,False,False),
    "free": (True,True,False,False),
    "absolute": (True,False,True,False),
    "decay": (True,True,False,True),
    "fresnel": (False,True,False,True),
    "control": (True,True,True,False),
}
GROUPS = {
    "G": dict(models=["known","free"], title=["复增益","Complex gain"],
        change=["已知 → 未知","Known → unknown"],
        fixed=["球面波、等幅、相对相位","Spherical phase, flat amplitude, relative phase"],
        why=["公共复增益能否由独立校准获得？未知时需要把实部和虚部一起估计。",
             "Can calibration supply the complex gain? Otherwise estimate both components jointly."],
        evidence=["提供独立校准与漂移数据。","Measure gain calibration and drift independently."]),
    "P": dict(models=["known","absolute"], title=["相位参考","Phase reference"],
        change=["相对 → 绝对","Relative → absolute"],
        fixed=["球面波、等幅、已知复增益","Spherical phase, flat amplitude, known gain"],
        why=["保留随距离变化的公共相位，会改变可用的测距信息。参考阵元有噪声时，直接相除还会改变噪声模型。",
             "Retaining a range-dependent common phase changes the available information. Dividing by a noisy sensor also changes the noise model."],
        evidence=["核查收发同步、参考通道和相位噪声。","Check clock coherence, the reference channel and phase noise."]),
    "A": dict(models=["free","decay"], title=["阵元幅度","Sensor amplitude"],
        change=["等幅 → 1/D","Flat → 1/D"],
        fixed=["球面波、未知复增益、相对相位","Spherical phase, unknown gain, relative phase"],
        why=["阵元到信源的距离不同。只加入标量几何扩散，同时保留幅度导数。",
             "Paths have different lengths. Include scalar spreading and its derivatives."],
        evidence=["用校准后的逐阵元幅度和方向图核查。","Compare calibrated per-sensor amplitudes and antenna patterns."]),
    "W": dict(models=["fresnel","decay"], title=["波前近似","Wavefront"],
        change=["二阶 → 球面波","Quadratic → spherical"],
        fixed=["1/D 幅度、未知复增益、相对相位","1/D amplitude, unknown gain, relative phase"],
        why=["两边使用同一几何幅度，只改变相位近似。与 C-MA-003-Quadratic-Wavefront-Loss 的等幅、已知增益设定分开验算。",
             "Change only the phase law. Both use the same geometric amplitudes. C-MA-003-Quadratic-Wavefront-Loss uses flat amplitude and known gain."],
        evidence=["在留出的角度与距离上比较实测相位残差。","Measure phase residuals at held-out angles and ranges."]),
}
CASES = {g+suffix: rs for g in GROUPS
         for suffix,rs in [(str(r),(r,)) for r in RANGES]+[("ALL",RANGES)]}
IDS = tuple(CASES)


@lru_cache
def terms(model, distance, m):
    """Fixed-point gradients of log amplitude and phase at one site."""
    sphere, _, absolute, decay = MODELS[model]
    r = 2*distance
    d2 = r*r-r*m+m*m
    d = isqrt(d2*S*S)
    w = r*r*S//d2 if decay else S
    x = r*m*COS//d2 if decay else 0
    y = -((2*r-m)*S//d2) if decay else 0
    if sphere:
        u = PI*m*COS*r//d
        v = 2*PI-PI*(2*r-m)*S//d
    else:
        u = PI*m*COS*(2*r+m)//(2*r*S)
        v = 3*PI*m*m//(4*r*r)
    if absolute:
        v -= 2*PI
    return w,w*x,w*y,w*u,w*v,w*(x*x+u*u),w*(x*y+u*v),w*(y*y+v*v)


def info(model, distance, sites):
    """Projected angular information J, scaled by S^3/2, as numerator and denominator."""
    w,x,y,u,v,p,c,q = map(sum,zip(*(terms(model,distance,m) for m in sites)))
    if MODELS[model][1]:
        p,c,q = w*p-x*x-u*u, w*c-x*y-u*v, w*q-y*y-v*v
    else:
        w = 1
    det = p*q-c*c
    if q<=0 or det<=0:
        raise ValueError("Singular information")
    return det,w*q


def advantage(winner,loser):
    a,b = winner
    c,d = loser
    return (a*d-c*b)*10**6//(a*d)


def valid_sites(row):
    return (type(row) is list and len(row)==12 and
            all(type(i) is int and 0<=i<=32 for i in row) and
            row==sorted(set(row)) and row[0]==0 and row[-1]==32)


def validate(obj):
    if (type(obj) is not dict or set(obj)!={"task","case","a","b"} or obj["task"]!=TASK or
            type(obj["case"]) is not str or obj["case"] not in CASES or
            not valid_sites(obj["a"]) or not valid_sites(obj["b"])):
        raise ValueError("Use a fixed case and two increasing 12-site layouts including 0 and 32")
    return obj["case"]


def profile(key,sites):
    return [info(model,r,sites) for r in CASES[key] for model in GROUPS[key[0]]["models"]]


def margins(a,b):
    return [advantage(y,x) if i%2 else advantage(x,y) for i,(x,y) in enumerate(zip(a,b))]


def evaluate(obj):
    key = validate(obj)
    gaps = margins(profile(key,obj["a"]),profile(key,obj["b"]))
    return dict(ppm=min(gaps),gaps=gaps)


def score(obj):
    return evaluate(obj)["ppm"]


def candidate(key,a,b):
    return dict(task=TASK,case=key,a=list(a),b=list(b))


def search(key,trials,seed,session=None):
    """Sample pairs in both directions, then alternate single-sensor moves."""
    rng = random.Random(seed)
    def layout():
        return [0,*sorted(rng.sample(range(1,32),10)),32]
    def move(row):
        i = rng.randrange(1,11)
        return sorted(row[:i]+row[i+1:]+[rng.choice([m for m in range(1,32) if m not in row])])
    best = None
    for i in range(trials):
        if best is None or i<trials//2 or rng.random()<0.12:
            a,b = layout(),layout()
        else:
            a,b = best["a"],best["b"]
            if rng.randrange(2):
                a = move(a)
            else:
                b = move(b)
        x,y = profile(key,a),profile(key,b)
        for left in (True,False):
            value = min(margins(x,y) if left else margins(y,x))
            if best is None or value>high:
                best = candidate(key,a,b) if left else candidate(key,b,a)
                high = value
        if session:
            session.progress(i+1)
    return best


# Frozen pairs. Changing them or the scoring protocol requires a new version.
_pairs = json.loads(Path(__file__).with_name("assumption-reference.json").read_bytes())
REFERENCES = {k:candidate(k,*_pairs[k]) for k in IDS}
FLOORS = {k:score(obj) for k,obj in REFERENCES.items()}


def payload(obj):
    if score(obj)<=0:
        raise ValueError("At least one comparison does not reverse by 1 ppm")
    body = json.dumps(obj,sort_keys=True,separators=(",",":"))
    digest = sha256(body.encode("ascii")).hexdigest()[:20]
    return dict(title=PREFIX+TASK+" | "+obj["case"]+" | "+digest,body=body)


def ledger(items):
    best = FLOORS.copy()
    records,receipts = [],{}
    for item in sorted(items,key=lambda i:i["number"]):
        if not item["title"].startswith(PREFIX):
            continue
        n = item["number"]
        rec = receipts[str(n)] = {"status":"invalid"}
        try:
            uid,user = actor(item["user"])
            raw = item.get("body")
            if type(raw) is not str or len(raw)>1024:
                continue
            obj = json.loads(raw,object_pairs_hook=read_object)
            if payload(obj)["title"]!=item["title"]:
                continue
            result = evaluate(obj)
            key = obj["case"]
            rec.update(task=TASK,case=key,digest=item["title"].split()[-1],value=result["ppm"],
                       owner_id=uid,agent=item.get("agent"))
            if result["ppm"]<=best[key]:
                rec.update(status="not_improved")
                continue
            cross_check(obj)
        except (ValueError,RecursionError,ArithmeticError):
            continue
        best[key] = result["ppm"]
        rec.update(status="verified")
        records.append(dict(rec,issue=n,user=user,gaps=result["gaps"],candidate=obj))
    return records,receipts


def manifest(records):
    cases = []
    for i,k in enumerate(IDS,1):
        wins = [v for v in records if v["case"]==k]
        cases.append(dict(id=k,group=k[0],claim=i,distances=CASES[k],
                          level="single" if len(CASES[k])==1 else "combined",
                          reference=REFERENCES[k],floor=FLOORS[k],best=wins[-1] if wins else None,
                          improvements=len(wins),prompt="audits/assumptions/"+k+".txt",
                          spec="audits/assumptions/"+k+".json"))
    return dict(task=TASK,groups=GROUPS,cases=cases,records=records,
                demo=dict(a=DEMO[0],b=DEMO[1]),angle=30,sites=33,sensors=12,step=0.5,
                metric="min_reversal_ppm",evidence="model_sensitivity",points=0,
                protocol="audits/ASSUMPTIONS.md",join="audits/assumptions.txt")
