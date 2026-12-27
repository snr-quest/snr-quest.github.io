"""C-MA-007-RIS-Mirror-Beam. Deterministic integer replay on Zenodo 19847860. See RIS.md."""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

import challenge_ledger

TASK = "ris-300-v1"
SCOPE,UNIT,MAX_TRIALS = "mirror","mdB",961
PREFIX = "SNR RIS | "
FROZEN = True
LIMITS = {"T08":8000,"T10":10000,"T12":12000,"T15":15000}
SLICE = Path(__file__).with_name("ris-slice.json")
SHA = "502289fad0dcb28f854a470f59479800f4a227bf9d6a8360e443c0647c747387"
raw = SLICE.read_bytes()
if sha256(raw).hexdigest()!=SHA:
    raise RuntimeError("C-MA-007-RIS-Mirror-Beam data mismatch. Check ris_extract.py before publishing.")
DATA = json.loads(raw)
GRID = DATA["GHz"]
DEMO = dict(task=TASK,role="challenger",case="T10",start=298,end=306,left=-350,right=-250)


def validate(x):
    if (type(x) is not dict or x.get("task")!=TASK or type(x.get("case")) is not str
            or x["case"] not in LIMITS or x.get("role")!="challenger"):
        raise ValueError("Expected an C-MA-007-RIS-Mirror-Beam case and role")
    if (set(x)!={"task","role","case","start","end","left","right"}
            or any(type(x[k]) is not int for k in ("start","end","left","right"))
            or x["start"] not in GRID or x["end"] not in GRID or x["end"]-x["start"]<4
            or not -360<=x["left"]<=-330 or not -270<=x["right"]<=-240):
        raise ValueError("Use 3+ adjacent samples and allowed mirror windows")


def payload(x):
    validate(x)
    body = json.dumps(x,sort_keys=True,separators=(",",":"))
    digest = sha256(body.encode("ascii")).hexdigest()[:20]
    return dict(title=PREFIX+TASK+" | "+x["case"]+" | "+digest,body=body)


@lru_cache(maxsize=4096)
def peaks(source,lo,hi):
    data = DATA[source]
    inds = [i for i,a in enumerate(data["angle_udeg"]) if lo*100000<=a<=hi*100000]
    return tuple(max(row[i] for i in inds) for row in data["mdB"])


def contrast(source,left,right,shift=0):
    main = peaks(source,250+shift,350+shift)
    mirror = peaks(source,left+shift,right+shift)
    return [p-q for p,q in zip(main,mirror)]


def band(x):
    return slice(GRID.index(x["start"]),GRID.index(x["end"])+1)


def challenge(x):
    validate(x)
    t = LIMITS[x["case"]]
    s,m = [contrast(k,x["left"],x["right"])[band(x)] for k in ("sim","meas")]
    value = min(min(s)-t,t-max(m))
    if value<=0:
        raise ValueError("All selected samples must satisfy simulation > limit > measurement")
    return dict(value=value,count=len(s),sim=s,meas=m)


def stress(x):
    """Most favorable single instrument offset, then a shared +1 dB differential."""
    challenge(x)
    t = LIMITS[x["case"]]
    def trial(k):
        values = [v+1000 for v in contrast("meas",x["left"],x["right"],k)[band(x)]]
        return (sum(v>=t for v in values),min(values),-abs(k),-k),values
    (rescued,minimum,_,neg),values = max(trial(k) for k in range(-10,11))
    state = "cleared" if rescued==len(values) else "narrowed" if rescued else "robust"
    return dict(shift=-neg,corrected=values,rescued=rescued,count=len(values),value=minimum,state=state)


def improved(x,result,records):
    # Suppress copies of the published exploratory example, including trimmed bands.
    if x["case"]=="T10" and x["start"]>=298 and x["end"]<=306:
        return False
    return not any(r["role"]=="challenger" and r["case"]==x["case"]
                   and r["count"]>=result["count"] and r["value"]>=result["value"]
                   for r in [CONTROL,*records])


CONTROL = dict(case="T10",role="challenger",**challenge(DEMO))


def options(case,left,right):
    """Return challengers on every strictly crossing sub-band in this sector."""
    t = LIMITS[case]
    sim,meas = (contrast(k,left,right) for k in ("sim","meas"))
    margins = [min(s-t,t-m) for s,m in zip(sim,meas)]
    for i,start in enumerate(GRID):
        gap = margins[i]
        for j in range(i,len(margins)):
            gap = min(gap,margins[j])
            if gap<=0:
                break
            if j-i>=2:
                x = dict(task=TASK,role="challenger",case=case,start=start,end=GRID[j],
                         left=left,right=right)
                yield x,dict(count=j-i+1,value=gap)


def frontier():
    """Return the exact non-dominated finite Pareto frontier per threshold."""
    out = {}
    for case in LIMITS:
        best_by_count = {}
        for left in range(-360,-329):
            for right in range(-270,-239):
                for x,res in options(case,left,right):
                    if case=="T10" and x["start"]>=298 and x["end"]<=306:
                        continue
                    if case=="T10" and CONTROL["count"]>=res["count"] and CONTROL["value"]>=res["value"]:
                        continue
                    c,v = res["count"],res["value"]
                    key = (x["start"],x["end"],x["left"],x["right"])
                    prev = best_by_count.get(c)
                    if not prev or v>prev[0] or (v==prev[0] and key<prev[1]):
                        best_by_count[c] = (v,key,x)
        rows = []
        max_v = -1
        for c in sorted(best_by_count,reverse=True):
            v,_,x = best_by_count[c]
            if v>max_v:
                rows.append(dict(candidate=x,**challenge(x),stress=stress(x)))
                max_v = v
        out[case] = rows
    return out


def available(case,records):
    if FROZEN:
        return False
    # Publish availability, never the location of an unclaimed improvement.
    return any(improved(x,result,records)
               for left in range(-360,-329) for right in range(-270,-239)
               for x,result in options(case,left,right))


def ledger(items):
    return challenge_ledger.ledger(items,PREFIX,TASK,payload,challenge,improved)


def manifest(records):
    return dict(task=TASK,points=0,metric="margin_mdB",limits=LIMITS,frozen=FROZEN,
                available=[k for k in LIMITS if available(k,records)],
                frontier=frontier(),
                records=records,
                demo=dict(candidate=DEMO,**challenge(DEMO),stress=stress(DEMO)),
                source=DATA["source"],credit=DATA["credit"],license=DATA["license"],
                sha256=SHA,data="audits/ris-slice.json",evidence="3-bit simulation and measured S21",
                join="audits/ris.txt",protocol="audits/RIS.md",
                roles={"challenger":"audits/challenger.txt"})
