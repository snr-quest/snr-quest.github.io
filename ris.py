"""MA-007. Deterministic integer replay on Zenodo 19847860. See RIS.md."""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re

from identity import actor, valid_id
from score import read_object

TASK = "ris-300-v1"
PREFIX = "SNR RIS | "
LIMITS = {"T08":8000,"T10":10000,"T12":12000,"T15":15000}
SLICE = Path(__file__).with_name("ris-slice.json")
SHA = "502289fad0dcb28f854a470f59479800f4a227bf9d6a8360e443c0647c747387"
raw = SLICE.read_bytes()
if sha256(raw).hexdigest()!=SHA:
    raise RuntimeError("MA-007 data mismatch. Check ris_extract.py before publishing.")
DATA = json.loads(raw)
GRID = DATA["GHz"]
DEMO = dict(task=TASK,role="challenger",case="T10",start=298,end=306,left=-350,right=-250)


def validate(x):
    if (type(x) is not dict or x.get("task")!=TASK or type(x.get("case")) is not str
            or x["case"] not in LIMITS or x.get("role") not in ("challenger","defender")):
        raise ValueError("Expected an MA-007 case and role")
    if x["role"]=="challenger":
        if (set(x)!={"task","role","case","start","end","left","right"}
                or any(type(x[k]) is not int for k in ("start","end","left","right"))
                or x["start"] not in GRID or x["end"] not in GRID or x["end"]-x["start"]<4
                or not -360<=x["left"]<=-330 or not -270<=x["right"]<=-240):
            raise ValueError("Use 3+ adjacent samples and allowed mirror windows")
    elif (set(x)!={"task","role","case","issue","digest","shift","corrected"}
          or not valid_id(x["issue"]) or type(x["digest"]) is not str
          or not re.fullmatch("[0-9a-f]{20}",x["digest"]) or type(x["shift"]) is not int
          or not -10<=x["shift"]<=10 or type(x["corrected"]) is not list
          or not 3<=len(x["corrected"])<=25 or any(type(v) is not int for v in x["corrected"])):
        raise ValueError("Expected Issue, digest, common shift and measured mdB vector")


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
    if x["role"]!="challenger":
        raise ValueError("Expected a challenge")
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


def defense(parent):
    x = parent["candidate"]
    s = stress(x)
    return dict(task=TASK,role="defender",case=x["case"],issue=parent["issue"],
                digest=parent["digest"],shift=s["shift"],corrected=s["corrected"])


def parent_of(x,records):
    parent = next((r for r in records if r["issue"]==x["issue"]),None)
    if (not parent or parent["candidate"].get("role")!="challenger"
            or parent["candidate"].get("case")!=x["case"] or parent["digest"]!=x["digest"]
            or payload(parent["candidate"])["title"].split()[-1]!=x["digest"]):
        raise ValueError("Missing or stale challenge")
    return parent


def evaluate(x,records=()):
    validate(x)
    if x["role"]=="challenger":
        return challenge(x)
    result = stress(parent_of(x,records)["candidate"])
    if any(x[key]!=result[key] for key in ("shift","corrected")):
        raise ValueError("Stress certificate mismatch")
    return result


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


def available(case,records):
    # Publish availability, never the location of an unclaimed improvement.
    return any(improved(x,result,records)
               for left in range(-360,-329) for right in range(-270,-239)
               for x,result in options(case,left,right))


def pending(records):
    done = {r["candidate"]["issue"] for r in records if r["role"]=="defender"}
    return [r for r in records if r["role"]=="challenger" and r["issue"] not in done]


def ledger(items):
    records,receipts = [],{}
    for item in sorted(items,key=lambda r:r["number"]):
        if not item["title"].startswith(PREFIX):
            continue
        n = item["number"]
        rec = receipts[str(n)] = dict(status="invalid")
        try:
            uid,user = actor(item["user"])
            raw = item.get("body")
            if type(raw) is not str or len(raw.encode("utf8"))>1024:
                continue
            x = json.loads(raw,object_pairs_hook=read_object)
            if payload(x)["title"]!=item["title"]:
                continue
            rec.update(task=TASK,case=x["case"],role=x["role"],owner_id=uid,
                       agent=item.get("agent"),digest=item["title"].split()[-1])
            if x["role"]=="defender":
                try:
                    parent = parent_of(x,records)
                except ValueError:
                    rec.update(status="stale")
                    continue
                if uid==parent["owner_id"]:
                    rec.update(status="self_review")
                    continue
                if parent not in pending(records):
                    rec.update(status="duplicate")
                    continue
            result = evaluate(x,records)
            if x["role"]=="challenger" and not improved(x,result,records):
                rec.update(status="not_improved")
                continue
        except (ValueError,RecursionError,OverflowError):
            continue
        rec.update(status="verified",value=result["value"])
        records.append(dict(result,**dict(rec,issue=n,user=user,candidate=x)))
    return records,receipts


def manifest(records):
    return dict(task=TASK,points=0,metric="margin_or_corrected_min_mdB",limits=LIMITS,
                available=[k for k in LIMITS if available(k,records)],
                records=records,pending=[r["issue"] for r in pending(records)],
                demo=dict(candidate=DEMO,**challenge(DEMO),stress=stress(DEMO)),
                source=DATA["source"],credit=DATA["credit"],license=DATA["license"],
                sha256=SHA,data="audits/ris-slice.json",evidence="3-bit simulation and measured S21",
                join="audits/ris.txt",protocol="audits/RIS.md",
                roles={r:"audits/"+r+".txt" for r in ("challenger","defender")})
