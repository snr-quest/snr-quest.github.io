"""C-MA-006-Sidelobe-Underestimate, SENF angular energy. See SENF.md for the scope of the counterexample."""
from functools import lru_cache
from hashlib import sha256
import json
from math import gcd, log10, floor
from operator import mul
from pathlib import Path
import random

from identity import actor
from score import read_object
import senf_data as data

TASK = "senf-lobes-v1"
PREFIX = "SNR SENF | "
TARGETS = {"F00":210, "F15":262, "F30":315, "F45":367}
BASE = Path(__file__).with_name("senf-reference.json")
SIZE = len(data.ROWS)


def candidate(case,amps):
    return dict(task=TASK,case=case,amps=amps)


def validate(obj):
    if (type(obj) is not dict or set(obj)!={"task","case","amps"} or obj["task"]!=TASK
            or type(obj["case"]) is not str or obj["case"] not in TARGETS):
        raise ValueError("Expected a SENF task, case and amps")
    amps = obj["amps"]
    if (type(amps) is not list or len(amps)!=32 or
            any(type(x) is not int or not 1<=x<=8 for x in amps) or gcd(*amps)!=1):
        raise ValueError("Use 32 integer amplitudes from 1 to 8 with gcd 1")
    return obj["case"]


@lru_cache(maxsize=len(TARGETS))
def basis(case):
    # A phase-only spherical focus with a variable, real, positive amplitude taper.
    k = TARGETS[case]
    terms = []
    for port in data.fields():
        phase = port[0][k].conjugate()/abs(port[0][k])
        terms.append([phase*v for channel in port for v in channel])
    return tuple(zip(*terms))


def combine(case,amps):
    return [sum(map(mul,row,amps)) for row in basis(case)]


def profile(field):
    scalar = [abs(x)**2 for x in field[:SIZE]]
    vector = [sum(abs(field[i])**2 for i in range(j+SIZE,7*SIZE,SIZE)) for j in range(SIZE)]
    def normalize(power):
        top = max(power)
        return [10*log10(max(p/top,1e-5)) for p in power]
    return normalize(scalar),normalize(vector)


def compare(k,s,h):
    """Gate on pointing and half-power shape. Seek an underpredicted resolved side peak."""
    ps,ph = s.index(max(s)),h.index(max(h))
    error = max(abs(u-v) for u,v in zip(s,h) if max(u,v)>=-3)
    main = max(abs(ps-k),abs(ph-k),abs(ps-ph))<=2 and error<=0.75
    best,peak = 0,None
    for i in range(1,len(h)-1):
        if (abs(i-k)<28 or not -30<=h[i]<=-6 or not h[i-1]<h[i]>=h[i+1]
                or min(h[i-1],h[i+1]) < -30):
            continue
        if min(h[min(i,ph):max(i,ph)+1])>h[i]-3:
            continue
        value = floor(1000*min(h[j]-s[j] for j in (i-1,i,i+1)))
        if value>best:
            best,peak = value,i
    def sector_gap(radius):
        if peak is None or peak-radius<0 or peak+radius>=len(h):
            return None
        return round(max(h[peak-radius:peak+radius+1])-max(s[peak-radius:peak+radius+1]),3)
    return dict(value=best if main else 0,peak=peak,main_ok=main,
                main_error_db=round(error,6),peaks=[ps,ph],
                window_db=[[round(s[j],6),round(h[j],6)] for j in range(peak-1,peak+2)] if peak else [],
                sector_db={"3":sector_gap(3),"5":sector_gap(5)})


def evaluate(obj,curves=False):
    key = validate(obj)
    s,h = profile(combine(key,obj["amps"]))
    out = compare(TARGETS[key],s,h)
    if curves:
        out.update(scalar=[round(x,3) for x in s],senf=[round(x,3) for x in h])
    return out


def controls():
    return {case:evaluate(candidate(case,[1]*32),True) for case in TARGETS}


@lru_cache(maxsize=1)
def references():
    # Display-only normalized profiles also allow offline builds without raw fields.
    return json.loads(BASE.read_bytes())


def threshold(case):
    example = references()["example"]
    return max(999,references()["controls"][case]["value"],
               example["value"] if case==example["candidate"]["case"] else 0)


def replay():
    uniform = controls()
    example = references()["example"]
    obj = example["candidate"]
    if uniform!=references()["controls"] or dict(candidate=obj,**evaluate(obj,True))!=example:
        raise ValueError("Reproduction failed. Check the pinned grid, data and model.")
    return dict(status="reproduced",uniform_mdB={k:v["value"] for k,v in uniform.items()},
                example_mdB=example["value"])


def search(case,trials,seed,session=None):
    """Restarted single-coordinate ascent. Recompute the final candidate from scratch."""
    rng = random.Random(seed)
    high = -1
    for step in range(trials):
        if step%64==0:
            amps = [rng.randint(1,8) for _ in range(32)]
            field = combine(case,amps)
            current = -1
        slot = rng.randrange(32)
        trial = amps.copy()
        trial[slot] = rng.choice([x for x in range(1,9) if x!=amps[slot]])
        delta = trial[slot]-amps[slot]
        updated = [v+row[slot]*delta for v,row in zip(field,basis(case))]
        result = compare(TARGETS[case],*profile(updated))
        value = result["value"]
        if value>high:
            high = value
            winner = trial
        if value>=current:
            amps,field,current = trial,updated,value
        if session:
            session.progress(step+1)
    scale = gcd(*winner)
    return candidate(case,[v//scale for v in winner])


def payload(obj):
    key = validate(obj)
    body = json.dumps(obj,sort_keys=True,separators=(",",":"))
    digest = sha256(body.encode("ascii")).hexdigest()[:20]
    return dict(title=PREFIX+TASK+" | "+key+" | "+digest,body=body)


def ledger(items):
    best = {key:threshold(key) for key in TARGETS}
    records,receipts = [],{}
    for item in sorted(items,key=lambda i:i["number"]):
        if not item["title"].startswith(PREFIX):
            continue
        n = item["number"]
        rec = receipts[str(n)] = {"status":"invalid"}
        try:
            uid,user = actor(item["user"])
            raw = item.get("body")
            if type(raw) is not str or len(raw.encode("utf-8"))>512:
                continue
            obj = json.loads(raw,object_pairs_hook=read_object)
            if payload(obj)["title"]!=item["title"]:
                continue
        except (ValueError,RecursionError,OverflowError):
            continue
        # Data unavailable / corrupt must stop verification, never reject users silently.
        result = evaluate(obj)
        key = obj["case"]
        rec.update(task=TASK,case=key,digest=item["title"].split()[-1],value=result["value"],
                   owner_id=uid,agent=item.get("agent"))
        if result["value"]<=best[key]:
            rec.update(status="not_improved")
            continue
        best[key] = result["value"]
        rec.update(status="verified")
        records.append(dict(result,**dict(rec,issue=n,user=user,candidate=obj)))
    return records,receipts


def manifest(records):
    cases = []
    for claim,(key,target) in enumerate(TARGETS.items(),1):
        wins = [x for x in records if x["case"]==key]
        best = wins[-1] if wins else None
        cases.append(dict(id=key,claim=claim,target=target,angle=round((target-210)*900/3142,4),
                          floor=threshold(key),control=references()["controls"][key],best=best,
                          example=references()["example"] if key=="F45" else None,
                          current=evaluate(best["candidate"],True) if best else None,
                          prompt="audits/senf/"+key+".txt",improvements=len(wins)))
    return dict(task=TASK,metric="min_underprediction_mdB",points=0,cases=cases,records=records,
                source=data.SOURCE,sha256=data.HASHES,frequency_hz=10**10,first_row=521,stride=5,samples=SIZE,
                evidence="HFSS simulation",paper="https://arxiv.org/abs/2602.10976",
                join="audits/senf.txt",protocol="audits/SENF.md")
