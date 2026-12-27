"""C-MA-002-Cell-Area-Approximation. Certificate verifier for a reversal under tied source-cell subdivision."""
import cmath
from functools import lru_cache
import hashlib
import json
import math
import re

from score import read_object
from identity import actor

TASK = "sim-rs-v1"
PAPER = "https://arxiv.org/pdf/2309.02687v2#page=4"
SCOPE = "Numerical ranking reversal in a one-hop scalar diffraction test"
PREFIX = "SNR Diffraction | "
LAYERS = tuple(range(2,11))
GRIDS = (1,8,16,32,"G12")
SCALE = 10**10
DEN = (49*SCALE)**2
MIN_PPM = 1000
DRIFT_PPM = 500
COORDS = tuple(divmod(i,7) for i in range(49))
PHASES = (1, 1j, -1, -1j)
# Public starting points. 128 random masks, seed 2026 + L, plus searches at L3, L7.
REFERENCES = {
    2: "0100130111202320030133203300223333133111022230331",
    3: "0022210332102122321103222330320320022211302322021",
    4: "0011210003321130030220122001200201013003030311022",
    5: "0230222322033230202302103300230233013233210002130",
    6: "0310033313000230322130313012012201021311312320132",
    7: "0112000022110103233233202122210111312101221120300",
    8: "0231113301231010210003010221331311222200213320310",
    9: "0111301323311311110000300300113002222030320001113",
    10: "0221031131232112030200222110022200111030303310012",
}


@lru_cache(maxsize=9)
def baseline(layer):
    return verify(dict(task=TASK,layer=layer,mask=REFERENCES[layer]))


def manifest(rows):
    return dict(task=TASK,audit="C-MA-002-Cell-Area-Approximation",paper=PAPER,equations=[1,2,3,4],
                scope=SCOPE,protocol="RS.md",join="join.txt",grids=GRIDS,
                scale=SCALE,drift_ppm=DRIFT_PPM,min_ppm=MIN_PPM,tracks=rows,
                entries=sum(len(row["history"]) for row in rows),
                weights={str(n):[taps(n,q) for q in GRIDS] for n in LAYERS})


def check_layer(layer):
    if type(layer) is not int or layer not in LAYERS:
        raise ValueError("Expected integer spacing index L = 2..10")


def check_mask(mask):
    if type(mask) is not str or not re.fullmatch(r"0[0123]{48}",mask):
        raise ValueError("A phase mask is 49 digits from 0 to 3 with first digit 0")


def kernel(z,x,y):
    # An et al. (3), lambda=1, cos(chi)=z/d, before the source area factor.
    d2 = x*x+y*y+z*z
    d = math.sqrt(d2)
    return z/d2 * (1/(math.tau*d)-1j) * cmath.exp(1j*math.tau*d)


def nodes(q):
    if q!="G12":
        return [(((i+.5)/q-.5)/2, .5/q) for i in range(q)]
    # Gauss-Legendre on [-1/4, 1/4]. Independent node placement and weights.
    out=[]
    for j in range(1,13):
        x=math.cos(math.pi*(j-.25)/12.5)
        for _ in range(12):
            prev,cur=1,x
            for k in range(2,13):
                prev,cur=cur,((2*k-1)*x*cur-(k-1)*prev)/k
            derivative=12*(x*cur-prev)/(x*x-1)
            if abs(cur)<1e-15:
                break
            x-=cur/derivative
        out.append((x/4, .5/((1-x*x)*derivative**2)))
    return out


@lru_cache(maxsize=45)
def taps(layer,q):
    check_layer(layer)
    if q not in GRIDS:
        raise ValueError("Unknown quadrature")
    # One uniform half-wavelength square per upstream cell. Target stays at center.
    z = 5/layer
    offsets = nodes(q)
    result = []
    for i in range(7):
        for j in range(i+1):
            vals = [kernel(z,i/2+x,j/2+y)*wx*wy for x,wx in offsets for y,wy in offsets]
            result.append(tuple(round(math.fsum(part)*SCALE) for part in
                                ((v.real for v in vals),(v.imag for v in vals))))
    return tuple(result)


def offset_index(a,b):
    u,v = sorted((abs(a[0]-b[0]),abs(a[1]-b[1])))
    return v*(v+1)//2+u


@lru_cache(maxsize=45)
def matrix(layer,q):
    weights = [complex(*pair) for pair in taps(layer,q)]
    return [[weights[offset_index(a,b)] for b in COORDS] for a in COORDS]


def waves(layer,q,mask):
    # Integer IQ components. Rotations by i and sums are exact below 2**53.
    phase = [PHASES[int(c)] for c in mask]
    return [sum(w*s for w,s in zip(row,phase)) for row in matrix(layer,q)]


def power(values,mask):
    h = sum(v*PHASES[int(c)] for v,c in zip(values,mask))
    return int(h.real)**2 + int(h.imag)**2


def optimize(values):
    """Exact four-phase optimum for fixed illumination by a support-direction sweep.

    At direction pi/4 place every phasor in the first quadrant. As the direction
    moves through pi/2, each crosses a single boundary and rotates by +i. Sort by
    slope using integer cross products. Exclude non-unique optima modulo rotation.
    """
    from functools import cmp_to_key
    dirs = []
    mask = []
    for j,v in enumerate(values):
        if v == 0:
            return None
        rot = 0
        while v.real<=0 or v.imag<0:
            rot += 1
            v *= 1j
        mask.append(rot)
        dirs.append((int(v.real),int(v.imag),j))
    dirs.sort(key=cmp_to_key(lambda a,b:a[1]*b[0]-b[1]*a[0]))
    x = sum(a for a,b,j in dirs)
    y = sum(b for a,b,j in dirs)
    best, index, tie = x*x+y*y, 0, False
    for t,(a,b,j) in enumerate(dirs[:-1],1):
        x -= a+b
        y += a-b
        c,d,_ = dirs[t]
        if b*c==d*a:
            continue
        value=x*x+y*y
        if value>best:
            best,index,tie=value,t,False
        elif value==best:
            tie=True
    if tie:
        return None
    for a,b,j in dirs[:index]:
        mask[j]=(mask[j]+1)%4
    return "".join(str((m-mask[0])%4) for m in mask)


def evaluate(layer,mask):
    check_layer(layer)
    check_mask(mask)
    coarse = waves(layer,1,mask)
    fine = waves(layer,32,mask)
    a,b = optimize(coarse),optimize(fine)
    if a is None or b is None:
        raise ValueError("Ambiguous optimum")
    pairs = []
    for q in GRIDS:
        vals = coarse if q==1 else fine if q==32 else waves(layer,q,mask)
        pairs.append([power(vals,a),power(vals,b)])
    gaps = [x-y if j==0 else y-x for j,(x,y) in enumerate(pairs)]
    drift = max(abs(i-j) for i,j in zip(*pairs[-2:]))
    score = min(gaps)*10**6//DEN
    stable = drift*10**6 <= DRIFT_PPM*DEN
    pa,pb = pairs[-1]
    loss_ppm = (pb-pa)*10**6//pb if pb>0 else 0
    loss_db = round(10*math.log10(pb/pa),3) if pa>0 and pb>0 else None
    return dict(layer=layer,mask=mask,a=a,b=b,ppm=score,stable=stable,
                drift_ppm=(drift*10**6+DEN-1)//DEN,
                loss_ppm=loss_ppm,loss_db=loss_db,
                powers=[[round(p/DEN,10) for p in pair] for pair in pairs])


def verify(obj):
    if type(obj) is not dict or set(obj)!={"task","layer","mask"} or obj["task"]!=TASK:
        raise ValueError("Submit only task, layer and mask")
    result=evaluate(obj["layer"],obj["mask"])
    if not result["stable"] or result["ppm"]<MIN_PPM:
        raise ValueError("Insufficient reversal margin or excessive refinement drift")
    return result


def payload(obj):
    raw=json.dumps(obj,sort_keys=True,separators=(",",":"),ensure_ascii=True)
    digest=hashlib.sha256(raw.encode("ascii")).hexdigest()[:20]
    return dict(title=f"{PREFIX}{TASK} | L{obj['layer']} | {digest}",body=raw)


def ledger(issues=()):
    rows = {n:dict(layer=n,best=baseline(n)["ppm"],reference=baseline(n),history=[]) for n in LAYERS}
    receipts = {}
    for item in sorted(issues,key=lambda i:i["number"]):
        title=item.get("title") or ""
        if "pull_request" in item or item.get("state")!="open" or not title.startswith(PREFIX):
            continue
        number=item["number"]
        if type(number) is not int or not 0<number<2**53 or str(number) in receipts:
            continue
        rec=receipts[str(number)]={"status":"invalid"}
        raw=item.get("body") or ""
        if type(raw) is not str or len(raw.encode("utf8"))>4096:
            continue
        try:
            uid,user=actor(item.get("user"))
            obj=json.loads(raw,object_pairs_hook=read_object)
            if type(obj) is not dict or not {"layer","mask"}<=obj.keys():
                continue
            check_layer(obj["layer"])
            check_mask(obj["mask"])
            if title!=payload(obj)["title"]:
                continue
            cert=verify(obj)
        except (ValueError,RecursionError,OverflowError):
            continue
        row=rows[obj["layer"]]
        rec.update(task=TASK,layer=obj["layer"],digest=title.split()[-1],ppm=cert["ppm"])
        if cert["ppm"]<=row["best"]:
            rec.update(status="no_improvement")
            continue
        rec.update(status="verified",value=cert["ppm"])
        row["best"]=cert["ppm"]
        row["history"].append(dict(cert,issue=number,user=user,owner_id=uid,agent=item.get("agent")))
    return list(rows.values()),receipts
