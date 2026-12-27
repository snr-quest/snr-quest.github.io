"""C-MA-003 / C-MA-004 v2. Exact combinatorial optimization on fixed-point local Fisher models."""
from functools import lru_cache
from hashlib import sha256
from math import asin, isclose, isqrt
from assumption_probe import full_bound
import json
from identity import actor
from score import read_object

S = 10**14
PI = 314159265358979
TASKS = {"crb-design-v2": "C", "nf-design-v2": "AW"}
PAIRS = {"C": ("quad","sphere"), "A": ("flat","spread"), "W": ("fresnel","spread")}
BANDS = {32:(2400,4799),64:(4800,9599),128:(9600,16000)}
UNIFORM = tuple(round(i*32/11) for i in range(12))
PREFIX = "SNR Design | "


def cases(task):
    return [f+str(d) for f in TASKS[task] for d in BANDS]


def candidate(key,r,s):
    task = next(t for t in TASKS if key in cases(t))
    return dict(task=task,case=key,range100=r,sin10000=s)


def validate(x):
    if (type(x)!=dict or set(x)!={"task","case","range100","sin10000"} or
        type(x["task"])!=str or x["task"] not in TASKS or x["case"] not in cases(x["task"])):
        raise ValueError("Use a v2 task, case, range100 and sin10000 only")
    lo,hi = BANDS[int(x["case"][1:])]
    if (type(x["range100"])!=int or not lo<=x["range100"]<=hi or
        type(x["sin10000"])!=int or abs(x["sin10000"])>7500):
        raise ValueError("Outside the fixed range band or direction grid")
    return x["case"]


def coefficients(model,r100,s10000):
    # r = 2R in half wavelengths, direction s = sin(theta).
    # Angle derivatives divided by cos(theta), common to all designs.
    r = 2*r100*S//100
    s = s10000*S//10000
    rows = []
    for m in range(33):
        d2 = r*r - 2*r*m*s + (m*S)**2
        d = isqrt(d2)
        w,x,y = S,0,0
        if model in ("spread","fresnel"):
            w = S*r*r//d2
            x = S*S*r*m//d2
            y = -(2*S*S*(r-m*s)//d2)
        if model=="quad":
            # Projecting out m² removes the entire quadratic correction.
            u,v = PI*m,PI*m*m
        elif model=="fresnel":
            u = PI*m*(r+s*m)//r
            v = PI*(S*S-s*s)*m*m//(r*r)
        else:
            u = PI*m*r//d
            v = 2*PI*(d-r+m*s)//d
        rows.append((w,x,y,u,v))
    return rows


def moments(row):
    w,x,y,u,v = row
    return w,w*x,w*y,w*u,w*v,w*(x*x+u*u),w*(x*y+u*v),w*(y*y+v*v)


def projection(t,free):
    w,x,y,u,v,p,h,q = t
    if free:
        p,h,q = w*p-x*x-u*u, w*h-x*y-u*v, w*q-y*y-v*v
    else:
        w,x,y,u,v = 1,0,0,0,0
    return p*q-h*h,w*q,h,q,x*q-y*h,u*q-v*h


def information(rows,sites,free):
    return projection(tuple(map(sum,zip(*(moments(rows[m]) for m in sites)))),free)[:2]


def optimize(rows,free,size=12):
    """Support the projected information by an additive residual upper bound."""
    mom = list(map(moments,rows))
    last = len(rows)-1
    k = size-2
    interior = range(1,last)
    def value(sites):
        return projection(tuple(map(sum,zip(*(mom[i] for i in sites)))),free)
    # A good feasible starting design only tightens pruning. It cannot decide the winner.
    best = tuple(round(i*last/(size-1)) for i in range(size))
    num,den = value(best)[:2]
    while True:
        prev = best
        outside = set(interior)-set(prev)
        for old in prev[1:-1]:
            t = tuple(map(sum,zip(*(mom[m] for m in prev if m!=old))))
            for new in outside:
                n,d = projection(tuple(a+b for a,b in zip(t,mom[new])),free)[:2]
                if n*den>num*d:
                    num,den = n,d
                    best = tuple(sorted((set(prev)-{old})|{new}))
        if prev==best:
            break
    _,scale,h,q,ax,au = value(best)
    scale2 = scale**2
    costs = [w*((x*scale-y*h*(scale//q)-ax)**2+(u*scale-v*h*(scale//q)-au)**2)
             for w,x,y,u,v in rows]
    order = sorted(interior,key=lambda m:-costs[m])
    sums = [0]
    for m in order:
        sums.append(sums[-1]+costs[m])
    chosen = []
    checked = 0
    def visit(start,left,cost):
        nonlocal num,den,best,checked
        # Any completion is bounded by fitting the incumbent nuisance parameters
        # instead of minimizing the residual on that completion.
        if (cost+sums[start+left]-sums[start])*den < num*scale2:
            return
        if not left:
            checked+=1
            sites = (0,*sorted(chosen),last)
            n,d = value(sites)[:2]
            if n*den>num*d or (n*den==num*d and sites<best):
                num,den,best = n,d,sites
            return
        for p in range(start,len(order)-left+1):
            if (cost+sums[p+left]-sums[p])*den < num*scale2:
                break
            chosen.append(order[p])
            visit(p+1,left-1,cost+costs[order[p]])
            chosen.pop()
    visit(0,k,costs[0]+costs[-1])
    return best,checked


@lru_cache(maxsize=2048)
def design(model,r,s):
    rows = coefficients(model,r,s)
    free = model not in ("quad","sphere")
    return optimize(rows,free)[0]


def evaluate(x):
    case = validate(x)
    r,s = x["range100"],x["sin10000"]
    simple,reference = PAIRS[case[0]]
    a = design(simple,r,s) if simple!="quad" else design("quad",3200,0)
    b = design(reference,r,s)
    rows = coefficients(reference,r,s)
    free = case[0]!="C"
    (an,ad),(bn,bd),(un,ud) = [information(rows,z,free) for z in (a,b,UNIFORM)]
    delta = bn*ad-an*bd
    if delta<0 or an<=0 or un<=0:
        raise ArithmeticError("Invalid reference optimum")
    value = 10**6*delta//(bn*ad)
    out = dict(value=value,penalty=10**6*delta//(an*bd),
               uniform_loss=10**6*(bn*ud-un*bd)//(bn*ud),simple=list(a),optimal=list(b))
    if case[0] in ("A","W"):
        other = PAIRS["W" if case[0]=="A" else "A"][0]
        pa = design(other,r,s)
        pn,pd = information(rows,pa,True)
        pdelta = bn*pd-pn*bd
        if pdelta<0 or pn<=0:
            raise ArithmeticError("Invalid peer reference optimum")
        peer_value = 10**6*pdelta//(bn*pd)
        out.update(peer_value=peer_value,diff=value-peer_value)
    return out


def paired_grid():
    """Exact same-point A vs W comparison across representative operating points."""
    points = ((32,3200,0),(32,3200,2500),(32,3200,5000),(32,3200,7500),
              (64,6400,5000),(64,6400,7500),(128,12800,5000),(128,12800,7500))
    rows = []
    for band,r,s in points:
        res = evaluate(candidate(f"A{band}",r,s))
        rows.append(dict(band=band,range100=r,sin10000=s,
                         a_loss=res["value"],w_loss=res["peer_value"],diff=res["diff"]))
    return rows


def cross_check(x,result):
    """Independent finite differences of the complex mean and a full Fisher solve."""
    case = validate(x)
    r,s = x["range100"],x["sin10000"]
    free = case[0]!="C"
    for model in PAIRS[case[0]]:
        spec=(model not in ("quad","fresnel"),free,False,model in ("fresnel","spread"))
        rows=coefficients(model,r,s)
        for layout in (result["simple"],result["optimal"],UNIFORM):
            n,den=information(rows,layout,free)
            bound=S**3*den/(2*n*(1-(s/10000)**2))
            other=full_bound(layout,r/100,spec,asin(s/10000))
            if not isclose(bound,other,rel_tol=5e-6):
                raise ValueError("Independent Fisher calculation disagrees")


def payload(x):
    case = validate(x)
    body=json.dumps(x,sort_keys=True,separators=(",",":"))
    digest=sha256(body.encode("ascii")).hexdigest()[:20]
    return dict(title=PREFIX+x["task"]+" | "+case+" | "+digest,body=body)


def control(case):
    return candidate(case,100*int(case[1:]),5000)


def target(case,records):
    return max([evaluate(control(case))["value"]]+[r["value"] for r in records if r["case"]==case])


def ledger(items):
    records,receipts = [],{}
    seen = set()
    for item in sorted(items,key=lambda i:i["number"]):
        if not item["title"].startswith(PREFIX):
            continue
        n = item["number"]
        rec = receipts[str(n)] = dict(status="invalid")
        try:
            uid,user = actor(item["user"])
            raw = item.get("body")
            if type(raw)!=str or len(raw)>512:
                continue
            x = json.loads(raw,object_pairs_hook=read_object)
            if payload(x)["title"]!=item["title"]:
                continue
            digest = item["title"].split()[-1]
            if digest in seen:
                rec["status"]="duplicate"
                continue
            seen.add(digest)
            result = evaluate(x)
            cross_check(x,result)
        except (ValueError,RecursionError,ArithmeticError):
            continue
        case = x["case"]
        rec.update(task=x["task"],case=case,value=result["value"],owner_id=uid,
                   digest=digest,agent=item.get("agent"))
        if rec["value"]<=target(case,records):
            rec["status"]="not_improved"
            continue
        rec["status"]="verified"
        records.append({**rec,**result,"issue":n,"user":user,"candidate":x})
    return records,receipts


def manifest(task,records,old):
    records=[v for v in records if v["task"]==task]
    paths=[]
    for i,k in enumerate(cases(task),1):
        x=control(k)
        baseline=evaluate(x)
        cross_check(x,baseline)
        paths.append(dict(id=k,claim=i,band=BANDS[int(k[1:])],models=PAIRS[k[0]],
                          reference=x,baseline=baseline,floor=baseline["value"],
                          best=next((v for v in reversed(records) if v["case"]==k),None),
                          prompt=f"audits/design/{k}.txt",spec=f"audits/design/{k}.json"))
    page="crb" if task=="crb-design-v2" else "assumptions"
    out = dict(task=task,metric="reference_information_loss_ppm",cases=paths,
               records=records,points=0,evidence="conditional_local_crb",uniform=UNIFORM,
               protocol="audits/DESIGN.md",join=f"audits/{page}.txt",archive=f"audits/{page}-v1.json",
               history=[{k:r[k] for k in ("user","issue","task","value")} for r in old])
    if task=="nf-design-v2":
        out["paired_grid"] = paired_grid()
    return out
