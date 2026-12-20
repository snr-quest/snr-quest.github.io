"""Independent numerical cross-check of SP-001. No input files or claimant code run."""
import json
from math import cos, sin, pi, fsum, sqrt, floor
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))


def simpson(n):
    return [((1 if i in (0,n) else 4 if i%2 else 2)/(3*n)) for i in range(n+1)]


def replay(x):
    """Integrate the original spectrum and the projection cell separately."""
    a=x["tones"]
    h=pi/24
    freq,cell=simpson(64),simpson(64)
    sources=[]
    for k,p,w in zip(a[::3],a[1::3],a[2::3]):
        lo=(k-1)/1000
        t=lo*h/2
        c=1-sin(t)/t
        for j,b in enumerate(freq):
            u=lo+.002*j/64
            v=u*h/2
            amp=b*c*w/(100*(1-sin(v)/v))
            # Integrate the rectangular cell. Its sine component vanishes by symmetry.
            avg=fsum(d*cos(u*h*(i/64-.5)) for i,d in enumerate(cell))
            sources.append((u,p*pi/1800,amp,avg))
    def sample(m):
        terms=[amp*cos(u*2*pi*m/3+p) for u,p,amp,_ in sources]
        raw=fsum(terms)
        return raw,raw-fsum(v*s[3] for v,s in zip(terms,sources))
    raw,y=zip(*(sample(m) for m in range(-30,31)))
    n=2**int(x["case"][1:])
    rails=[60000,30000,15000,7500,3750,1875,1200,960,840,720,600,480]
    splits=[]
    for r in rails:
        step=2*r/1e6/n
        if any(abs(v)>=r/1e6 or abs(v-round(v/step)*step)<=1e-10 for v in y):
            if not splits:
                raise ValueError("Nominal quantization is not reliable")
            splits.append(-1)
            continue
        codes=[floor(v/step)+n//2 for v in y]
        if not splits:
            nominal=codes
        splits.append(sum(u!=v for u,v in zip(codes,codes[::-1])))
    if splits[0]:
        raise ValueError("The numerical replay distinguishes this pair")
    rms=sqrt(fsum(((v-z)/2)**2 for v,z in zip(raw,raw[::-1]))/61)
    lo=(a[0]-1)*h/2000
    rhs=h*(a[-3]+1)/1000/(2*n*sqrt(1-(sin(lo)/lo)**2))
    return dict(codes=nominal,splits=splits,half_rms=rms,rhs=rhs)


if __name__=="__main__":
    root=Path(__file__).parent/"_site"/"signal"
    board=json.loads((root/"sp-001.json").read_bytes())
    replayed={}
    for r in [board["demo"],*board["records"]]:
        x=r["candidate"]
        if x["role"]=="challenger":
            proof=replay(x)
            if not (proof["codes"]==r["codes"] and proof["half_rms"]>=r["lower"]/1e6
                    and proof["rhs"]<=r["upper"]/1e6):
                raise SystemExit("Independent SP-001 replay failed")
            replayed[r.get("issue",0)]=proof
        else:
            p=replayed[x["issue"]]
            if x["codes"]!=p["codes"] or x["splits"]!=p["splits"]:
                raise SystemExit("Independent defense replay failed")
    print("SP-001 double quadrature verified",len(replayed),"signal pairs including the control")
