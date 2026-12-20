"""Independent SP-001 replay by direct integration of the signal and cell means."""
import json
from math import cos, sin, pi, fsum, sqrt, floor
from pathlib import Path


def replay(x):
    k={"B04":1,"B06":6,"B08":30,"B09":30}[x["case"]]
    n,d,p,*w=x["shape"]
    h=pi/24
    spacing=3/(4*n)
    delta=spacing*d/1000
    lo,hi=spacing-delta,(2*n-1)*spacing+delta
    def simpson(i):
        return (1 if i in (0,32) else 4 if i%2 else 2)/96
    def q(v):
        # Integral of 1 - cos on a half cell, without cancellation near DC.
        return fsum(simpson(i)*2*sin(v*h*i/128)**2 for i in range(33))
    c=q(lo)
    centers=[(2*j+1)*spacing for j in range(n)]
    coeff=[fsum(weight*sin(i*freq*2*pi/3) for i,weight in enumerate(w,k+1))/sum(map(abs,w))
           for freq in centers]
    cap=p/1000+fsum(abs(b)*c/q(v-delta) for b,v in zip(coeff,centers))
    # Symmetric averaging eliminates the odd part around each cell center.
    sources=[]
    energy=0.
    for j,(u,b) in enumerate(zip(centers,coeff)):
        for i in range(33):
            freq=u+delta*(i/16-1)
            gain=c/q(freq)/cap
            avg=fsum(simpson(l)*cos(freq*h*(l-16)/32) for l in range(33))
            energy+=simpson(i)*(gain*b)**2
            sources.append((freq,simpson(i)*gain*b,simpson(i)*gain*p/1000 if not j else 0.,avg))
    def observe(m):
        t=m*2*pi/3
        odd=mean=even=even_mean=0.
        for freq,a,b,avg in sources:
            term=a*sin(freq*t)
            odd+=term
            mean+=term*avg
            if b:
                value=b*cos(freq*t)
                even+=value
                even_mean+=value*avg
        return odd,(odd+even)-(mean+even_mean),(even-odd)-(even_mean-mean)
    rows=[observe(m) for m in range(-k,n+1)]
    size=2*k+1
    if max(abs(a-b) for _,a,b in rows[:size])>1e-11:
        raise ValueError("Independent cell integration resolves the inputs")
    probes=[0 if abs(a-b)<1e-11 else 1 if a>b else -1 for _,a,b in rows[size:]]
    rms=sqrt(fsum(z*z for z,_,_ in rows[:size])/size)
    half_l2=sqrt(pi*energy/(2*delta*size))
    rhs=h*hi/(2**(int(x["case"][1:])+1)*sqrt(c*(2-c)))
    checks=[size]+[floor(v*1e5+.5) for v in (rms,half_l2,rhs)]
    return dict(half_rms=rms,half_l2=half_l2,rhs=rhs,checks=checks,probes=probes)


if __name__=="__main__":
    board=json.loads((Path(__file__).parent/"_site"/"signal"/"sp-001.json").read_bytes())
    paired={}
    for r in [board["demo"],*board["records"]]:
        x=r["candidate"]
        if x["role"]=="challenger":
            proof=replay(x)
            if not (proof["half_rms"]>=r["lower"]/1e6 and proof["half_l2"]>=r["continuous"]/1e6
                    and proof["rhs"]<=r["upper"]/1e6 and min(r["lower"],r["continuous"])>r["upper"]
                    and proof["checks"][0]==r["samples"]
                    and r["first"]==(r["samples"]+1)//2+next(i for i,v in enumerate(proof["probes"]) if v)):
                raise SystemExit("Independent replay failed")
            paired[r.get("issue",0)]=proof
        else:
            proof=paired[x["issue"]]
            if any(x[k]!=proof[k] for k in ("checks","probes")):
                raise SystemExit("Independent defense replay failed")
    print("SP-001 verified both norms and extra probes for",len(paired),"pairs including the control")
