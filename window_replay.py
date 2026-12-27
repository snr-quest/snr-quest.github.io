"""Independent floating-point stress tests, never used to establish the rational floor."""
from functools import lru_cache
from math import sin, cos, sqrt, pi, fsum, floor, hypot
import json
from pathlib import Path


def sinc(x):
    return sin(x)/x if x else 1.


@lru_cache(maxsize=512)
def measure(shape,n):
    carrier,width,odd=shape
    w,d=carrier/1e5,width/1e4
    T,h=2*pi/3,pi/24
    # F is even, the sine quadrature odd. Their cross term integrates to zero.
    # Check both extremes, not just a sample sum or a single phase.
    step=30*T/n
    even,quad=[],[]
    for k in range(n+1):
        t=k*step
        y=sinc(d*t)**4*(1 if k in (0,n) else 4 if k%2 else 2)
        even.append(y*cos(w*t)**2)
        quad.append(y*sin(w*t)**2)
    scale=2*step*d/pi
    rhs=h*(w+2*d)/1024/sqrt(1-sinc((w-2*d)*h/2)**2)
    rhs*=1+sqrt(4*odd/3e6)
    return fsum(even)*scale,fsum(quad)*scale,rhs


def replay(x):
    shape=tuple(x["shape"])
    a=measure(shape,256)
    b=measure(shape,512)
    if max(abs(u-v) for u,v in zip(a,b))>2e-7:
        raise ValueError("Simpson convergence check failed")
    return [floor(v*1e6) for v in b]


@lru_cache(maxsize=256)
def raw_witness(shape):
    """Floating check only. Construct a null direction by Householder QR of Aᵀ."""
    wc,width,odd=shape
    w,d,a=wc/1e5,width/1e4,odd/1e6
    T,h=2*pi/3,pi/24
    delta=2*d/31
    centers=[w+(2*j-30)*delta for j in range(31)]
    def modes(t):
        b=sinc(delta*t)
        return [b*sin(v*t) for v in centers]
    def dot(u,v):
        return fsum(x*y for x,y in zip(u,v))
    def norm(u):
        return sqrt(dot(u,u))
    def reflect(row,u):
        c=2*dot(row,u)
        return [x-c*y for x,y in zip(row,u)]
    # Average q(v)sin(vt) over each rectangular band by Simpson integration.
    rows=[]
    for m in range(1,31):
        t=m*T
        def residual(v):
            return (1-sinc(v*h/2))*sin(v*t)
        rows.append([fsum((1 if k in (0,16) else 4 if k%2 else 2)*
                          residual(center+delta*(k-8)/8) for k in range(17))/48
                     for center in centers])
    reflectors=[]
    for i,row in enumerate(rows):
        for u in reflectors:
            row=reflect(row,u)
        row[:i]=[0.]*i
        row[i]+=norm(row)*(1 if row[i]>=0 else -1)
        size=norm(row)
        if size:
            reflectors.append([v/size for v in row])
    b=[0.]*30+[1.]
    for u in reversed(reflectors):
        b=reflect(b,u)
    # Each disjoint mode has energy pi/(2 delta).
    b=[v*sqrt(2*delta*a/(3*d))/norm(b) for v in b]
    def G(t):
        return dot(b,modes(t))
    def F(t):
        return sinc(d*t)**2*cos(w*t)
    worst=0.
    for m in range(-30,31):
        t=m*T
        mean=fsum((1 if k in (0,32) else 4 if k%2 else 2)*G(t+(k-16)*h/32)
                  for k in range(33))/96
        worst=max(worst,2*abs(G(t)-mean))
    n=1024
    step=60*T/n
    samples=[(F(t),G(t),1 if k in (0,n) else 4 if k%2 else 2)
             for k in range(n+1) for t in [(k-n//2)*step]]
    total=pi/(3*d)+dot(b,b)*pi/(2*delta)
    shares=[fsum(c*(f+sign*g)**2 for f,g,c in samples)*step/(3*total) for sign in (1,-1)]
    if worst>1e-10 or abs(total/(pi/(3*d))-1-a)>1e-12 or abs(shares[0]-shares[1])>1e-12:
        raise ValueError("Raw pair reconstruction failed")
    return worst,min(shares)


def audit(x,score):
    # Test the sample matrix directly. Also compute the analog residual by
    # integrating the actual waveform within each cell, without spectral q.
    wc,width,odd=x["shape"]
    w,d=wc/1e5,width/1e4
    T,h=2*pi/3,pi/24
    E=measure(tuple(x["shape"]),512)[2]
    if odd:
        gap=sqrt(pi/(3*d)*odd/1e6/61)-E
        worst,share=raw_witness(tuple(x["shape"]))
        if share<score["energy"]/1e6 or gap<score["value"]/1e6:
            raise ValueError("Unreproducible continuous gap")
        return
    xx=yy=xy=max_amp=0.
    def mode(t):
        return sinc(d*t)**2*complex(cos(w*t),sin(w*t))
    for m in range(-30,31):
        t=m*T
        z=mode(t)
        xx+=z.real**2
        yy+=z.imag**2
        xy+=z.real*z.imag
        mean=sum((1 if i in (0,32) else 4 if i%2 else 2)*mode(t+(i-16)*h/32)
                 for i in range(33))/96
        max_amp=max(max_amp,abs(z-mean))
    sigma=sqrt((xx+yy-hypot(xx-yy,2*xy))/122)
    ratio=max_amp/(1-(pi*d/(2*w))**2/3)/(h*(w+2*d)/512)
    if (ratio>=1 or sigma<score["sigma"]/1e6 or
            1-122/pi*E/sqrt(sigma*sigma-E*E)<score["value"]/1e6):
        raise ValueError("Sample matrix or quantizer failed")


if __name__=="__main__":
    board=json.loads(Path("_site/signal/sp-002.json").read_bytes())
    rows=board["cases"]+[r for r in board["records"] if r["role"]=="challenger"]
    for r in rows:
        x=r["candidate"]
        audit(x,r)
        if x["shape"][2]:
            diff,share=raw_witness(tuple(x["shape"]))
            print(x["case"],"raw difference",diff,"smaller energy fraction",share)
        checks=replay(x)
        if min(checks[:2])*1000000//(1000000+x["shape"][2])<r["energy"]:
            raise SystemExit("Energy floor failed")
    print("C-SP-002-Window-Energy-Recovery replay:",len(rows),"waveforms and dimension certificates checked")
