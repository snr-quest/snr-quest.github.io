"""Independent high-precision numerical control for B09. No search-module imports."""
from decimal import Decimal as D, localcontext
import json
from math import cos,pi
from pathlib import Path

PI=D("3.141592653589793238462643383279502884197169399375105820974944592307816406286")


def sine(x):
    term=total=x
    for i in range(2,120,2):
        term*=-x*x/(i*(i+1))
        total+=term
        if abs(term)<D("1e-68"):
            break
    return total


def nodes(n):
    # Gauss-Legendre weights normalized to average over [-1,1].
    for j in range(n):
        z=D(str(cos(pi*(j+.75)/(n+.5))))
        for _ in range(10):
            a,b=D(1),z
            for k in range(2,n+1):
                a,b=b,((2*k-1)*z*b-(k-1)*a)/k
            slope=n*(a-z*b)/(1-z*z)
            if abs(b)<D("1e-58"):
                break
            z-=b/slope
        yield z,1/((1-z*z)*slope*slope)


def integrate(order):
    u=D(3)/124
    delta=u/1000
    h=PI/24
    T=16*h
    alpha=D(1)/8
    def box(v):
        t=v*h/2
        return sine(t)/t
    c=1-box(u-delta)
    cap=alpha+sum(c/(1-box((2*j+1)*u-delta)) for j in range(31))
    # Only the odd part contributes to the difference. Integrate its raw
    # samples and the projected samples separately, using the exact cell mean.
    raw,mean=[D(0)]*32,[D(0)]*32
    energy=D(0)
    for node,weight in nodes(order):
        for j in range(31):
            v=(2*j+1)*u+delta*node
            average=box(v)
            coeff=(-1)**j*c/(1-average)/cap
            energy+=weight*coeff**2
            a,b=D(0),sine(v*T)
            factor=2*sine(PI/2-v*T)
            for m in range(1,32):
                part=weight*b*coeff
                raw[m]+=part
                mean[m]+=part*average
                a,b=b,factor*b-a
    rms=(2*sum(y*y for y in raw[:31])/61).sqrt()
    continuous=(PI*energy/(2*delta*61)).sqrt()
    rhs=h*(61*u+delta)/(1024*(1-box(u-delta)**2).sqrt())
    discrepancy=max(abs(2*(a-b)) for a,b in zip(raw[:31],mean))
    extra=2*(raw[31]-mean[31])
    assert discrepancy<D("1e-50") and extra>D("1e-5")
    return rms,continuous,rhs,extra


if __name__=="__main__":
    with localcontext() as ctx:
        ctx.prec=64
        first,second=integrate(10),integrate(16)
        assert all(abs(a-b)<D("1e-45") for a,b in zip(first,second))
        demo=json.loads((Path(__file__).parent/"_site"/"signal"/"sp-001.json").read_bytes())["demo"]
        assert demo["candidate"]["shape"]==[31,1,125,1] and demo["candidate"]["case"]=="B09"
        assert second[0]*10**6>=demo["lower"] and second[1]*10**6>=demo["continuous"]
        assert second[2]*10**6<=demo["upper"]
        assert [61]+[int(v*10**5+D(".5")) for v in second[:3]]==demo["stress"]["checks"]
        print("B09 sample half-distance, continuous half-distance, RHS cap and extra difference")
        for v in second:
            print(v)
