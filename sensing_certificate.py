"""Exact rational inequalities for the C-SP-001-Error-Sensing-Collision reference pair. See SENSING.md."""
from fractions import Fraction as F


def reference():
    # 3.14 < pi < 22/7. All calculations below are rational.
    n,K,M,B=31,30,61,9
    u=F(3,4*n)
    d=u/1000
    lo,hi=u-d,(2*n-1)*u+d
    assert hi<F(3,2) and lo>0 and M==2*K+1 and K<n
    # Product to sum. Each cosine moment has index strictly in (0,2n).
    assert all(0<n-m<=n+m<2*n for m in range(K+1))
    # For 0<x<1/10, (1-x²/20)x²/6 <= 1-sin(x)/x <= x²/6.
    assert hi*F(22,7)/48<F(1,10)
    a=F(999,1000)
    assert 1-F(1,100)/20>a
    lead=a*(lo/(u+d))**2
    tail=sum((lo/((2*j+1)*u-d))**2/a for j in range(1,n))
    assert lead>F(995,1000) and tail<F(235,1000)
    cap=F(137,100)
    assert 1+F(1,8)+tail<cap
    # Across m=-30..30 the first sine has squared mean 30/61.
    assert F(7,10)**2<F(30,61)
    err=(1-lead)+d*K*2*F(22,7)/3
    assert err<F(7,1000)
    assert (F(7,10)-err-tail)/cap>F(33,100)
    # Plancherel for the odd component, using only the first positive band and its mirror.
    assert F(314,100)*lead**2/(2*d*M*cap**2)>23**2
    # sqrt(q(2-q)) >= 0.57 x for x = lo*h/2.
    assert a*(2-F(1,600))/6>F(57,100)**2
    assert hi/(lo*2**B*F(57,100))<F(21,100)
    return {"case":"B09","shape":[n,1,125,1],"samples":M,"sample_lower": "0.33",
            "L2_over_sqrt_M_lower":"23","rhs_upper":"0.21"}


if __name__=="__main__":
    print("C-SP-001-Error-Sensing-Collision reference inequalities",reference())
