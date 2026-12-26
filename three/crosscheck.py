"""Independent complex steering calculation and regression tests. Needs NumPy."""
from pathlib import Path
from fractions import Fraction
import json
import numpy as np
from verify import verify


def steering(n,x):
    return np.exp(2j*np.pi*np.outer(np.arange(n)-(n-1)/2,x)/n)/np.sqrt(n)


def test_critical(n):
    d=np.pi/n
    alpha=1.5*d
    g=np.sin(d)/np.sin(2*d)
    p=(1-g+np.sqrt((1-g)**2+8))/4
    z=np.array([1,p+1j*np.sqrt(1-p*p),p-1j*np.sqrt(1-p*p),1])*.5
    z[1::2]*=-1
    V=steering(n,np.arange(4)-1.5)
    def power(x):
        v=V.conj().T@steering(n,x)
        return (abs(v)**2).sum(axis=0)-abs(z.conj()@v)**2
    grid=np.linspace(-1.5,1.5,3001)
    f=power(grid)
    if n==32:
        Q=np.linalg.qr(V[:,:3]+V[:,1:])[0]
        simple=(abs(Q.conj().T@steering(n,grid))**2).sum(axis=0)
        assert abs(min(simple)-.733534)<1e-5
    assert min(f)>.75-1e-12
    np.testing.assert_allclose(f[::1000],.75,atol=1e-12,rtol=0)
    x=np.linspace(-1.495,1.495,300)
    C=((1+g)*p+np.sin(d)/np.sin(3*d))/(2*np.sin(d))
    leakage=sum(1/np.sin(d*(x-j+1.5))**2 for j in range(4,n))
    val=.75+(np.cos(np.pi*x)/n)**2*(C*(1/np.tan(d*x+alpha)-1/np.tan(d*x-alpha))-.75*leakage)
    np.testing.assert_allclose(power(x),val,atol=1e-12,rtol=0)


def direct(c):
    n=c["N"]
    w,b,p=(float(Fraction(c[k])) for k in ("outer","inner","weight"))
    w,b=n*np.arctan([w,b])/np.pi
    U=np.linalg.qr(np.array(c["basis"],float).T)[0]
    t=np.r_[np.linspace(-w,w,2001),-b,b]
    f=(abs(U.T@steering(n,t))**2).sum(axis=0)
    Y=steering(n,[-w,-b,b,w])*np.sqrt(np.array([p,1-p,1-p,p])/2)
    upper=1-np.linalg.svd(Y,compute_uv=False)[-1]**2
    assert min(f)>float(Fraction(c["floor"]))-1e-12
    assert upper<1-float(Fraction(c["loss"]))+1e-12
    assert abs(upper-min(f))<1e-8


if __name__=="__main__":
    cases=json.loads(Path(__file__).with_name("certificates.json").read_bytes())
    for case in cases:
        direct(case)
    print("QR and SVD agree on all",len(cases),"instances.")
    for n in [4,5,6,7,8,9,16,32,64,128,257]:
        test_critical(n)
    print("Critical phases and cotangent identity checked for 11 sizes.")
    D=17/20
    w,b=4/np.pi*np.arcsin(np.sqrt(D)*np.array([1,.5]))
    V=steering(4,[-w,-b,b,w])
    U=np.linalg.qr(V[:,:3]+V[:,1:])[0]
    predicted=1-D**3/(2*(1+9*(1-D)**2))
    np.testing.assert_allclose((abs(U.conj().T@V)**2).sum(axis=0),predicted,rtol=0,atol=1e-13)
    assert predicted<.75
    print("Alternation counterexample at",w,"retains",predicted)
    for change in [dict(floor="1"),dict(loss="1/4"),dict(basis=[[0]*4]*3),dict(nominal="1")]:
        try:
            verify({**cases[0],**change})
        except ValueError:
            continue
        raise AssertionError("a corrupted certificate was accepted")
    print("Four negative controls rejected.")
