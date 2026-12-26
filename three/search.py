"""Search for 4-point witnesses, then call verify.py. NumPy + SciPy."""
from pathlib import Path
from fractions import Fraction as F
import json
from verify import verify
import numpy as np
from scipy.optimize import minimize, root
def gram(n,w,b):
    K=lambda t:np.sinc(t)/np.sinc(t/n)
    t=np.array([-w,-b,b,w])
    return K(t[:,None]-t)
def A(n,w,b,par):
    G=gram(n,w,b)
    return G[:2,:2]+par*G[:2,::-1][:,:2]
def modes(n,w,b,p):
    W=np.sqrt([p/2,(1-p)/2])
    vals=[]
    for par in [1,-1]:
        D=A(n,w,b,par)
        u,v=np.linalg.eigh(D*np.outer(W,W))
        c=W*v[:,0]/np.sqrt(2*u[0])
        vals.append((u[0],np.r_[c,par*c[::-1]]))
    return vals
def cand(n,w):
    def f(z):
        b,p,d=z
        return [r[0]-d for r in modes(n,w,b,p)]
    z=[w*.4,.5,.02]
    r=minimize(lambda z:-z[2],z,method='SLSQP',constraints=dict(type='ineq',fun=f),bounds=[(.05*w,.95*w),(.05,.95),(0,.26)],options=dict(ftol=1e-13,maxiter=200))
    return r.x,r.success

def fit(n,w):
    (b,p,d),_=cand(n,w)
    def system(u,twice):
        b,p=u[:2]
        m=u[2] if twice else 0.
        (e,ce),(o,co)=modes(n,w,b,p)
        t=np.array([-w,-b,b,w])
        g=gram(n,w,b)
        z=b-t
        der=np.zeros(4)
        k=z!=0
        x=np.pi*z[k]/n
        der[k]=(np.pi/n)*(np.cos(n*x)/np.sin(x)-np.sinc(z[k])/np.sinc(z[k]/n)/np.tan(x))
        rho=m*np.outer(ce,ce)+(1-m)*np.outer(co,co)
        a=g@rho@g
        return [a[0,0]-a[1,1],der@rho@g[:,2]]+([e-o] if twice else [])
    z=root(lambda u:system(u,False),[b,p],tol=1e-11)
    b0,p0=z.x
    (e,_),(o,_)=modes(n,w,b0,p0)
    if e-o>=0:
        b,p,m=b0,p0,0.
    else:
        b,p,m=root(lambda u:system(u,True),[b,p,.04],tol=1e-11).x
    (e,ce),(o,co)=modes(n,w,b,p)
    if not (0<=m<=1 and 0<b<w and 0<p<1 and min(e,o)>0):
        raise ValueError('unresolved branch')
    t=np.array([-w,-b,b,w])
    grid=2*np.pi*(np.arange(n)-(n-1)/2)/n
    V=np.exp(1j*np.outer(grid,t))/np.sqrt(n)
    residual=np.real(V@(np.sqrt(m)*ce+1j*np.sqrt(1-m)*co))
    # Four real directions span V. Remove the unit residual.
    Q=np.linalg.qr(np.column_stack([V[:,:2].real,V[:,:2].imag]))[0]
    # The first three columns of Q could be dependent after removing the residual.
    # Work entirely in dimension four.
    R=np.linalg.svd((residual@Q)[None,:],full_matrices=True)[2]
    U=Q@R[1:].T
    proj=lambda xx:np.sum(abs(U.T@np.exp(1j*np.outer(grid,xx)))**2,axis=0)/n
    xs=np.linspace(0,w,2001)
    target=1-min(e,o)
    return b,p,m,target,U,float(min(proj(xs).min(),proj(t).min())-target)

def certify(n,nominal):
    # Encode angles as exact rational tangents. The nominal width is only a label.
    outer=F(round(10**15*np.tan(np.pi*nominal/n)),10**15)
    w=n/np.pi*np.arctan(float(outer))
    b,p,m,goal,U,err=fit(n,w)
    inner=F(float(np.tan(np.pi*b/n))).limit_denominator(10**8)
    r=dict(N=n,nominal=str(nominal),outer=str(outer),inner=str(inner),weight=str(F(float(p)).limit_denominator(10**8)),
           loss=str(F(int((1-goal)*1e10)-10,10**10)),
           floor=str(F(int(goal*1e10)-10,10**10)),
           basis=np.rint(U.T*1e13).astype(np.int64).tolist())
    l,h,d=verify(r)
    print(n,round(w,8),round(b,8),round(m,7),round(goal,9),float(h-l),d,flush=True)
    return r

def crossing(n):
    # Diagnostic where the odd alternating solution loses its spectral certificate.
    def eq(z):
        w,b=z
        G=gram(n,w,b)
        s=np.array([1.,-1.,1.,-1.])
        c=np.linalg.solve(G,s)
        p=2*c[0]/(s@c)
        even,odd=modes(n,w,b,p)
        z=np.array([b+w,2*b,b-w])
        x=np.pi*z/n
        g=np.pi/n*(np.cos(n*x)/np.sin(x)-np.sinc(z)/np.sinc(z/n)/np.tan(x))
        return [even[0]-odd[0],g@c[[0,1,3]]]
    sol=root(eq,[1.39,.55],tol=1e-11)
    assert max(abs(np.array(eq(sol.x))))<1e-9
    return sol.x

if __name__=="__main__":
    cases=[]
    for n in [4,5,8,16,32,64,128]:
        print("numeric crossing",n,crossing(n),flush=True)
        for w in [.5,1.,1.25,1.38,1.40,1.45,1.49,1.499]:
            cases.append(certify(n,w))
    Path(__file__).with_name('regenerated.json').write_text(json.dumps(cases,indent=1)+"\n",encoding="utf8")
