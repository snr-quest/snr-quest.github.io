"""Independent numerical comparison, no symbolic coefficients. Requires NumPy."""
import numpy as np

def check(n,w):
    grid=(np.arange(n)-(n-1)/2)*2*np.pi/n
    a=lambda t:np.exp(1j*np.outer(grid,np.atleast_1d(t)))/np.sqrt(n)
    V=a([-w,0,w])
    U=np.linalg.qr(V[:,:2]+V[:,1:])[0]
    k=lambda t:np.sinc(t)/np.sinc(t/n)
    q,d=k(w),k(2*w)
    Z=3+4*q+d
    bound=2*(1+q)**2/Z
    weights=np.array([1+q,1+d+2*q,1+q])/Z
    spectrum=np.linalg.eigvalsh(np.sqrt(np.outer(weights,weights))*(V.conj().T@V))
    np.testing.assert_allclose(spectrum[1:].sum(),bound,rtol=0,atol=1e-12)
    np.testing.assert_allclose((abs(U.conj().T@V)**2).sum(0),bound,rtol=0,atol=1e-12)
    low=(abs(U.conj().T@a(np.linspace(-w,w,2001)))**2).sum(0).min()
    assert low>=bound-1e-12
    # Independently test the single crossing factorization at every discrete lag.
    theta=np.pi*w/n
    E=1+np.cos(grid*w)
    O=np.sin(grid*w)
    A=E@E
    B=O@O
    beta=(A-B)/(A+B)
    assert 0<beta<1+1e-12
    x=theta*np.arange(1,n)
    C=np.cos(x)
    y=np.pi*w-x
    p=theta/np.sin(theta)*np.sinc(y/np.pi)
    H=C*C-beta/2+p*((1-beta)*C-beta*np.cos(y)/(2*np.cos(theta)))
    direct=np.array([(B*(E[:-j]@E[j:])+A*(O[:-j]@O[j:]))/((n-j)*(A+B))
                     for j in range(1,n)])
    np.testing.assert_allclose(H,direct,rtol=0,atol=2e-14)
    nz=direct[np.abs(direct)>1e-13]
    assert (np.diff(np.sign(nz))<=0).all()
    return bound

def compare():
    n,w=32,.75
    j=np.arange(n)
    R=np.sinc(2*w*(j[:,None]-j)/n)/n
    Q=np.linalg.eigh(R)[1][:,-2:]
    a=np.exp(2j*np.pi*w*(j-(n-1)/2)/n)/np.sqrt(n)
    assert abs(sum(abs(Q.T@a)**2)-.7617143470615371)<1e-11
    print('N=32, w=0.75, three-point and mean-optimal edge energies',check(n,w),sum(abs(Q.T@a)**2))
    x=(np.arange(4)-1.5)*np.pi/2
    U=np.column_stack([1+np.cos(1.5*x),np.sin(1.5*x)])
    U/=np.linalg.norm(U,axis=0)
    assert sum(abs(U.T@(np.exp(1j*x)/2))**2)<.30
    print('Outside domain N=4, w=1.5, t=1',sum(abs(U.T@(np.exp(1j*x)/2))**2))

if __name__=='__main__':
    compare()
    rng=np.random.default_rng(20261226)
    for n in [3,4,5,8,16,32,48,64,128,256]:
        for w in np.r_[.01,.1,.5,.75,1.,rng.uniform(.01,1.,size=15)]:check(n,w)
    print('200 numerical comparisons passed.')
