"""Exact finite-N check for the two-beam sector conjecture. Python 3.10+, standard library."""
from math import comb,factorial
import sys
def add(a,b):
    z=[0]*max(len(a),len(b))
    for i,x in enumerate(a): z[i]+=x
    for i,x in enumerate(b): z[i]+=x
    return z
def scale(a,b):
    return [b*x for x in a]
def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): z[i+j]+=x*y
    return z
def total(seq):
    z=[0]
    for p in seq:z=add(z,p)
    return z
def verify(n):
    # variable z=1-cos(theta), theta=pi*w/n
    assert n>=3
    c,s=[[1],[1,-1]],[[0],[1]]
    for i in range(2,n):
        for x in (c,s):x.append(add(mul([2,-2],x[-1]),scale(x[-2],-1)))
    # E=1+cos(m theta); O=sin(m theta)/sin(theta)
    idx=range(1-n,n,2)
    E=[add([1],c[abs(i)]) for i in idx]
    O=[scale(s[abs(i)],-1 if i<0 else 1) for i in idx]
    def corr(v,l):
        return total(mul(a,b) for a,b in zip(v,v[l:]))
    A,B=corr(E,0),corr(O,0)
    den=mul(A,B)
    L=[add(mul(corr(E,l),B),mul(corr(O,l),A)) for l in range(n)]
    assert L[0]==scale(den,2)
    # P(t)-P(0), multiplied by N*A*B, power basis in y=sin^2(pi*t/n)/sin^2(theta).
    # cos(2*pi*l*t/n)=T_l(1-2*z*(2-z)*y).
    def coefficient(l,k):
        # 2*l/(l+k) C(l+k,2k) = C(l+k,2k)+C(l+k-1,2k).
        return comb(l+k,2*k)+comb(l+k-1,2*k)
    power=[[]]
    v=[1]
    for k in range(1,n):
        v=mul(v,[0,-8,4])
        u=total(scale(L[l],coefficient(l,k)) for l in range(k,n))
        power.append(mul(u,v))
    assert not any(total(power[1:])), 'endpoint identity failed'
    # Convert y to Bernstein, degree n-1. Positive uniform scaling (n-1)!.
    f=factorial(n-1)
    rows=[total(scale(power[k],comb(j,k)*(f//comb(n-1,k))) for k in range(1,j+1)) for j in range(1,n-1)]
    # Convert in z to Bernstein on [0,5/n^2], strictly covering theta<=pi/n.
    deg=max(map(len,rows))-1
    g=factorial(deg)
    weights=[5**k*(n*n)**(deg-k)*(g//comb(deg,k)) for k in range(deg+1)]
    pascal=[[comb(i,k) for k in range(i+1)] for i in range(deg+1)]
    for j,a in enumerate(rows,1):
        b=[x*y for x,y in zip(a,weights)]+[0]*(deg+1-len(a))
        coeffs=[sum(x*y for x,y in zip(row,b)) for row in pascal]
        if min(coeffs)<0 or coeffs[-1]<=0: return ('inconclusive',n,j,deg,coeffs.index(min(coeffs)))
    return ('pass',n,len(rows),deg)
if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable Python assertions.')
    for n in (map(int,sys.argv[1:]) if len(sys.argv)>1 else range(3,33)):
        r=verify(n)
        print(*r,flush=True)
        if r[0]!='pass': raise SystemExit(1)
