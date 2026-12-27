"""C-CD-003-Three-Output-Sector. Exact rational bounds on a continuous sector. Python 3.10+."""
from math import comb, factorial
from fractions import Fraction as F
import csv, json, sys
from pathlib import Path


def check(test, message):
    if not test:
        raise ValueError(message)


def atan_small(x):
    # Rational enclosure on [0,1/2], alternating series through degree 65.
    check(0<=x<=F(1,2),'range reduction')
    a=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(33))
    return a-x**67/67,a


def angle_check(n,outer,nominal):
    a,b=atan_small(F(1,5))
    c,d=atan_small(F(1,239))
    lo,hi=16*a-4*d,16*b-4*c  # Machin
    if outer>F(1,2):
        x=(outer-1)/(outer+1)
        u,v=atan_small(abs(x))
        if x<0:
            u,v=-v,-u
        u+=lo/4
        v+=hi/4
    else:
        u,v=atan_small(outer)
    eps=F(1,10**11)
    check(n*u/hi>=nominal-eps and n*v/lo<=nominal+eps,'angle not certified')
    return eps


def dual(n, outer, inner, p, loss):
    # Four centered steering vectors. Their unnormalised real Gram entries are integers.
    # theta = pi*t/n and tan(theta) = a/b
    def gram(x,y):
        a,b=x.numerator,x.denominator
        c,d=y.numerator,y.denominator
        z=b*d+a*c
        h=(a*a+b*b)*(c*c+d*d)
        # Re((z+i(ad-bc))**(2j-(n-1))) with a common radial factor.
        # Geometric sum of n terms satisfies g_n=2*z*g_{n-1}-h*g_{n-2}.
        u,v=0,1
        for _ in range(n-1):
            u,v=v,2*z*v-h*u
        return v
    w,b=outer,inner
    check(0<b<w and 0<p<1 and 0<loss<=F(1,4),'invalid parameters')
    # p is TOTAL probability on the two edges. Schur test in symmetric and
    # antisymmetric sectors after undoing normalizations by congruence.
    for sign in (-1,1):
        a=gram(w,w)*(1-2*loss/p)+sign*gram(w,-w)
        d=gram(b,b)*(1-2*loss/(1-p))+sign*gram(b,-b)
        c=gram(w,b)+sign*gram(w,-b)
        check(a>=0 and d>=0 and a*d>=c*c,'weighted spectral upper bound failed')


def bernstein(coef,depth=0):
    # Inputs are Bernstein coefficients with the SAME positive scaling.
    if min(coef)>=0:
        return depth
    check(min(coef[0],coef[-1])>=0 and depth<45,'floor not certified')
    left,right=[],[]
    v=coef
    while v:
        left.append(v[0]<<(len(v)-1))
        right.append(v[-1]<<(len(v)-1))
        v=[a+b for a,b in zip(v,v[1:])]
    return max(bernstein(left,depth+1),bernstein(right[::-1],depth+1))


def primal(n,w,rows,floor):
    # A real three-dimensional subspace, no floating point in the checker.
    check(len(rows)==3 and all(len(row)==n and all(type(x)==int for x in row)
                               for row in rows),'basis')
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    u,v,z=rows
    a,b,c,d,e,f=dot(u,u),dot(u,v),dot(u,z),dot(v,v),dot(v,z),dot(z,z)
    adj=[[d*f-e*e,c*e-b*f,b*e-c*d],
         [c*e-b*f,a*f-c*c,b*c-a*e],
         [b*e-c*d,b*c-a*e,a*d-b*b]]
    det=dot([a,b,c],adj[0])
    check(det>0,'rank')
    # For x = tan(pi*t/n), remove sqrt(n*(1+x*x)**D) from a(t).
    # The j-th polynomial is (1+i*x)^j (1-i*x)^(D-j).
    # Its k-th coefficient is i^k times the following real integer.
    D=n-1
    columns=[[0]*n for _ in range(3)]
    for j in range(n):
        prev,now=0,1
        for k in range(n):
            for h in range(3):
                columns[h][k]+=rows[h][j]*now
            prev,now=now,((2*j-D)*now-(D-k+1)*prev)//(k+1)
    q=[0]*n
    for r in range(3):
        for s in range(3):
            for i,x in enumerate(columns[r]):
                for j in range(i%2,n,2):
                    q[(i+j)//2]+=adj[r][s]*x*columns[s][j]*(-1 if (i-j)%4 else 1)
    # Verify f(t) >= floor over y=(x/w)**2 in [0,1], where w denotes the
    # rational tangent coordinate, NOT the physical frequency half-width.
    fac=factorial(D)
    q=[(floor.denominator*x-floor.numerator*det*n*comb(D,k))*
       w.numerator**(2*k)*w.denominator**(2*(D-k))*(fac//comb(D,k))
       for k,x in enumerate(q)]
    return bernstein([sum(comb(i,k)*q[k] for k in range(i+1)) for i in range(n)])


def verify(case):
    n=case['N']
    w,b,p,loss,floor=[F(case[key]) for key in ('outer','inner','weight','loss','floor')]
    check(type(n)==int and 4<=n<=256 and floor>0,'scope')
    dual(n,w,b,p,loss)
    depth=primal(n,w,case['basis'],floor)
    gap=1-loss-floor
    check(0<=gap<=F(1,10**8),'gap exceeds limit')
    # Rescale the entire arc and all four test points to the nominal width.
    # |d f/dt| < 2*pi < 7. Each optimized value changes by at most 7*eps.
    eps=angle_check(n,w,F(case['nominal']))
    lower,upper=floor-7*eps,1-loss+7*eps
    check(upper-lower<=F(23,10**10),'nominal gap')
    return lower,upper,depth


if __name__=='__main__':
    src=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificates.json')
    cases=json.loads(src.read_text(encoding='utf8'))
    check(cases and isinstance(cases,list),'empty list')
    if len(sys.argv)==1:
        expected={(n,F(w)) for n in [4,5,8,16,32,64,128]
                  for w in ['.5','1','1.25','1.38','1.40','1.45','1.49','1.499']}
        check(len(cases)==56 and {(c['N'],F(c['nominal'])) for c in cases}==expected,'missing case')
        with src.with_name("bounds.csv").open(encoding="utf8", newline="") as stream:
            summary=list(csv.DictReader(stream))
        check(len(summary)==len(cases),'summary size')
    for i,case in enumerate(cases):
        a,b,d=verify(case)
        if len(sys.argv)==1:
            row=summary[i]
            check((int(row["N"]),F(row["w"]),F(row["inner_tangent"]),F(row["edge_total_weight"]))==
                  (case["N"],F(case["nominal"]),F(case["inner"]),F(case["weight"])),"summary parameters")
            check((F(row["lower"]),F(row["upper"]),F(row["gap"]))==(a,b,b-a),"summary mismatch")
            check(b-a<=F(224,10**11),"reported gap exceeded")
        print('PASS',case['N'],'nominal w =',case['nominal'],str(a),str(b),'depth',d)
    print(len(cases),'continuous sectors verified with exact arithmetic.')
