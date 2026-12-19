"""SNR Quest exploratory calculation, independent of the authors' code.
Scenario: https://github.com/ChangyuanZhao/Wireless_mathematical_reasoning/blob/main/isac_crb/scenarios/s01_nearfield_ula.py
Run with Python 3.10+ and no external dependencies. All lengths in wavelengths.

Compare the angle variance CRB with range estimated jointly. A known unit
complex coefficient and pilot, one snapshot, unit circular complex noise
variance per sensor. Both models use phase relative to sensor zero, constant
amplitude, and a line array extending from that sensor in the +x direction.
This is a comparison of two model-specific CRBs, not a measured error or a
bound for a mismatched estimator.
"""
import cmath
from math import cos, sin, pi, hypot, radians, fsum, isclose

M, D, K = 8, 0.5, 2*pi


def phase(x, th, r, spherical):
    if spherical:
        return K * (r - hypot(r - x*sin(th), x*cos(th)))
    return K * (x*sin(th) - x*x*cos(th)**2/(2*r))


def analytic(x, th, r, spherical):
    if spherical:
        dist = hypot(r - x*sin(th), x*cos(th))
        dt = r*x*cos(th)/dist
        dr = (x*cos(th))**2/(dist*(dist+r-x*sin(th)))
    else:
        dt = x*cos(th) + x*x*sin(th)*cos(th)/r
        dr = x*x*cos(th)**2/(2*r*r)
    return K*dt, K*dr


def numerical(x, th, r, spherical):
    def steering(t, z):
        return cmath.exp(1j*phase(x, t, z, spherical))
    h, g = 1e-6, 1e-5*r
    return ((steering(th+h,r)-steering(th-h,r))/(2*h),
            (steering(th,r+g)-steering(th,r-g))/(2*g))


def crb(angle, r, spherical, gradient=analytic):
    cols = [gradient(i*D, radians(angle), r, spherical) for i in range(M)]
    a = 2*fsum(abs(x)**2 for x,y in cols)
    b = 2*fsum(abs(y)**2 for x,y in cols)
    c = 2*fsum((x.conjugate()*y).real for x,y in cols)
    det = a*b-c*c
    if det <= 0:
        raise ValueError("Fisher matrix is not positive definite")
    return b/det


def second_order_check(angle):
    # Project the linear array-coordinate vector off its quadratic nuisance mode.
    xs = [i*D for i in range(M)]
    ratio = fsum(x**3 for x in xs)/fsum(x**4 for x in xs)
    projected = fsum((x-ratio*x*x)**2 for x in xs)
    return 1/(2*(K*cos(radians(angle)))**2*projected)


if __name__ == "__main__":
    print("Angle variance CRB (rad^2), joint angle/range fit, sensor 0 as origin")
    print("R/lambda  theta(deg)    order-2      spherical     change vs. order-2")
    for r in [5, 10, 20]:
        for angle in [0, 30]:
            a, b = [crb(angle,r,s) for s in [False,True]]
            assert isclose(a,second_order_check(angle),rel_tol=1e-11)
            for s,value in [(False,a),(True,b)]:
                assert isclose(value,crb(angle,r,s,numerical),rel_tol=1e-6)
            print(f"{r:8}  {angle:10}    {a:.9f}  {b:.9f}   {100*(b/a-1):+.3f}%")
    assert crb(0,10,False) < crb(30,10,False)
    assert crb(0,10,True) > crb(30,10,True)
    assert crb(0,20,True) < crb(30,20,True)
    print("Analytic derivatives, numerical steering derivatives and ranking checks passed.")
