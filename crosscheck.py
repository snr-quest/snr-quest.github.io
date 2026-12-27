"""Independent local Simpson integration for an C-MA-002-Cell-Area-Approximation witness. No posting."""
import argparse
import cmath
import json
import math
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import diffraction as rs
from score import load_submission


def cell(field_x,field_y,z,n):
    # Use wavelengths, directly integrate the complex derivative of exp(i*k*d)/d.
    # The source square is [-.25,.25]^2. n is even for composite Simpson.
    h=.5/n
    samples=[(-.25+j*h,1 if j in (0,n) else 2 if j%2==0 else 4) for j in range(n+1)]
    total=0j
    for x,cx in samples:
        for y,cy in samples:
            d=math.hypot(field_x-x,field_y-y,z)
            phase=2*math.pi*d
            total+=cx*cy*complex(math.cos(phase),math.sin(phase))*(1-1j*phase)/d**3
    return total*(h/3)**2*z/(2*math.pi)


def compare(cert,n=128):
    # Recompute from the supplied phase digits, without any published quantized taps.
    if type(n) is not int or n%2 or not 2<=n<=512:
        raise ValueError("Use an even subdivision count from 2 to 512")
    z=5/cert["layer"]
    coef={(x,y):cell(.5*x,.5*y,z,n) for x in range(7) for y in range(x+1)}
    positions=[(x,y) for x in range(7) for y in range(7)]
    incident=[cmath.exp(.5j*math.pi*int(c)) for c in cert["mask"]]
    received=[]
    for x,y in positions:
        h=0j
        for (u,v),amplitude in zip(positions,incident):
            dx,dy=abs(x-u),abs(y-v)
            h+=coef[max(dx,dy),min(dx,dy)]*amplitude
        received.append(h)
    a,b=[abs(sum(h*cmath.exp(.5j*math.pi*int(c)) for h,c in zip(received,cert[key]))/49)**2
         for key in ("a","b")]
    return dict(subdivisions=n,A=a,B=b,gap=b-a,agrees=b>a,
                max_deviation_from_G12=max(abs(p-q) for p,q in zip([a,b],cert["powers"][-1])))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--answer",type=Path,help="Default is the L7 reference")
    parser.add_argument("--grid",type=int,default=128)
    args=parser.parse_args()
    try:
        cert=rs.verify(load_submission(args.answer)) if args.answer else rs.baseline(7)
        result=compare(cert,args.grid)
        print(json.dumps(result))
        raise SystemExit(0 if result["agrees"] else 1)
    except (ValueError,RecursionError,OSError) as error:
        parser.error(str(error))
