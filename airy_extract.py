"""Build C-MA-008-Occluded-Robust-Focusing's derived response matrices from ETH SENF. No NFDs are published."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
from time import sleep
from urllib.request import urlopen

import numpy as np
from scipy.special import airy

ROOT=Path(__file__).resolve().parent
SOURCE="https://iis-people.ee.ethz.ch/~datasets/senf/array128_obstacle/"
PINS=json.loads((ROOT/"airy-sha256.json").read_bytes())
OUT=ROOT/"airy-metrics.json"
INDICES=np.arange(1100,2001,10)   # zero based, 19.2 mm spacing
WAVE=299792458/1e10
K=2*np.pi/WAVE
X=(np.arange(128)-63.5)*WAVE/2
Z=0.001524
OFFSETS=[-40,-20,0,20,40]
SCALE=10000000


def read_port(p,folder):
    name=f"near_field_angle{p}.nfd"
    if folder:
        raw=(folder/name).read_bytes()
    else:
        for attempt in range(4):
            try:
                with urlopen(SOURCE+name,timeout=45) as resp:
                    raw=resp.read(550000)
                break
            except OSError:
                if attempt==3:
                    raise
                sleep(2**attempt)
    if sha256(raw).hexdigest()!=PINS[name]:
        raise ValueError("SENF source mismatch for "+name)
    lines=raw.splitlines()
    if len(lines)!=2004 or lines[2].strip()!=b"Frequency 1.000000e+10":
        raise ValueError("Unexpected SENF grid")
    return np.asarray([lines[i+3].split(b",") for i in INDICES],dtype=float)


def projection(g,upper,x,z,d,offset):
    # An error changes only the estimated visibility mask, never the simulated channel.
    cx,cz=.885+offset/1000,1.5348649646984565
    t=np.clip(((cx-X)*(x-X)+(cz-Z)*(z-Z))/d**2,0,1)
    visible=np.hypot(X+t*(x-X)-cx,Z+t*(z-Z)-cz)>.1
    w=visible*np.exp(1j*K*d)/d
    basis=w[:,None]*np.eye(8)[np.arange(128)//16]
    h=g@basis
    q=(h.conj().T@h).real/upper
    norm=np.sum(abs(basis)**2,axis=0)
    # Round the numerator down and denominator up for nonnegative tapers.
    # Off-diagonal coefficients already include both symmetric cross terms.
    q=np.triu(q)+np.triu(q,1)
    coeff=np.floor(q[np.triu_indices(8)]*SCALE).astype(int)
    diag=np.ceil(norm*SCALE).astype(int)
    for a in (np.ones(8),np.arange(1,9)):
        estimate=coeff@np.outer(a,a)[np.triu_indices(8)]/(diag@(a*a))
        u=basis@a
        exact=np.linalg.norm(g@u)**2/(upper*np.linalg.norm(u)**2)
        if not -1e-10<=exact-estimate<.0001:
            raise ValueError("Projection failed the direct field check")
    return dict(q=coeff.tolist(),d=diag.tolist(),visible=int(visible.sum()))


def extract(folder=None):
    with ThreadPoolExecutor(max_workers=5) as pool:
        m=np.stack(list(pool.map(lambda p:read_port(p,folder),range(128))),axis=1)
    if (m.shape!=(91,128,16) or not np.all(m[:,:,:4]==m[:,0:1,:4])
            or not np.all(m[:,0,0]==INDICES+1) or not np.all(m[:,0,2]==0)
            or not np.allclose(m[:,0,1],INDICES*.00096,atol=1e-6,rtol=0)
            or not np.allclose(m[:,0,3],.002+INDICES*.00096*np.sqrt(3),atol=1e-6,rtol=0)):
        raise ValueError("Unexpected position or port layout")
    rows=[]
    for i,r in zip(INDICES,m):
        x,z=r[0,[1,3]]
        d=np.hypot(x-X,z-Z)
        g=(r[:,4::2]+1j*r[:,5::2]).T
        g[3:]*=np.sqrt(1.256637061e-6/8.854187817e-12)
        upper=np.linalg.eigvalsh(g@g.conj().T)[-1]
        if not np.isclose(upper,np.linalg.svd(g,compute_uv=False)[0]**2,rtol=1e-11,atol=0):
            raise ValueError("Upper bounds disagree")
        def energy(w):
            return int(round(1e6*np.linalg.norm(g@(w/np.linalg.norm(w)))**2/upper))
        radius=np.hypot(x,z-Z)
        f=np.exp(1j*K*(-X*x/radius+X**2*((z-Z)/radius)**2/(2*radius)))
        # Independent fixed grids, following the functional forms of Eqs. 5–8.
        curved=max(energy(f*np.exp(-1j*(2*np.pi*c*X)**3/3)) for c in [-1,-.5,-.25,0,.25,.5,1])
        family=max(energy(f*airy(X/s)[0]*np.exp(a*X/s))
                   for s in [-.8,-.4,-.2,.2,.4,.8] for a in [-.8,-.4,0])
        rows.append(dict(index=int(i),um=int(i)*1920,upper_milli=round(float(upper)*1000),
                         focus=energy(f),curved=curved,airy=family,full=energy(np.exp(1j*K*d)/d),
                         masks=[projection(g,upper,x,z,d,o) for o in OFFSETS]))
    return dict(source=SOURCE,offset_mm=OFFSETS,rows=rows,scale=SCALE)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--folder",type=Path)
    cli.add_argument("--write",action="store_true")
    args=cli.parse_args()
    data=extract(args.folder)
    raw=(json.dumps(data,separators=(",",":"),sort_keys=True)+"\n").encode("ascii")
    if args.write:
        OUT.write_bytes(raw)
    if OUT.read_bytes()!=raw:
        raise SystemExit("Derived metrics differ from the committed version")
    print("128 verified SENF ports, 91 positions, 455 visibility masks",sha256(raw).hexdigest())
