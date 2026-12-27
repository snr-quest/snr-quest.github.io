"""Rebuild C-MA-007-RIS-Mirror-Beam's compact, integer, 3-bit slice from Zenodo 19847860 v1.
Original measurements and simulation by Luis Pessoa, Sergio Matos and Tung Phan.
See RIS.md for attribution and transformations. Requires NumPy and SciPy.
"""
import argparse
from hashlib import sha256
from io import BytesIO, StringIO
import json
from pathlib import Path
import re
from urllib.request import urlopen
from zipfile import ZipFile

import numpy as np
from scipy.io import loadmat

ARCHIVE = "Dataset_300GHzRIS_123bit.zip"
URL = "https://zenodo.org/records/19847860/files/"+ARCHIVE+"?download=1"
SHA = "3603ee073fc7c57a003bfc746bbf60b6d2dcf09f271f3e4518fd14d7cc97087f"
OUT = Path(__file__).with_name("ris-slice.json")


def extract(raw):
    if sha256(raw).hexdigest()!=SHA:
        raise ValueError("Unexpected Zenodo archive. Do not silently switch versions.")
    z = ZipFile(BytesIO(raw))
    def plot(bit):
        name, = [n for n in z.namelist() if f"/{bit}bit_simulation" in n and n.endswith(".txt")]
        return z.read(name)
    if plot(1)!=plot(2):
        raise ValueError("Recheck excluded 1-bit and 2-bit simulations")
    sims = {int(f):np.loadtxt(StringIO(rows)) for f,rows in re.findall(
        r'FF_(\d+) GHz[^\n]+\n(.*?)(?=#"Theta|\Z)',plot(3).decode(),re.S)}
    freq = list(range(280,329,2))
    if sorted(sims)!=freq or not all(np.array_equal(v[:,0],sims[280][:,0]) for v in sims.values()):
        raise ValueError("Inconsistent simulation grids")
    angles,traces = [],[]
    for name in sorted(z.namelist()):
        if '/3bit_' not in name or '/TERRA_' not in name or not name.endswith('.mat'):
            continue
        r=loadmat(BytesIO(z.read(name)),simplify_cells=True,
                  variable_names=['freqPoints','AntennaPosition','S21data'])
        if not np.allclose(r["freqPoints"]/1e9,np.linspace(220,330,1101),rtol=0,atol=1e-6):
            raise ValueError("Unexpected measurement grid")
        angles.append(r['AntennaPosition']['Rotation'][0]*(-1 if '_up_' in name else 1))
        traces.append(20*np.log10(abs(r['S21data'][(np.array(freq)-220)*10])))
    if len(angles)!=791:
        raise ValueError("Unexpected number of 3-bit scans")

    def trim(x,values):
        # Preserve the native angle grids, including the full uncertainty envelope.
        a=np.rint(np.asarray(x)*1e6).astype(int)
        ids=np.flatnonzero((abs(a)>=23000000)&(abs(a)<=37000000))
        ids=ids[np.argsort(a[ids])]
        vals=values[ids,:].T
        if not np.isfinite(vals).all() or not np.all(np.diff(a[ids])>0):
            raise ValueError("Invalid angle or magnitude")
        return dict(angle_udeg=a[ids].tolist(),mdB=np.rint(vals*1000).astype(int).tolist())

    return dict(source="https://doi.org/10.5281/zenodo.19847860",archive_sha256=SHA,
                credit="Luis Pessoa, Sergio Matos, Tung Phan · CC BY 4.0 · 3-bit angular subset, S21 converted to dB and rounded",
                license="https://creativecommons.org/licenses/by/4.0/",GHz=freq,
                sim=trim(sims[280][:,0],np.array([sims[f][:,1] for f in freq]).T),
                meas=trim(angles,np.asarray(traces)))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--archive",type=Path)
    cli.add_argument("--write",action="store_true")
    args=cli.parse_args()
    if args.archive:
        raw=args.archive.read_bytes()
    else:
        with urlopen(URL,timeout=120) as f:
            raw=f.read(42928603)
    encoded=(json.dumps(extract(raw),separators=(",",":"),sort_keys=True)+"\n").encode("ascii")
    if args.write:
        OUT.write_bytes(encoded)
    if OUT.read_bytes()!=encoded:
        raise SystemExit("Derived data does not match the checked-in slice")
    print("Zenodo source and 3-bit slice verified",sha256(encoded).hexdigest())
