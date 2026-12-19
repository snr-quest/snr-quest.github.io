"""Fixed, hash-checked subset of ETH IIP SENF. Never accept paths or URLs from Issues."""
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from hashlib import sha256
import json
from math import hypot, pi, sqrt
from cmath import exp
from pathlib import Path
from tempfile import NamedTemporaryFile
import time
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
CACHE = ROOT / ".senf-cache"
SOURCE = "https://iis-people.ee.ethz.ch/~datasets/senf/array128/f10.0/"
HASHES = json.loads((ROOT/"senf-sha256.json").read_bytes())
FILES = tuple(f"near_field_circle{i}.nfd" for i in range(32))
LIMIT = 750000
ROWS = range(521, 2622, 5)  # zero-based indices in the original 3143-point sweep
Z = sqrt(1.256637061e-6/8.854187817e-12)
WAVELENGTH = 299792458/1e10


def checked(name, data):
    if sha256(data).hexdigest()!=HASHES[name]:
        raise ValueError(f"SENF checksum mismatch for {name}. Check the source before refreshing.")
    return data


def read(name):
    with (CACHE/name).open("rb") as f:
        return checked(name,f.read(LIMIT+1))


def fetch(name):
    path = CACHE/name
    if path.exists():
        read(name)
        return
    for attempt in range(3):
        try:
            with urlopen(SOURCE+name, timeout=35) as stream:
                data = checked(name,stream.read(LIMIT+1))
            break
        except OSError as exc:
            if attempt==2:
                raise OSError(f"Could not fetch {SOURCE+name}. Retry python -I senf.py --fetch") from exc
            time.sleep(2**attempt)
    with NamedTemporaryFile(dir=CACHE,delete=False) as tmp:
        tmp.write(data)
    Path(tmp.name).replace(path)


def prepare():
    CACHE.mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(fetch,FILES))


@lru_cache(maxsize=1)
def fields():
    """For each port, form scalar and six vector components in the same scan order."""
    ports = []
    for p,name in enumerate(FILES):
        lines = read(name).splitlines()
        if len(lines)!=3146 or lines[2].strip()!=b"Frequency 1.000000e+10":
            raise ValueError("Unexpected NFD grid")
        samples = []
        coordinates = []
        for i in ROWS:
            index,x,y,z,*f = map(float,lines[i+3].split(b","))
            if index!=i+1 or y!=0 or len(f)!=12:
                raise ValueError("Unexpected NFD sample")
            coordinates.append((x,z))
            d = hypot(x-(63.5-p)*WAVELENGTH/2,z-0.001524)
            a = exp(-2j*pi*d/WAVELENGTH)/d
            # Common constants disappear after separate peak normalization.
            samples.append((a,*(complex(f[j],f[j+1])*(Z if j>=6 else 1) for j in range(0,12,2))))
        if p==0:
            grid = coordinates
        elif coordinates!=grid:
            raise ValueError("Inconsistent SENF positions")
        ports.append(tuple(zip(*samples)))
    return ports
