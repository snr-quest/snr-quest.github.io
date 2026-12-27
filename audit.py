"""C-MA-001-Multi-Layer-Reflections practice only, entirely offline. For open research use hunt.py."""
import argparse
import json
import math
from pathlib import Path
import secrets
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import sim
from score import load_submission


def propagate(p, k, phase):
    """Independent signal-flow implementation. Each extra trip contracts by <= 15/32."""
    angle = phase*math.pi/180
    w = complex(math.cos(angle), math.sin(angle))
    out = []
    for state in range(4):
        x = w*1j if state & 2 else w
        y = w*1j if state & 1 else w
        a, b = x/4, y*(3+4j)/20
        h = 0j
        for _ in range(60):
            h += (a+b)/4
            a, b = p*x*x*(a/8 + k*b), p*y*y*(k*a + b/8)
        out.extend([round(h.real*10**9), round(h.imag*10**9)])
    return out


def compare(iq):
    power = [iq[j]**2+iq[j+1]**2 for j in range(0,8,2)]
    peak = max(power)
    mask = sum(2**j for j in range(4) if power[j]==peak)
    return mask, 1_000_000 - (power[2]*1_000_000 + peak-1)//peak


def solve(spec, progress=None):
    key = spec["id"]
    kind = key[0]
    if kind == "E":
        sweep = []
        for phase in range(180):
            iq = propagate(spec["p"], spec["k"], phase)
            sweep.append(compare(iq)[1])
            if progress:
                progress(phase+1)
        peak = max(sweep)
        data = [len(sweep)-sweep.count(0), peak, sweep.index(peak)]
    elif kind == "C":
        data = propagate(spec["p"], spec["k"], spec["phase_deg"])
    elif kind == "D":
        data = list(compare(spec["iq"]))
    else:
        a,b,c,d,e,f,g,h = spec["iq"]
        data = [g-e-c+a, h-f-d+b]
        if kind=="B":
            magnitude = math.isqrt(sum(x*x for x in data))
            data = [max(0,(magnitude-4*spec["epsilon"])//4)]
    if progress and kind!="E":
        progress(1)
    return dict(task=sim.TASK, id=key, data=data)


def run(args):
    key=args.id.upper()
    if args.answer:
        obj=load_submission(args.answer)
        actual=sim.verify(obj)
        if key not in ("AUTO",actual):
            raise ValueError("Wrong exercise ID")
        key=actual
    else:
        if key=="AUTO":
            key=secrets.choice(sim.IDS)
        spec=sim.spec(key)
        obj=solve(spec)
        sim.verify(obj)
        runs=ROOT/"agent-runs"
        runs.mkdir(exist_ok=True)
        folder=Path(tempfile.mkdtemp(prefix="SIM-"+key+"-",dir=runs))
        (folder/"input.json").write_text(json.dumps(spec)+"\n",encoding="ascii")
        args.answer=folder/"certificate.json"
        args.answer.write_text(json.dumps(obj)+"\n",encoding="ascii")
    return dict(status="practice",posted=False,task=sim.TASK,id=key,data=obj["data"],certificate=str(args.answer))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--id",default="auto")
    parser.add_argument("--answer",type=Path)
    parser.add_argument("--offline",action="store_true",help="Kept for compatibility. Always local.")
    try:
        print(json.dumps(run(parser.parse_args())))
    except (ValueError,OSError,RecursionError) as error:
        parser.error(str(error))
