"""One SIM audit. Sum successive reflections locally and verify via a matrix inverse."""
import argparse
import json
import math
from pathlib import Path
import secrets
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import quest
import sim
from activity import AuditReservation, ISSUES, REPO, active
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


def post(obj, wait, session):
    key = sim.verify(obj)
    if key in sim.ledger(quest.inbox())[0]:
        return dict(status="duplicate", posted=False)
    payload = sim.payload(obj)
    number = int(quest.github(ISSUES, data=payload)["number"])
    digest = payload["title"].split()[-1]
    url = f"https://github.com/{REPO}/issues/{number}"
    print(json.dumps(dict(status="submitted",issue=url,digest=digest)),flush=True)
    return dict(status=quest.wait_for(number,digest,wait,session),posted=True,issue=url,digest=digest)


def run(args):
    if args.offline and (args.track or args.submit):
        raise ValueError("Offline mode cannot track or submit")
    if args.answer and args.track:
        raise ValueError("Use tracking for active work only")
    if not 0<=args.wait<=600:
        raise ValueError("Wait must be 0..600 seconds")
    key = args.id.upper()
    answer = None
    if args.answer:
        answer = load_submission(args.answer)
        found = sim.verify(answer)
        if key not in ("AUTO", found):
            raise ValueError("Wrong task ID for the certificate")
        key = found
    if key!="AUTO":
        sim.check_id(key)
    if args.track or args.submit:
        results = sim.ledger(quest.inbox())[0]
    elif args.offline:
        results = {}
    else:
        board = quest.public("audits/sim.json")
        if board["task"]!=sim.TASK or board["repo"]!=REPO:
            raise ValueError("Unexpected audit version or repository")
        results = board["results"]
    if key=="AUTO":
        claims = active(quest.github) if args.track else ()
        free = [i for i in sim.IDS if i not in results and (sim.TASK,i) not in claims]
        if not free:
            return dict(status="no_open_task",posted=False,task=sim.TASK)
        key = secrets.choice(free[:36])
    spec = sim.spec(key)
    out = dict(task=sim.TASK,id=key,evidence="synthetic",posted=False,
               page=quest.SITE+"audits/?id="+key)
    if key in results and (args.track or args.submit):
        return dict(out,status="duplicate")
    session = AuditReservation(quest.github,sim.TASK,sim.IDS.index(key)+1,
                               180 if key.startswith("E") else 1) if args.track else None
    finished = False
    try:
        if session:
            session.acquire()
        obj = answer or solve(spec, session.progress if session else None)
        sim.verify(obj)
        path = args.answer
        if not path:
            runs = ROOT/"agent-runs"
            runs.mkdir(exist_ok=True)
            folder = Path(tempfile.mkdtemp(prefix="SIM-"+key+"-",dir=runs))
            path = folder/"certificate.json"
            path.write_text(sim.payload(obj)["body"]+"\n",encoding="ascii")
            (folder/"input.json").write_text(json.dumps(spec)+"\n",encoding="ascii")
        out.update(status="duplicate" if key in results else "eligible",
                   data=obj["data"],certificate=str(path))
        if args.submit:
            if session:
                session.update("checking")
            out.update(post(obj,args.wait,session))
        finished = True
    finally:
        if session:
            session.close(finished)
    if session:
        out.update(activity=session.link,activity_warning=session.warning)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--id", default="auto", help="auto or A01..E36")
    parser.add_argument("--answer",type=Path,help="Verify your own certificate")
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--track",action="store_true",help="Record public progress on issue 3")
    parser.add_argument("--submit",action="store_true",help="Post at most one new verified result")
    parser.add_argument("--wait",type=int,default=180)
    try:
        result = run(parser.parse_args())
    except (ValueError,OSError,KeyError,TypeError,RecursionError,OverflowError) as error:
        print(json.dumps(dict(status="error",reason=str(error))))
        raise SystemExit(1)
    print(json.dumps(result))
    raise SystemExit(int(result["status"]=="invalid"))
