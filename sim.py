"""MA-001. Trusted SIM benchmark, closed-form verifier and data-only ledger."""
import cmath
from functools import lru_cache
import hashlib
import json
import math
import re

from score import read_object

TASK = "sim-v1"
PREFIX = "SNR Audit | "
SCALE = 10**9
EPS = 2_000_000  # uncertainty radius in quantized complex-amplitude units
PHASE = 30
STATES = ("00", "01", "10", "11")
KINDS = {
    "A": ["计算复信道交互项", "Compute the interaction"],
    "B": ["给出误差下界", "Bound the model error"],
    "C": ["复算层间反射", "Solve the feedback loop"],
    "D": ["检查最优开关配置", "Compare switch settings"],
    "E": ["扫描 180 个传播相位", "Sweep 180 phases"],
}
IDS = tuple(f"{k}{n:02d}" for k in KINDS for n in range(1, 37))
LENGTHS = dict(A=2, B=1, C=8, D=2, E=3)


def indices(number):
    if type(number) is not int or not 1 <= number <= 36:
        raise ValueError("Expected case 1..36")
    return divmod(number - 1, 6)


def check_id(key):
    if type(key) is not str or key not in IDS:
        raise ValueError("Expected A01..E36")
    return key[0], int(key[1:])


@lru_cache(maxsize=36*180)
def channels(number, phase=PHASE):
    """Solve (I - p D^2 R)b = D u with the 2 x 2 inverse. Return interleaved IQ."""
    m, n = indices(number)
    p, k, r = m/8, n/8, 1/8
    w = cmath.exp(1j * math.radians(phase))
    iq = []
    for a, b in STATES:
        x, y = w * 1j**int(a), w * 1j**int(b)
        aa, ab = 1 - p*x*x*r, -p*x*x*k
        ba, bb = -p*y*y*k, 1 - p*y*y*r
        h = ((bb-ba)*x + (aa-ab)*y*(0.6+0.8j)) / (16*(aa*bb-ab*ba))
        iq.extend((round(h.real*SCALE), round(h.imag*SCALE)))
    return tuple(iq)


def interaction(iq):
    return [iq[j] - iq[2+j] - iq[4+j] + iq[6+j] for j in (0, 1)]


def decision(iq):
    powers = [i*i + q*q for i, q in zip(iq[::2], iq[1::2])]
    best = max(powers)
    mask = sum(1 << s for s, value in enumerate(powers) if value == best)
    # The unique single-pass winner is 10 at every common phase.
    return [mask, (best - powers[2])*1_000_000 // best]


@lru_cache(maxsize=len(IDS))
def expected(key):
    kind, number = check_id(key)
    iq = channels(number)
    if kind == "A":
        return tuple(interaction(iq))
    if kind == "B":
        dx, dy = interaction(iq)
        return (max(0, math.isqrt(dx*dx + dy*dy)//4 - EPS),)
    if kind == "C":
        return iq
    if kind == "D":
        return tuple(decision(iq))
    losses = [decision(channels(number, d))[1] for d in range(180)]
    return sum(x > 0 for x in losses), max(losses), losses.index(max(losses))


def spec(key):
    kind, number = check_id(key)
    m, n = indices(number)
    info = dict(task=TASK, id=key, case=number, p=m/8, k=n/8, r=1/8,
                evidence="synthetic",u_iq=[[0.25,0],[0.15,0.2]],v_iq=[[0.25,0],[0.25,0]],
                switch_deg=[0,90], protocol="../SIM.md",
                phase_deg=[0,179] if kind=="E" else PHASE,
                order=STATES, scale=SCALE, epsilon=EPS, fields=LENGTHS[kind])
    if kind in "ABD":
        info["iq"] = channels(number)
    if kind == "D":
        info["single_pass_iq"] = channels(1)
    return info


def verify(obj):
    if type(obj) is not dict or set(obj) != {"task","id","data"} or obj["task"] != TASK:
        raise ValueError("Expected task sim-v1, id and data only")
    kind, _ = check_id(obj["id"])
    data = obj["data"]
    if (type(data) is not list or len(data) != LENGTHS[kind] or
            any(type(x) is not int or abs(x)>8*SCALE for x in data)):
        raise ValueError("Invalid integer certificate")
    if tuple(data) != expected(obj["id"]):
        raise ValueError("Certificate disagrees with the independent network calculation")
    return obj["id"]


def payload(obj):
    raw = json.dumps(obj, sort_keys=True, separators=(",",":"), ensure_ascii=True)
    digest = hashlib.sha256(raw.encode("ascii")).hexdigest()[:20]
    return dict(title=f"{PREFIX}{TASK} | {obj['id']} | {digest}", body=raw)


def ledger(issues=()):
    """Rebuild in issue order. Only the first valid, still open record counts per ID."""
    results, receipts = {}, {}
    for item in sorted(issues, key=lambda i:i["number"]):
        title = item.get("title") or ""
        if "pull_request" in item or item.get("state")!="open" or not title.startswith(PREFIX):
            continue
        number = item["number"]
        if type(number) is not int or not 0<number<2**53 or str(number) in receipts:
            continue
        receipt = receipts[str(number)] = {"status":"invalid"}
        raw = item.get("body") or ""
        user = ((item.get("user") or {}).get("login") or "").lower()
        if not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,38}", user) or len(raw.encode("utf8"))>4096:
            continue
        try:
            obj = json.loads(raw, object_pairs_hook=read_object)
            key = verify(obj)
            if title != payload(obj)["title"]:
                continue
        except (ValueError, RecursionError, OverflowError):
            continue
        receipt.update(task=TASK, id=key, digest=title.split()[-1])
        if key in results:
            receipt.update(status="duplicate", first=results[key]["issue"])
            continue
        receipt.update(status="verified")
        results[key] = dict(issue=number, user=user, data=obj["data"])
    return results, receipts


def manifest(results):
    return dict(task=TASK, audit="MA-001", evidence="synthetic", kinds=KINDS,
                total=len(IDS), verified=len(results), results=results,
                scale=SCALE, epsilon=EPS, phase=PHASE, order=STATES,
                cases=[dict(case=i, p=indices(i)[0]/8, k=indices(i)[1]/8, iq=channels(i))
                       for i in range(1,37)])
