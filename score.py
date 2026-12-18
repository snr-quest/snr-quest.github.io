"""Local data-only scorer for two OFDM pilot challenges. Standard library only."""
import argparse
import cmath
import json
import math
from pathlib import Path


TASKS = {
    # FFT size, largest active frequency, pilot count, number of delay hypotheses
    "pilot32-v1": (32, 13, 6, 12),
    "pilot64-v1": (64, 26, 8, 16),
}


def read_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON field")
    return obj


def validate(obj):
    if type(obj) is not dict or set(obj) != {"task", "pilots"}:
        raise ValueError("Expected exactly two fields: task and pilots")
    task, pilots = obj["task"], obj["pilots"]
    if type(task) is not str or task not in TASKS:
        raise ValueError("Unrecognized task version")
    n, edge, k, length = TASKS[task]
    if type(pilots) is not list or len(pilots) != k:
        raise ValueError(f"Expected {k} pilots")
    if any(type(v) is not int or not (1 <= abs(v) <= edge) for v in pilots):
        raise ValueError(f"Only nonzero integers from {-edge} to {edge} are allowed")
    if len(set(pilots)) != k:
        raise ValueError("Duplicate pilot index")
    return n, length, sorted(pilots)


def mu(n, length, pilots):
    return max(abs(sum(cmath.exp(2j * math.pi * v * d / n) for v in pilots))
               for d in range(1, length)) / len(pilots)


def score(obj):
    n, length, p = validate(obj)
    per_loss = [(v, mu(n, length, [x for x in p if x != v])) for v in p]
    worst = max(t for _, t in per_loss)
    return {
        "task": obj["task"],
        "pilots": p,
        "mu_full": round(mu(n, length, p), 10),
        "mu_worst": round(worst, 10),
        "worst_lost_tones": [v for v, t in per_loss if abs(t - worst) <= 1e-10],
        "mu_by_lost_tone": {str(v): round(t, 10) for v, t in per_loss},
    }


def load_submission(path):
    with Path(path).open("rb") as fp:
        raw = fp.read(4097)
    if len(raw) > 4096:
        raise ValueError("Submission must fit in 4096 bytes")
    return json.loads(raw.decode("utf-8-sig"), object_pairs_hook=read_object)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", nargs="+", help="Local JSON file(s)")
    args = parser.parse_args()
    for filename in args.submission:
        try:
            result = score(load_submission(filename))
        except (ValueError, OSError, RecursionError) as error:
            parser.error(f"{filename}: {error}")
        print(json.dumps(result, ensure_ascii=True))
