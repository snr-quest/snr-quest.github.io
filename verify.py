"""Recompute every pilot-loss score from all column pairs, independently of score.mu."""
import cmath
import sys
from pathlib import Path
from itertools import combinations

sys.path.insert(0, str(Path(__file__).resolve().parent))
from score import load_submission, score


def coherence(pilots):
    cols = [[cmath.exp(-2j * cmath.pi * t * k / 64) for k in pilots] for t in range(16)]
    return max(abs(sum(a.conjugate() * b for a, b in zip(p, q))) / len(pilots)
               for p, q in combinations(cols, 2))


def verify(obj):
    reference = score(obj)
    if reference["task"] != "pilot64-v1":
        raise ValueError("Expected a pilot64-v1 layout")
    pilots = reference["pilots"]
    errors = [abs(coherence(pilots) - reference["mu_full"])]
    loss = []
    for k in pilots:
        loss.append(coherence([p for p in pilots if p != k]))
        errors.append(abs(loss[-1] - reference["mu_by_lost_tone"][str(k)]))
    errors.append(abs(max(loss) - reference["mu_worst"]))
    if max(errors) > 5.01e-11:
        raise ValueError("Column-pair cross-check failed")
    return max(errors)


if __name__ == "__main__":
    for filename in sys.argv[1:] or ["start64.json"]:
        print(filename, "verified. Maximum error versus reported scores:", verify(load_submission(filename)))
