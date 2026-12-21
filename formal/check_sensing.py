"""Fail if a required theorem is missing or uses an unapproved axiom."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from mw_check import axiom_report

REQUIRED = (
    "sampling", "support", "denominator_min", "normalized", "reversal",
    "envelope", "factor_bounds", "identical", "extra",
    "no_sample_decoder", "no_continuous_decoder",
)


def check(log):
    for key in REQUIRED:
        name = "ErrorSensing." + key
        if axiom_report(log, name) is None:
            raise ValueError(f"Missing, ambiguous or unsafe axiom report for {name}")


if __name__ == "__main__":
    check(Path(sys.argv[1]).read_text(encoding="utf8"))
    print(f"Verified axiom reports for {len(REQUIRED)} SP-001 theorems.")
