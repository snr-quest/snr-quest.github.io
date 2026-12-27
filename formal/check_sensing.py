"""Fail if a required theorem is missing or uses an unapproved axiom."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from mw_check import axiom_report

REQUIRED = (
    "sampling", "support", "denominator_min", "normalized", "reversal",
    "envelope", "factor_bounds", "identical", "extra",
    "no_sample_decoder", "no_continuous_decoder",
    "inverse_ae", "spectrum_mem", "spectrum_zero", "synth_input",
    "time_ae", "transform_ae", "away", "membership",
    "finite_energy", "peak_bounds", "shared_peak", "cell_index",
    "projected_mean", "at_sample", "no_clipping", "bin_error",
    "eq_six", "measured_equal", "exact_min", "factor_eq",
    "within_budget", "parameters", "valid_input", "data_collision",
    "finite_sample_failure", "finite_continuous_failure", "peak_essential", "observed_indices",
    "infinite_data_separates",
)


def check(log):
    for key in REQUIRED:
        name = "ErrorSensing." + key
        if axiom_report(log, name) is None:
            raise ValueError(f"Missing, ambiguous or unsafe axiom report for {name}")


if __name__ == "__main__":
    check(Path(sys.argv[1]).read_text(encoding="utf8"))
    print(f"Verified axiom reports for {len(REQUIRED)} C-SP-001-Error-Sensing-Collision theorems.")
