#!/usr/bin/env bash
# Prepare a read-only Mathlib v4.36.0 + compiled tree modules.
set -euo pipefail

root="$(cd "$(dirname "$0")" && pwd)"
target="${SNR_MATHLIB_HOME:-${RUNNER_TEMP:-${TMPDIR:-/tmp}}/snr-mathlib-4.36.0}"
mkdir -p "$target"

files=(ChainGap BitBudget ResearchTree BitBudgetL4 MiLAC MiLACTree ISAC ISACTree AirCalibration AirCalibrationTree)
cache_ready() {
  [[ -f "$target/lean_path.txt" ]] || return 1
  local f
  for f in "${files[@]}"; do
    [[ -s "$target/objects/$f.olean" ]] || return 1
    cmp -s "$root/$f.lean" "$target/mathlib/$f.lean" || return 1
  done
}
if cache_ready; then
  echo "Reusing cached Mathlib and tree modules at $target"
  chmod -R a+rX "$target"
  if [[ -n "${GITHUB_ENV:-}" ]]; then
    echo "SNR_MATHLIB_HOME=$target" >> "$GITHUB_ENV"
  fi
  exit 0
fi

if [[ -n "${SNR_LEAN_HOME:-}" && -d "$SNR_LEAN_HOME/bin" ]]; then
  export PATH="$SNR_LEAN_HOME/bin:$PATH"
fi

rm -rf "$target/mathlib" "$target/objects"
echo "Building Mathlib v4.36.0 environment at $target"
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git "$target/mathlib"
cd "$target/mathlib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842

for f in "${files[@]}"; do
  cp "$root/$f.lean" .
done

mapfile -t modules < <(
  {
    awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "${files[@]/%/.lean}"
    printf '%s\n' \
      Mathlib.Tactic.Linarith \
      Mathlib.Tactic.Positivity \
      Mathlib.Tactic.Ring \
      Mathlib.Tactic.FieldSimp \
      Mathlib.Tactic.GCongr \
      Mathlib.RingTheory.Polynomial.Chebyshev \
      Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic \
      Mathlib.LinearAlgebra.Lagrange \
      Mathlib.Analysis.SpecialFunctions.Bernstein \
      Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse \
      Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv \
      Mathlib.Analysis.SpecialFunctions.Trigonometric.Series \
      Mathlib.Analysis.Calculus.Taylor \
      Mathlib.Analysis.Complex.CauchyIntegral \
      Mathlib.Analysis.Complex.TaylorSeries \
      Mathlib.Analysis.Analytic.RadiusLiminf \
      Mathlib.Analysis.Analytic.Uniqueness \
      Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus \
      Mathlib.Analysis.Fourier.AddCircle
  } | sort -u
)
test "${#modules[@]}" -gt 0
lake exe cache get "${modules[@]}"

mkdir -p "$target/objects"
mathlib_path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$target/objects:$mathlib_path"
for f in "${files[@]}"; do
  echo "Compiling $f.lean"
  lean -j2 -o "$target/objects/$f.olean" "$f.lean"
done

python3 -I - "$target" "${SNR_LEAN_HOME:-}" "$LEAN_PATH" <<'PY'
import os
from pathlib import Path
import sys

target = Path(sys.argv[1]).resolve()
lean_home = Path(sys.argv[2]).resolve() if sys.argv[2] else None
raw_paths = [p for p in sys.argv[3].split(":") if p]
rels = []
for p in raw_paths:
    resolved = Path(p).resolve()
    try:
        rel = resolved.relative_to(target).as_posix()
        if rel not in rels:
            rels.append(rel)
    except ValueError:
        if lean_home and (resolved == lean_home or lean_home in resolved.parents):
            continue
        raise SystemExit(f"Unexpected external LEAN_PATH entry: {p}")
(target / "lean_path.txt").write_text(":".join(rels) + "\n", encoding="utf-8")
PY

rm -rf "$target/mathlib/.git"
chmod -R a+rX "$target"
if [[ -n "${GITHUB_ENV:-}" ]]; then
  echo "SNR_MATHLIB_HOME=$target" >> "$GITHUB_ENV"
fi
