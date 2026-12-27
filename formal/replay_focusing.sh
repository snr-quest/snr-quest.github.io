#!/usr/bin/env bash
# Run from a clean checkout with Lean 4.36.0 and Lake on PATH.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
echo "Checking C-CD-001-Robust-Focusing in $tmp"
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git "$tmp/mathlib"
cd "$tmp/mathlib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
files=(RobustFocusing)
for f in "${files[@]}"; do
  cp "$root/$f.lean" .
done
mapfile -t modules < <(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' RobustFocusing.lean | sort -u)
test "${#modules[@]}" -gt 0
lake exe cache get "${modules[@]}"
# A source-only Mathlib/ at the repository root shadows .lake/build/lib/lean
# when it is placed on LEAN_PATH. Only expose our own compiled modules here.
mkdir "$tmp/objects"
mathlib_path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$tmp/objects:$mathlib_path"
for f in "${files[@]}"; do
  echo "Checking $f"
  lean -j2 -o "$tmp/objects/$f.olean" "$f.lean" | tee -a "$tmp/deps.txt"
done
python3 -I - "$tmp/deps.txt" <<'PY'
from pathlib import Path
import sys
names = "efficiency projected two_sided partial_update anchored robust_test".split()
want = [f"'RobustFocusing.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for name in names]
if sorted(Path(sys.argv[1]).read_text().splitlines()) != sorted(want):
    raise SystemExit("Missing result, unexpected diagnostic or axiom")
PY
