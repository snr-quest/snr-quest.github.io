#!/usr/bin/env bash
# Run from a clean checkout with Lean 4.36.0 and Lake on PATH.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
echo "Checking CD-004 and CD-005 in $tmp"
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git "$tmp/mathlib"
cd "$tmp/mathlib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
files=(ChainGap BitBudget)
for f in "${files[@]}"; do
  cp "$root/$f.lean" .
done
mapfile -t modules < <(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' ChainGap.lean BitBudget.lean | sort -u)
test "${#modules[@]}" -gt 0
lake exe cache get "${modules[@]}"
mkdir "$tmp/objects"
mathlib_path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$tmp/objects:$mathlib_path"
for f in "${files[@]}"; do
  echo "Checking $f"
  lean -j2 -o "$tmp/objects/$f.olean" "$f.lean" 2>&1 | tee -a "$tmp/deps.txt"
done
python3 -I - "$tmp/deps.txt" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text(encoding="utf-8")
if "warning:" in text or "sorryAx" in text:
    raise SystemExit("Warnings or sorryAx in Lean output")
for target in ("CD004.Conjecture", "CD005.Conjecture"):
    if f"{target} : Prop" not in text:
        raise SystemExit(f"Missing #check Prop output for {target}")
parsed = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if {decl for decl, _ in parsed} != {"CD004.Conjecture", "CD005.Conjecture"}:
    raise SystemExit(f"Unexpected declaration list: {parsed}")
for decl, used in parsed:
    axioms = {x.strip() for x in used.split(",") if x.strip()}
    if not axioms <= allowed:
        raise SystemExit(f"Unexpected axiom in {decl}: {axioms}")
PY
