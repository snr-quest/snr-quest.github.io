#!/usr/bin/env bash
# Run from a clean checkout with Lean 4.36.0 and Lake on PATH.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
echo "Checking the B09 witness in $tmp"
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git "$tmp/mathlib"
cd "$tmp/mathlib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
files=(SensingReference SensingSpace SensingQuantizer SensingTheorem)
for f in "${files[@]}"; do
  cp "$root/formal/$f.lean" .
done
mapfile -t modules < <(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' Sensing*.lean | sort -u)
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
python3 -I "$root/formal/check_sensing.py" "$tmp/deps.txt"
