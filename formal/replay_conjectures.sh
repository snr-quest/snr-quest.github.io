#!/usr/bin/env bash
# Run from a clean checkout with Lean 4.36.0 and Lake on PATH.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
echo "Checking open conjecture statements in $tmp"
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git "$tmp/mathlib"
cd "$tmp/mathlib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
files=(ChainGap BitBudget TimingRadius EigenfilterTraining ResearchTree BitBudgetL4 MiLAC MiLACTree ISAC ISACTree AirCalibration AirCalibrationTree)
for f in "${files[@]}"; do
  cp "$root/$f.lean" .
done
mapfile -t modules < <(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "${files[@]/%/.lean}" | sort -u)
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
targets = {"LCD004_RFChainGap.Conjecture", "LCD005_SamplingPhaseTransition.Conjecture", "LCD006_AsyncTimingCorrection.Conjecture", "LCD007_EigenfilterTrainingLaw.Conjecture"}
targets.update("RT4."+name for name in (
    "Upper","Lower","BaseUpper","BaseLower","OpenGap","CloseGap",
    "UpperJoin","LowerJoin","RootJoin"))
targets.update("RT5."+name for name in ("SwitchJoin","LocalizeJoin","Joint","RootJoin"))
targets.update("RT5L4."+name for name in (
    "MinimaxUpper","MinimaxLower","LeftWinsJoin","RightWinsJoin","TooFewJoin","TooManyJoin"))
targets.add("LCD008_MiLACRigidity.Conjecture")
targets.update("RT8."+name for name in (
    "Circuit", "Invertible", "Balance", "RigidityTest",
    "ChartRank", "ChartWitness", "RankCap", "Sufficiency",
    "FrameWitness", "TypicalRank", "FullSynthesis", "Compatibility",
    "Independence", "SymmetricExtension", "Sparsification", "Necessity",
    "ReflectionRank", "RegularLift", "DimensionBudget", "TangentDimension",
    "ReflectionKernel", "InjectiveResponse", "RootJoin", "CircuitJoin",
    "RigidityJoin", "SufficiencyJoin", "SynthesisJoin", "NecessityJoin",
    "DimensionJoin"))
targets.add("LCD009_ISACReferenceBits.Conjecture")
targets.update("RT9."+name for name in (
    "CdfContinuity", "CdfOrder", "CdfLimits", "Calibration",
    "FiniteSelector", "MeasurableScores", "Rules", "BankCoverage",
    "ThresholdMargin", "NoiseProjection", "TruePeak", "WrongPeaks",
    "FixedBank", "Achievability", "CellComparison", "AverageProfile",
    "CellAccounting", "FiniteBound", "MoreBits", "RareQuantiles",
    "GaussianRatio", "LowBudget", "Converse", "CalibrationJoin",
    "RulesJoin", "TruePeakJoin", "AchievabilityJoin", "FiniteBoundJoin",
    "LowBudgetJoin", "ConverseJoin", "RootJoin"))
targets.add("LCD010_AirCalibration.Conjecture")
targets.update("RT10."+name for name in (
    "RankCap", "RankRealization", "BudgetEquivalence", "MainNonsingular",
    "ContinuousEcho", "LocalConditioning", "Stable", "FixedComparison",
    "Hardware", "SmoothChannel", "SmoothInverse", "SmoothModel",
    "ZeroSlice", "ScalarTaylor", "FiniteAggregation", "Expansion",
    "DelayRank", "AtomRank", "BaselineProduct", "DistinctDelays",
    "BaseRank", "SharedColumns", "FirstGrowth", "TwoDirections",
    "Geometry", "BothUpper", "BelowLower", "ProbeBound",
    "AtLower", "Approximation", "BudgetJoin", "StabilityJoin",
    "HardwareJoin", "SmoothJoin", "ExpansionJoin", "BaseJoin",
    "GeometryJoin", "ApproximationJoin", "RootJoin"))
families = {"RT5."+name for name in (
    "Switch","LeftWins","RightWins","Localize","TooFew","TooMany","Budget")}
families.update("RT5L4."+name for name in (
    "LeftBeatsBitStarved","LeftBeatsHighBasin",
    "RightBeatsUndersampled","RightBeatsLowBasin",
    "TooFewExtremeLeft","TooFewNearLeft","TooFewRight",
    "TooManyLeft","TooManyNearRight","TooManyExtremeRight"))
for name in families:
    sig = f"{name} (t : RT5.Candidate) : Prop" if name.startswith("RT5.") else f"{name} (t : RT5.Candidate) : Prop"
    if not (re.search(rf"^{re.escape(name)} \(t : RT5\.Candidate\) : Prop$", text, re.M) or
            re.search(rf"^{re.escape(name)} \(t : Candidate\) : Prop$", text, re.M)):
        raise SystemExit(f"Missing parameterized obligation {name}")
for target in targets:
    if f"{target} : Prop" not in text:
        raise SystemExit(f"Missing #check Prop output for {target}")
parsed = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if {decl for decl, _ in parsed} != targets | families:
    raise SystemExit(f"Unexpected declaration list: {parsed}")
for decl, used in parsed:
    axioms = {x.strip() for x in used.split(",") if x.strip()}
    if not axioms <= allowed:
        raise SystemExit(f"Unexpected axiom in {decl}: {axioms}")
PY
