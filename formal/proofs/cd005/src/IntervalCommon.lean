import IntervalJ
set_option linter.all false

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

/-- Integration of a constant enclosure on one grid cell.  These generic
lemmas are shared by the period and derivative certificates. -/
def constCellLow (N : Nat) (B : QBox) : QBox :=
  boxMul (M0Box N) (boxPoint B.1)

def constCellHigh (N : Nat) (B : QBox) : QBox :=
  boxMul (M0Box N) (boxPoint B.2)

lemma cellWidth_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N) :
    Sound (M0Box N) (gridAng N (j + 1) - gridAng N j) := by
  have hm := (momentsAt_sound (N := N) (j := j) hN).1
  have hrm : RMom j N 0 = gridAng N (j + 1) - gridAng N j := rfl
  rw [hrm] at hm
  simpa [momentsAt] using hm

lemma constCell_lower_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {B : QBox} {f : ℝ → ℝ}
    (hB : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), Sound B (f θ))
    (hf : ContinuousOn f (Set.Icc (gridAng N j) (gridAng N (j + 1)))) :
    qval (constCellLow N B).1 ≤ ∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ := by
  let a : ℝ := gridAng N j
  let b : ℝ := gridAng N (j + 1)
  have hab : a ≤ b := by
    have h := (cell_grid_basic hN hj).1
    simpa [a, b, gridAng] using h
  have hB' : ∀ θ ∈ Set.Icc a b, Sound B (f θ) := by
    intro θ hθ
    exact hB θ (by simpa [a, b] using hθ)
  have hf' : ContinuousOn f (Set.Icc a b) := by simpa [a, b] using hf
  have hint : IntervalIntegrable f volume a b :=
    hf'.intervalIntegrable_of_Icc (μ := volume) hab
  have hm0 : Sound (M0Box N) (b - a) := by
    simpa [a, b] using cellWidth_sound hN hj
  have hmul := boxMul_sound hm0 (boxPoint_sound B.1)
  have hlowreal : qval (constCellLow N B).1 ≤ (b - a) * qval B.1 := hmul.1
  have hmono := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := qval B.1)) hint (fun θ hθ => (hB' θ hθ).1)
  have hconst : (∫ _θ in a..b, qval B.1) = (b - a) * qval B.1 := by simp
  rw [hconst] at hmono
  apply hlowreal.trans
  simpa [a, b] using hmono

lemma constCell_upper_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {B : QBox} {f : ℝ → ℝ}
    (hB : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), Sound B (f θ))
    (hf : ContinuousOn f (Set.Icc (gridAng N j) (gridAng N (j + 1)))) :
    (∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ) ≤ qval (constCellHigh N B).2 := by
  let a : ℝ := gridAng N j
  let b : ℝ := gridAng N (j + 1)
  have hab : a ≤ b := by
    have h := (cell_grid_basic hN hj).1
    simpa [a, b, gridAng] using h
  have hB' : ∀ θ ∈ Set.Icc a b, Sound B (f θ) := by
    intro θ hθ
    exact hB θ (by simpa [a, b] using hθ)
  have hf' : ContinuousOn f (Set.Icc a b) := by simpa [a, b] using hf
  have hint : IntervalIntegrable f volume a b :=
    hf'.intervalIntegrable_of_Icc (μ := volume) hab
  have hm0 : Sound (M0Box N) (b - a) := by
    simpa [a, b] using cellWidth_sound hN hj
  have hmul := boxMul_sound hm0 (boxPoint_sound B.2)
  have hhighreal : (b - a) * qval B.2 ≤ qval (constCellHigh N B).2 := hmul.2
  have hmono := intervalIntegral.integral_mono_on hab hint
    (intervalIntegrable_const (c := qval B.2)) (fun θ hθ => (hB' θ hθ).2)
  have hconst : (∫ _θ in a..b, qval B.2) = (b - a) * qval B.2 := by simp
  rw [hconst] at hmono
  refine le_trans ?_ hhighreal
  simpa [a, b] using hmono

lemma constGrid_bounds {N : Nat} (hN : 2 ≤ N) {B : Nat → QBox} {f : ℝ → ℝ}
    (hB : ∀ j < N, ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), Sound (B j) (f θ))
    (hf : ∀ j < N, ContinuousOn f (Set.Icc (gridAng N j) (gridAng N (j + 1)))) :
    qval (∑ j ∈ Finset.range N, (constCellLow N (B j)).1) ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ ∧
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) ≤
        qval (∑ j ∈ Finset.range N, (constCellHigh N (B j)).2) := by
  have hNpos : 0 < N := by omega
  have hlow : ∀ j < N, qval (constCellLow N (B j)).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ := by
    intro j hj
    exact constCell_lower_sound hN hj (hB j hj) (hf j hj)
  have hhigh : ∀ j < N,
      (∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ) ≤
        qval (constCellHigh N (B j)).2 := by
    intro j hj
    exact constCell_upper_sound hN hj (hB j hj) (hf j hj)
  have hint : ∀ j < N, IntervalIntegrable f volume (gridAng N j) (gridAng N (j + 1)) := by
    intro j hj
    have hab : gridAng N j ≤ gridAng N (j + 1) := by
      have h := (cell_grid_basic hN hj).1
      simpa [gridAng] using h
    exact (hf j hj).intervalIntegrable_of_Icc (μ := volume) hab
  have hsumint := intervalIntegral.sum_integral_adjacent_intervals
    (a := gridAng N) (n := N) (f := f) (μ := volume) hint
  rw [gridAng_zero N, gridAng_N hNpos] at hsumint
  constructor
  · rw [qval_sum]
    calc
      ∑ j ∈ Finset.range N, qval (constCellLow N (B j)).1
          ≤ ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ :=
        Finset.sum_le_sum (fun j hj => hlow j (Finset.mem_range.mp hj))
      _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := hsumint
  · rw [qval_sum]
    calc
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) =
          ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ := hsumint.symm
      _ ≤ ∑ j ∈ Finset.range N, qval (constCellHigh N (B j)).2 :=
        Finset.sum_le_sum (fun j hj => hhigh j (Finset.mem_range.mp hj))

end CD005Interval
