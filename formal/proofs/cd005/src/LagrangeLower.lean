import ResearchTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Fourier.AddCircle
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Lagrange

/-- The classical Lagrange basis coefficient at an external point `z`. -/
def lagrangeWeight {m : ℕ} (v : Fin m → ℝ) (i : Fin m) (z : ℝ) : ℝ :=
  (Lagrange.nodal Finset.univ v).eval z *
    Lagrange.nodalWeight Finset.univ v i * (z - v i)⁻¹

lemma lagrangeWeight_eq_prod {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v)
    (i : Fin m) {z : ℝ} (hz : z ≠ v i) :
    lagrangeWeight v i z =
      (∏ j ∈ Finset.univ.erase i, (z - v j)) /
        (∏ j ∈ Finset.univ.erase i, (v i - v j)) := by
  have hi : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
  have hnode := Lagrange.nodal_eq_mul_nodal_erase (s := Finset.univ) (v := v) hi
  have hnodaleval : (Lagrange.nodal Finset.univ v).eval z =
      (z - v i) * ∏ j ∈ Finset.univ.erase i, (z - v j) := by
    rw [hnode]
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Lagrange.eval_nodal, mul_comm]
  have hden : (∏ j ∈ Finset.univ.erase i, (v i - v j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero.mpr (fun h => hji (hv h).symm)
  have hdeninv : Lagrange.nodalWeight Finset.univ v i =
      (∏ j ∈ Finset.univ.erase i, (v i - v j))⁻¹ := by
    simp [Lagrange.nodalWeight]
  dsimp [lagrangeWeight]
  rw [hnodaleval, hdeninv]
  field_simp [hz, hden]

/-- Lagrange weight as normalized nodal polynomial divided by `(z - v i)` and
the derivative at the node. -/
lemma lagrangeWeight_eq_nodal_derivative {m : ℕ} {v : Fin m → ℝ}
    (hv : Function.Injective v) (i : Fin m) {z : ℝ} (hz : z ≠ v i) :
    lagrangeWeight v i z =
      (Lagrange.nodal Finset.univ v).eval z /
        ((z - v i) * (Polynomial.derivative
          (Lagrange.nodal Finset.univ v)).eval (v i)) := by
  have hi : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
  have hw := Lagrange.nodalWeight_eq_eval_derivative_nodal (s := Finset.univ) (v := v) hi
  have hwne : Lagrange.nodalWeight Finset.univ v i ≠ 0 := by
    exact Lagrange.nodalWeight_ne_zero (s := Finset.univ) hv.injOn hi
  have hderiv : (Polynomial.derivative (Lagrange.nodal Finset.univ v)).eval (v i) ≠ 0 := by
    intro hzero
    apply hwne
    rw [hw, hzero, inv_zero]
  dsimp [lagrangeWeight]
  rw [hw]
  field_simp [hz, hderiv]

/-- Lagrange interpolation identity for a polynomial of degree `< m` at an
external point `z` not equal to any node. -/
theorem eval_eq_sum_lagrangeWeight {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v)
    {H : Polynomial ℝ} (hdeg : H.degree < m) {z : ℝ} (hz : ∀ i : Fin m, z ≠ v i) :
    H.eval z = ∑ i : Fin m, lagrangeWeight v i z * H.eval (v i) := by
  have hvs : Set.InjOn v ((Finset.univ : Finset (Fin m)) : Set (Fin m)) :=
    hv.injOn
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
  have hdeg' : H.degree < (Finset.univ : Finset (Fin m)).card := by
    simpa [hcard] using hdeg
  have hinterp : H = Lagrange.interpolate Finset.univ v (fun i => H.eval (v i)) :=
    Lagrange.eq_interpolate hvs hdeg'
  rw [hinterp]
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin m)), z ≠ v i := by
    intro i _; exact hz i
  rw [Lagrange.eval_interpolate_not_at_node (fun i => H.eval (v i)) hx]
  have hat : ∀ i : Fin m,
      (Lagrange.interpolate Finset.univ v (fun j => H.eval (v j))).eval (v i) =
        H.eval (v i) := by
    intro i
    exact Lagrange.eval_interpolate_at_node (fun j => H.eval (v j)) hvs
      (Finset.mem_univ i)
  simp_rw [hat]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [lagrangeWeight]
  ring

/-- Sum of absolute Lagrange weights over the indices selected by `P`. -/
def selectedWeightSum {m : ℕ} (v : Fin m → ℝ) (P : Fin m → Prop) [DecidablePred P]
    (z : ℝ) : ℝ :=
  ∑ i : Fin m, if P i then |lagrangeWeight v i z| else 0

/-- Two-plate Lagrange lower bound: if a polynomial of degree `< m` equals one
at `z`, is bounded by `ε` at the `P`-selected nodes and by `M` at the other
nodes, then `1 ≤ ε * selectedWeightSum P + M * selectedWeightSum (¬P)`. -/
theorem one_le_plate_weight_bound {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v)
    {H : Polynomial ℝ} (hdeg : H.degree < m) {z : ℝ} (hz : ∀ i, z ≠ v i)
    (hHz : H.eval z = 1) (P : Fin m → Prop) [DecidablePred P]
    {ε M : ℝ} (_hε0 : 0 ≤ ε) (_hM0 : 0 ≤ M)
    (hright : ∀ i, P i → |H.eval (v i)| ≤ ε)
    (hleft : ∀ i, ¬ P i → |H.eval (v i)| ≤ M) :
    1 ≤ ε * selectedWeightSum v P z +
      M * selectedWeightSum v (fun i => ¬ P i) z := by
  have hsum := eval_eq_sum_lagrangeWeight hv hdeg hz
  have hsum1 : (∑ i : Fin m, lagrangeWeight v i z * H.eval (v i)) = 1 := by
    rw [← hsum, hHz]
  have h1 : (1 : ℝ) = |∑ i : Fin m, lagrangeWeight v i z * H.eval (v i)| := by
    rw [hsum1, abs_one]
  rw [h1]
  have htri : |∑ i : Fin m, lagrangeWeight v i z * H.eval (v i)| ≤
      ∑ i : Fin m, |lagrangeWeight v i z * H.eval (v i)| := by
    simpa using Finset.abs_sum_le_sum_abs (f := fun i : Fin m =>
      lagrangeWeight v i z * H.eval (v i)) (s := Finset.univ)
  refine htri.trans ?_
  dsimp [selectedWeightSum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hPi : P i
  · have hsec : (if ¬ P i then |lagrangeWeight v i z| else (0:ℝ)) = 0 := by
      rw [ite_eq_right (not_not.mpr hPi)]
    rw [ite_eq_left hPi, hsec, abs_mul]
    have hw : 0 ≤ |lagrangeWeight v i z| := abs_nonneg _
    have hm := mul_le_mul_of_nonneg_left (hright i hPi) hw
    nlinarith
  · have hsec : (if P i then |lagrangeWeight v i z| else (0:ℝ)) = 0 := by
      rw [ite_eq_right hPi]
    have hsec2 : (if ¬ P i then |lagrangeWeight v i z| else (0:ℝ)) =
        |lagrangeWeight v i z| := ite_eq_left hPi
    rw [hsec, hsec2, abs_mul]
    have hw : 0 ≤ |lagrangeWeight v i z| := abs_nonneg _
    have hm := mul_le_mul_of_nonneg_left (hleft i hPi) hw
    nlinarith

/-- Absolute-value bound on one Lagrange weight from numerator and denominator
product bounds. -/
lemma abs_lagrangeWeight_le_div {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v)
    (i : Fin m) {z : ℝ} (hz : z ≠ v i) {A B : ℝ} (hB : 0 < B)
    (hnum : |∏ j ∈ Finset.univ.erase i, (z - v j)| ≤ A)
    (hden : B ≤ |∏ j ∈ Finset.univ.erase i, (v i - v j)|) :
    |lagrangeWeight v i z| ≤ A / B := by
  rw [lagrangeWeight_eq_prod hv i hz, abs_div]
  exact div_le_div₀ (le_trans (abs_nonneg _) hnum) hnum hB hden

/-- Uniform bound on a selected Lagrange weight sum from a uniform per-node bound. -/
lemma selectedWeightSum_le_of_forall {m : ℕ} (v : Fin m → ℝ) (P : Fin m → Prop)
    [DecidablePred P] (z : ℝ) {Bnd : ℝ} (hBnd : 0 ≤ Bnd)
    (h : ∀ i, P i → |lagrangeWeight v i z| ≤ Bnd) :
    selectedWeightSum v P z ≤ m * Bnd := by
  dsimp [selectedWeightSum]
  calc
    (∑ i : Fin m, if P i then |lagrangeWeight v i z| else (0 : ℝ))
        ≤ ∑ _i : Fin m, Bnd := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hPi : P i
          · rw [ite_eq_left hPi]; exact h i hPi
          · rw [ite_eq_right hPi]; exact hBnd
    _ = m * Bnd := by simp [Finset.sum_const, mul_comm]

/-- Assembled exact Lagrange certificate: if the nodal-product numerator is at
most `A`, denominators on the `P`-plate are at least `B_R > 0`, denominators on
the complement plate are at least `B_L > 0`, and `H` has the two plate bounds
`ε` and `M`, then
`1 ≤ m * (A / B_R) * ε + m * (A / B_L) * M`. -/
theorem one_le_exponential_plate_certificate {m : ℕ} {v : Fin m → ℝ}
    (hv : Function.Injective v) {H : Polynomial ℝ} (hdeg : H.degree < m)
    {z : ℝ} (hz : ∀ i, z ≠ v i) (hHz : H.eval z = 1)
    (P : Fin m → Prop) [DecidablePred P] {ε M A BR BL : ℝ}
    (_hε0 : 0 ≤ ε) (_hM0 : 0 ≤ M) (hBR : 0 < BR) (hBL : 0 < BL)
    (hA : 0 ≤ A)
    (hright_bound : ∀ i, P i → |H.eval (v i)| ≤ ε)
    (hleft_bound : ∀ i, ¬ P i → |H.eval (v i)| ≤ M)
    (hnum : ∀ i, |∏ j ∈ Finset.univ.erase i, (z - v j)| ≤ A)
    (hdenR : ∀ i, P i → BR ≤ |∏ j ∈ Finset.univ.erase i, (v i - v j)|)
    (hdenL : ∀ i, ¬ P i → BL ≤ |∏ j ∈ Finset.univ.erase i, (v i - v j)|) :
    1 ≤ m * (A / BR) * ε + m * (A / BL) * M := by
  have hbase := one_le_plate_weight_bound hv hdeg hz hHz P _hε0 _hM0
    hright_bound hleft_bound
  have hwR : ∀ i, P i → |lagrangeWeight v i z| ≤ A / BR := by
    intro i hPi
    exact abs_lagrangeWeight_le_div hv i (hz i) hBR (hnum i) (hdenR i hPi)
  have hwL : ∀ i, ¬ P i → |lagrangeWeight v i z| ≤ A / BL := by
    intro i hni
    exact abs_lagrangeWeight_le_div hv i (hz i) hBL (hnum i) (hdenL i hni)
  have hsumR : selectedWeightSum v P z ≤ m * (A / BR) :=
    selectedWeightSum_le_of_forall v P z (div_nonneg hA hBR.le) hwR
  have hsumL : selectedWeightSum v (fun i => ¬ P i) z ≤ m * (A / BL) :=
    selectedWeightSum_le_of_forall v (fun i => ¬ P i) z (div_nonneg hA hBL.le) hwL
  have hεR : 0 ≤ m * (A / BR) := by positivity
  have hML : 0 ≤ m * (A / BL) := by positivity
  nlinarith

end CD005Lagrange

#print axioms CD005Lagrange.lagrangeWeight_eq_prod
#print axioms CD005Lagrange.eval_eq_sum_lagrangeWeight
#print axioms CD005Lagrange.one_le_plate_weight_bound
