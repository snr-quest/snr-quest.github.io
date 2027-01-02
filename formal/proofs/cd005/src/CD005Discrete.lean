import ResearchTree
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set Polynomial Finset
open scoped Topology
open LCD005_SamplingPhaseTransition RT5
open Complex (exp I)

namespace CD005Discrete

/-- The `N` Chebyshev--Gauss angles in `(0, π)`. -/
noncomputable def theta (N j : ℕ) : ℝ := (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) * π

private lemma exp_sub_one_ne_zero {N : ℕ} {k : ℤ} (hN : N ≠ 0)
    (hk : ¬(2 * N : ℤ) ∣ k) : exp (k / N * π * I) ≠ 1 := by
  contrapose hk
  obtain ⟨m, hx⟩ := Complex.exp_eq_one_iff.mp hk
  have h : k = 2 * N * m := by
    apply (@Int.cast_inj ℂ _ _).mp
    linear_combination (norm := (push_cast; field [show (N : ℂ) ≠ 0 by aesop])) hx * (N / π / I)
  exact ⟨m, h⟩

private lemma sum_exp {N : ℕ} {k : ℤ} (hN : N ≠ 0) (hk : ¬(2 * N : ℤ) ∣ k) :
    ∑ i ∈ range N, exp ((k * ((2 * i + 1) / (2 * N) * π)) * I) =
      (exp (k / (2 * N) * π * I) / (exp (k / N * π * I) - 1)) * ((-1) ^ k - 1) := by
  suffices (∑ i ∈ range N, exp ((k * ((2 * i + 1) / (2 * N) * π)) * I)) *
      exp (-(k / (2 * N) * π * I)) * (exp (k / N * π * I) - 1) = (-1) ^ k - 1 by
    rw [Complex.exp_neg] at this
    have hf {s a b t : ℂ} (h : s * a⁻¹ * b = t) (ha : a ≠ 0) (hb : b ≠ 0) : s = a / b * t := by
      linear_combination (norm := field) h * a / b
    apply hf this (Complex.exp_ne_zero _) (by grind [exp_sub_one_ne_zero])
  convert geom_sum_mul (exp (k / N * π * I)) N using 1
  · simp_rw [sum_mul]
    congr! 1 with i hi
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    grind
  · rw [← Complex.exp_nat_mul,
      show (N * (k / N * π * I)) = k * (π * I) by field [show (N : ℂ) ≠ 0 by aesop],
      Complex.exp_int_mul, Complex.exp_pi_mul_I]

lemma sum_cos_range_eq_zero {N : ℕ} {k : ℤ} (hN : N ≠ 0) (hk : ¬(2 * N : ℤ) ∣ k) :
    ∑ i ∈ range N, cos (k * ((2 * i + 1) / (2 * N) * π)) = 0 := by
  suffices ∑ i ∈ range N, 2 * cos (k * ((2 * i + 1) / (2 * N) * π)) = 0 by
    rw [← Finset.mul_sum] at this
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  suffices (∑ i ∈ range N, 2 * cos (k * ((2 * i + 1) / (2 * N) * π)) : ℂ) = 0 by
    norm_cast at this ⊢
  suffices ∑ i ∈ range N, 2 * Complex.cos (k * ((2 * i + 1) / (2 * N) * π)) = 0 by aesop
  simp_rw [Complex.two_cos, ← neg_mul, ← Int.cast_neg]
  have hneg : (-1 : ℂ) ^ (-k) = (-1) ^ k := by
    rw [← Int.cast_negOnePow, ← Int.cast_negOnePow]
    simp
  rw [sum_add_distrib, sum_exp hN hk, sum_exp hN (by aesop), Int.cast_neg,
    neg_div, neg_mul, neg_mul, Complex.exp_neg, neg_div, neg_mul, neg_mul,
    Complex.exp_neg, hneg, ← add_mul, mul_eq_zero_of_left]
  set z := exp (k / (2 * N) * π * I) with hz
  have hz₂ : exp (k / N * π * I) = z ^ 2 := by
    rw [hz, ← Complex.exp_nat_mul]
    grind
  rw [hz₂, ← inv_pow z 2]
  field [show z ≠ 0 by grind [Complex.exp_ne_zero],
    show (z ^ 2 - 1 ≠ 0) ∧ (1 - z ^ 2 ≠ 0) by grind [exp_sub_one_ne_zero]]

lemma sum_cos_eq_zero {N : ℕ} {k : ℤ} (hN : 0 < N) (hk : ¬(2 * N : ℤ) ∣ k) :
    ∑ j : Fin N, cos ((k : ℝ) * theta N j) = 0 := by
  calc
    ∑ j : Fin N, cos ((k : ℝ) * theta N j) =
        ∑ j ∈ range N, cos ((k : ℝ) * theta N j) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => cos ((k : ℝ) * theta N j)) N
    _ = 0 := by
      simpa only [theta, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one] using sum_cos_range_eq_zero (N := N) (k := k) hN.ne' hk

lemma not_dvd_of_natAbs_lt {N : ℕ} {k : ℤ} (hk : k ≠ 0)
    (habs : k.natAbs < 2 * N) : ¬(2 * N : ℤ) ∣ k := by
  intro hdiv
  apply hk
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  simpa [Int.natAbs_mul] using habs

lemma sum_cos_nat_eq_zero {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (hkN : k < 2 * N) :
    ∑ j : Fin N, cos ((k : ℝ) * theta N j) = 0 := by
  apply sum_cos_eq_zero hN
  intro hdiv
  have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (m := (k : ℤ)) (n := (2 * N : ℤ))
    (by positivity) (by exact_mod_cast hkN) hdiv
  have : k = 0 := by exact_mod_cast hz
  omega

lemma sum_cos_self {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    ∑ j : Fin N, cos ((k : ℝ) * theta N j) * cos ((k : ℝ) * theta N j) =
      if k = 0 then (N : ℝ) else (N : ℝ) / 2 := by
  by_cases hk0 : k = 0
  · subst k
    simp
  · simp only [hk0, ↓reduceIte]
    have htwo : 0 < 2 * k := by omega
    have htwoN : 2 * k < 2 * N := by omega
    have hsum := sum_cos_nat_eq_zero hN htwo htwoN
    have hpoint (j : Fin N) :
        cos ((k : ℝ) * theta N j) * cos ((k : ℝ) * theta N j) =
          (cos (((2 * k : ℕ) : ℝ) * theta N j) + 1) / 2 := by
      rw [show (((2 * k : ℕ) : ℝ) * theta N j) =
        (k : ℝ) * theta N j + (k : ℝ) * theta N j by push_cast; ring]
      rw [Real.cos_add]
      nlinarith [Real.sin_sq_add_cos_sq ((k : ℝ) * theta N j)]
    simp_rw [hpoint, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsum]
    simp

lemma sum_cos_mul_cos_eq_zero {N k l : ℕ} (hN : 0 < N) (hk : k < N) (hl : l < N)
    (hkl : k ≠ l) :
    ∑ j : Fin N, cos ((k : ℝ) * theta N j) * cos ((l : ℝ) * theta N j) = 0 := by
  have haddpos : 0 < k + l := by omega
  have haddN : k + l < 2 * N := by omega
  have hadd := sum_cos_nat_eq_zero hN haddpos haddN
  have hsubne : (k : ℤ) - (l : ℤ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hkl)
  have habs : ((k : ℤ) - (l : ℤ)).natAbs < 2 * N := by omega
  have hsub := sum_cos_eq_zero (N := N) (k := (k : ℤ) - (l : ℤ)) hN
    (not_dvd_of_natAbs_lt hsubne habs)
  have hsub' : ∑ j : Fin N, cos (((k : ℝ) - (l : ℝ)) * theta N j) = 0 := by
    simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using hsub
  have hpoint (j : Fin N) :
      cos ((k : ℝ) * theta N j) * cos ((l : ℝ) * theta N j) =
        (cos (((k + l : ℕ) : ℝ) * theta N j) +
          cos (((k : ℝ) - (l : ℝ)) * theta N j)) / 2 := by
    rw [show (((k + l : ℕ) : ℝ) * theta N j) =
      (k : ℝ) * theta N j + (l : ℝ) * theta N j by push_cast; ring]
    rw [show ((k : ℝ) - (l : ℝ)) * theta N j =
      (k : ℝ) * theta N j - (l : ℝ) * theta N j by ring]
    rw [Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hpoint, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [hadd, hsub']
  norm_num

/-- A real cosine polynomial with coefficients indexed by `Fin N`. -/
noncomputable def cosPoly (N : ℕ) (c : Fin N → ℝ) (w : ℝ) : ℝ :=
  ∑ k : Fin N, c k * cos ((k.val : ℝ) * w)

lemma sum_cosPoly_mul_cos {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) (l : Fin N) :
    ∑ j : Fin N, cosPoly N c (theta N j) * cos ((l.val : ℝ) * theta N j) =
      (if l.val = 0 then (N : ℝ) else (N : ℝ) / 2) * c l := by
  simp only [cosPoly, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single l]
  · simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_cos_self hN l.isLt]
    ring
  · intro k hk hkl
    have hne : k.val ≠ l.val := by
      intro h
      apply hkl
      exact Fin.ext h
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_cos_mul_cos_eq_zero hN k.isLt l.isLt hne, mul_zero]
  · intro h
    simp at h

lemma abs_sum_cosPoly_mul_cos_le {N : ℕ} (c : Fin N → ℝ) (l : Fin N) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ j : Fin N, |cosPoly N c (theta N j)| ≤ M) :
    |∑ j : Fin N, cosPoly N c (theta N j) * cos ((l.val : ℝ) * theta N j)| ≤
      (N : ℝ) * M := by
  calc
    _ ≤ ∑ j : Fin N, |cosPoly N c (theta N j) * cos ((l.val : ℝ) * theta N j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, M := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      calc
        |cosPoly N c (theta N j)| * |cos ((l.val : ℝ) * theta N j)| ≤ M * 1 :=
          mul_le_mul (hbound j) (Real.abs_cos_le_one _) (abs_nonneg _) hM
        _ = M := mul_one _
    _ = (N : ℝ) * M := by simp [mul_comm]

lemma abs_coeff_le_two_mul {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) (l : Fin N)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ j : Fin N, |cosPoly N c (theta N j)| ≤ M) :
    |c l| ≤ 2 * M := by
  have hrec := sum_cosPoly_mul_cos hN c l
  have hsum := abs_sum_cosPoly_mul_cos_le c l hM hbound
  rw [hrec] at hsum
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfactorpos : 0 < if l.val = 0 then (N : ℝ) else (N : ℝ) / 2 := by
    split_ifs with hl
    · exact hNpos
    · positivity
  have hfactor : (N : ℝ) / 2 ≤ if l.val = 0 then (N : ℝ) else (N : ℝ) / 2 := by
    split_ifs with hl
    · linarith [show 0 ≤ (N : ℝ) by positivity]
    · exact le_rfl
  rw [abs_mul, abs_of_pos hfactorpos] at hsum
  have hlower := mul_le_mul_of_nonneg_right hfactor (abs_nonneg (c l))
  have hchain : (N : ℝ) / 2 * |c l| ≤ (N : ℝ) * M := hlower.trans hsum
  have hhalf : |c l| / 2 ≤ M := by
    have hproduct : (N : ℝ) * (|c l| / 2) ≤ (N : ℝ) * M := by
      calc
        (N : ℝ) * (|c l| / 2) = (N : ℝ) / 2 * |c l| := by ring
        _ ≤ (N : ℝ) * M := hchain
    exact le_of_mul_le_mul_left hproduct hNpos
  linarith

lemma sum_abs_coeff_le_two_mul {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ j : Fin N, |cosPoly N c (theta N j)| ≤ M) :
    (∑ k : Fin N, |c k|) ≤ 2 * (N : ℝ) * M := by
  calc
    (∑ k : Fin N, |c k|) ≤ ∑ _k : Fin N, 2 * M := by
      apply Finset.sum_le_sum
      intro k hk
      exact abs_coeff_le_two_mul hN c k hM hbound
    _ = 2 * (N : ℝ) * M := by simp [mul_assoc]; ring

lemma abs_cosPoly_le_sum_abs (N : ℕ) (c : Fin N → ℝ) (w : ℝ) :
    |cosPoly N c w| ≤ ∑ k : Fin N, |c k| := by
  simp only [cosPoly]
  calc
    |∑ k : Fin N, c k * cos ((k.val : ℝ) * w)| ≤
        ∑ k : Fin N, |c k * cos ((k.val : ℝ) * w)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin N, |c k| * |cos ((k.val : ℝ) * w)| := by simp only [abs_mul]
    _ ≤ ∑ k : Fin N, |c k| * 1 := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = ∑ k : Fin N, |c k| := by simp

lemma sum_cosPoly_sq {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) :
    ∑ j : Fin N, (cosPoly N c (theta N j)) ^ 2 =
      ∑ l : Fin N, (if l.val = 0 then (N : ℝ) else (N : ℝ) / 2) * (c l) ^ 2 := by
  let y : Fin N → ℝ := fun j => cosPoly N c (theta N j)
  change ∑ j : Fin N, (y j) ^ 2 = _
  calc
    ∑ j : Fin N, (y j) ^ 2 = ∑ j : Fin N, y j * cosPoly N c (theta N j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_two]
    _ = ∑ j : Fin N, ∑ l : Fin N, y j * (c l * cos ((l.val : ℝ) * theta N j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [cosPoly, Finset.mul_sum]
    _ = ∑ l : Fin N, ∑ j : Fin N, c l * (y j * cos ((l.val : ℝ) * theta N j)) := by
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ l : Fin N, c l * ((if l.val = 0 then (N : ℝ) else (N : ℝ) / 2) * c l) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Finset.mul_sum]
      simp only [y]
      rw [sum_cosPoly_mul_cos hN c l]
    _ = ∑ l : Fin N, (if l.val = 0 then (N : ℝ) else (N : ℝ) / 2) * (c l) ^ 2 := by
      apply Finset.sum_congr rfl
      intro l hl
      ring

lemma coefficient_energy_le_node_energy {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) :
    (N : ℝ) / 2 * (∑ l : Fin N, (c l) ^ 2) ≤
      ∑ j : Fin N, (cosPoly N c (theta N j)) ^ 2 := by
  rw [sum_cosPoly_sq hN c]
  calc
    (N : ℝ) / 2 * (∑ l : Fin N, (c l) ^ 2) =
        ∑ l : Fin N, ((N : ℝ) / 2 * (c l) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ ∑ l : Fin N, (if l.val = 0 then (N : ℝ) else (N : ℝ) / 2) * (c l) ^ 2 := by
      apply Finset.sum_le_sum
      intro l hl
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg (c l))
      split_ifs with hzero
      · have hnonneg : 0 ≤ (N : ℝ) := by positivity
        linarith
      · exact le_rfl

lemma theta_mem_Icc {N j : ℕ} (hN : 0 < N) (hj : j < N) :
    theta N j ∈ Set.Icc 0 π := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hden : 0 < 2 * (N : ℝ) := by positivity
  have hjreal : (j : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hj)
  constructor
  · dsimp [theta]
    positivity
  · calc
      theta N j = ((2 * (j : ℝ) + 1) / (2 * (N : ℝ))) * π := rfl
      _ ≤ 1 * π := by
        apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
        apply (div_le_one hden).mpr
        linarith
      _ = π := one_mul π

lemma sum_abs_coeff_le_two_mul_of_Icc {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ w ∈ Set.Icc 0 π, |cosPoly N c w| ≤ M) :
    (∑ k : Fin N, |c k|) ≤ 2 * (N : ℝ) * M :=
  sum_abs_coeff_le_two_mul hN c hM fun j => hbound _ (theta_mem_Icc hN j.isLt)

lemma sum_abs_coeff_le_two_mul_of_forall {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ w, |cosPoly N c w| ≤ M) :
    (∑ k : Fin N, |c k|) ≤ 2 * (N : ℝ) * M :=
  sum_abs_coeff_le_two_mul hN c hM fun _j => hbound _

lemma cosPoly_succ_eq_sum (n : ℕ) (c : Fin (n + 1) → ℝ) (w : ℝ) :
    cosPoly (n + 1) c w = ∑ k : Fin (n + 1), c k * cos ((k.val : ℝ) * w) := rfl

lemma sum_abs_coeff_le_two_mul_succ {n : ℕ} (c : Fin (n + 1) → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ j : Fin (n + 1), |cosPoly (n + 1) c (theta (n + 1) j)| ≤ M) :
    (∑ k : Fin (n + 1), |c k|) ≤ 2 * (n + 1 : ℝ) * M := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (sum_abs_coeff_le_two_mul (N := n + 1) (Nat.succ_pos n) c hM hbound)

lemma quantErr_le_of_node_bound {s : ℝ} {n B : ℕ} (c : Fin (n + 1) → ℝ)
    {M : ℝ} (hfactor : 0 ≤ (1 / ((2 ^ B - 1 : ℕ) : ℝ)) * gainNorm s) (hM : 0 ≤ M)
    (hbound : ∀ j : Fin (n + 1), |cosPoly (n + 1) c (theta (n + 1) j)| ≤ M) :
    (1 / ((2 ^ B - 1 : ℕ) : ℝ)) * gainNorm s * (∑ k : Fin (n + 1), |c k|) ≤
      (1 / ((2 ^ B - 1 : ℕ) : ℝ)) * gainNorm s * (2 * (n + 1 : ℝ) * M) :=
  mul_le_mul_of_nonneg_left (sum_abs_coeff_le_two_mul_succ c hM hbound) hfactor

end CD005Discrete
