import ResearchTree
import Quadrature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Scalar

/-! ## Elementary Taylor enclosures for `sin`, `cos` and `arctan` -/

lemma iteratedDeriv_sin_cos_bound (n : ℕ) (x : ℝ) :
    |iteratedDeriv n Real.sin x| ≤ 1 ∧ |iteratedDeriv n Real.cos x| ≤ 1 := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ⟨Real.abs_sin_le_one x, Real.abs_cos_le_one x⟩
  | succ n ih =>
    rw [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos]
    exact ⟨ih.2, by simpa using ih.1⟩

lemma iteratedDerivWithin_sin_Icc (n : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ)
    (hy : y ∈ Set.Icc 0 x) :
    iteratedDerivWithin n Real.sin (Set.Icc 0 x) y = iteratedDeriv n Real.sin y :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx)
    (Real.contDiff_sin (n := (n : ℕ∞))).contDiffAt hy

lemma iteratedDerivWithin_sin_Icc_zero (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDerivWithin n Real.sin (Set.Icc 0 x) 0 = iteratedDeriv n Real.sin 0 :=
  iteratedDerivWithin_sin_Icc n hx 0 ⟨le_rfl, hx.le⟩

lemma taylorWithinEval_sin_eq_sum (n : ℕ) {x : ℝ} (hx : 0 < x) :
    taylorWithinEval Real.sin (2 * n) (Set.Icc 0 x) 0 x =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  induction n with
  | zero =>
    simp [taylor_within_zero_eval, Real.sin_zero]
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
    rw [h2, taylorWithinEval_succ, taylorWithinEval_succ, ih]
    have hodd : iteratedDerivWithin (2 * n + 1) Real.sin (Set.Icc 0 x) 0 = (-1 : ℝ) ^ n := by
      rw [iteratedDerivWithin_sin_Icc_zero (2 * n + 1) hx,
        show 2 * n + 1 = 2 * n + 1 from rfl, Real.iteratedDeriv_odd_sin]
      simp [Real.cos_zero]
    have heven : iteratedDerivWithin (2 * n + 2) Real.sin (Set.Icc 0 x) 0 = 0 := by
      rw [iteratedDerivWithin_sin_Icc_zero (2 * n + 2) hx,
        show 2 * n + 2 = 2 * (n + 1) from by ring, Real.iteratedDeriv_even_sin]
      simp [Real.sin_zero]
    rw [hodd, heven]
    simp only [smul_eq_mul, mul_zero, sub_zero]
    rw [Finset.sum_range_succ]
    have hcoef : ((↑(2 * n) + 1) * ↑(2 * n).factorial : ℝ)⁻¹ * x ^ (2 * n + 1) * (-1) ^ n =
        (-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [hcoef]
    ring

lemma sin_taylor_bound (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |Real.sin x - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)|
      ≤ x ^ (2 * n + 1) / ((2 * n).factorial : ℝ) := by
  have hxmem : x ∈ Set.Icc (0 : ℝ) x := ⟨hx.le, le_rfl⟩
  have hf : ContDiffOn ℝ ((2 * n : ℕ) + 1) Real.sin (Set.Icc 0 x) := by
    have h := (Real.contDiff_sin (n := ((2 * n : ℕ) + 1 : ℕ∞))).contDiffOn (s := Set.Icc 0 x)
    simpa using h
  have hC : ∀ y ∈ Set.Icc 0 x,
      ‖iteratedDerivWithin ((2 * n) + 1) Real.sin (Set.Icc 0 x) y‖ ≤ 1 := by
    intro y hy
    rw [Real.norm_eq_abs, iteratedDerivWithin_sin_Icc (2 * n + 1) hx y hy]
    exact (iteratedDeriv_sin_cos_bound (2 * n + 1) y).1
  have hb := taylor_mean_remainder_bound (f := Real.sin) (a := 0) (b := x) (C := 1) (x := x)
    (n := 2 * n) hf hxmem hC
  rw [Real.norm_eq_abs] at hb
  rw [taylorWithinEval_sin_eq_sum n hx] at hb
  simpa using hb

lemma iteratedDerivWithin_cos_Icc (n : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ)
    (hy : y ∈ Set.Icc 0 x) :
    iteratedDerivWithin n Real.cos (Set.Icc 0 x) y = iteratedDeriv n Real.cos y :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx)
    (Real.contDiff_cos (n := (n : ℕ∞))).contDiffAt hy

lemma taylorWithinEval_cos_eq_sum (n : ℕ) {x : ℝ} (hx : 0 < x) :
    taylorWithinEval Real.cos (2 * n + 1) (Set.Icc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  induction n with
  | zero =>
    rw [show (2 * 0 + 1) = 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
    have h0 : iteratedDerivWithin 1 Real.cos (Set.Icc 0 x) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx)
        (Real.contDiff_cos (n := (1 : ℕ∞))).contDiffAt ⟨le_rfl, hx.le⟩]
      rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, Real.iteratedDeriv_odd_cos]
      simp [Real.sin_zero]
    rw [h0]
    simp [Real.cos_zero]
  | succ n ih =>
    have h2 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by ring
    rw [h2, taylorWithinEval_succ, taylorWithinEval_succ, ih]
    have hodd : iteratedDerivWithin (2 * n + 3) Real.cos (Set.Icc 0 x) 0 = 0 := by
      rw [iteratedDerivWithin_cos_Icc (2 * n + 3) hx 0 ⟨le_rfl, hx.le⟩,
        show 2 * n + 3 = 2 * (n + 1) + 1 from by ring, Real.iteratedDeriv_odd_cos]
      simp [Real.sin_zero]
    have heven : iteratedDerivWithin (2 * n + 2) Real.cos (Set.Icc 0 x) 0 = (-1 : ℝ) ^ (n + 1) := by
      rw [iteratedDerivWithin_cos_Icc (2 * n + 2) hx 0 ⟨le_rfl, hx.le⟩,
        show 2 * n + 2 = 2 * (n + 1) from by ring, Real.iteratedDeriv_even_cos]
      simp [Real.cos_zero]
    rw [hodd, heven]
    simp only [smul_eq_mul, mul_zero, sub_zero, add_zero]
    have hcoef : ((↑(2 * n + 1) + 1) * ↑(2 * n + 1).factorial : ℝ)⁻¹ * x ^ (2 * n + 2) * (-1) ^ (n + 1) =
        (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
      have hfac : ((2 * (n + 1)).factorial : ℝ) =
          (↑(2 * n + 1) + 1) * ↑(2 * n + 1).factorial := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 from by ring, Nat.factorial_succ]
        push_cast
        ring
      have hm : 2 * n + 2 = 2 * (n + 1) := by ring
      rw [hfac, hm]
      field_simp
    rw [hcoef]
    rw [Finset.sum_range_succ (fun k => (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) (n + 1)]

lemma cos_taylor_bound (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |Real.cos x - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)|
      ≤ x ^ (2 * n + 2) / ((2 * n + 1).factorial : ℝ) := by
  have hxmem : x ∈ Set.Icc (0 : ℝ) x := ⟨hx.le, le_rfl⟩
  have hf : ContDiffOn ℝ ((2 * n + 1 : ℕ) + 1) Real.cos (Set.Icc 0 x) := by
    have h := (Real.contDiff_cos (n := ((2 * n + 1 : ℕ) + 1 : ℕ∞))).contDiffOn (s := Set.Icc 0 x)
    simpa using h
  have hC : ∀ y ∈ Set.Icc 0 x,
      ‖iteratedDerivWithin ((2 * n + 1) + 1) Real.cos (Set.Icc 0 x) y‖ ≤ 1 := by
    intro y hy
    rw [Real.norm_eq_abs, iteratedDerivWithin_cos_Icc (2 * n + 2) hx y hy]
    exact (iteratedDeriv_sin_cos_bound (2 * n + 2) y).2
  have hb := taylor_mean_remainder_bound (f := Real.cos) (a := 0) (b := x) (C := 1) (x := x)
    (n := 2 * n + 1) hf hxmem hC
  rw [Real.norm_eq_abs] at hb
  rw [taylorWithinEval_cos_eq_sum n hx] at hb
  simpa using hb

/-! ## Arctan series bound and rational enclosures of `π` -/

lemma geom_sum_one_add_sq (n : ℕ) (t : ℝ) :
    (1 + t ^ 2) * (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k)) =
      1 - (-1) ^ n * t ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : (-1 : ℝ) ^ (n + 1) = -((-1) ^ n) := by rw [pow_succ]; ring
    have h2 : t ^ (2 * (n + 1)) = t ^ (2 * n) * t ^ 2 := by
      rw [show 2 * (n + 1) = 2 * n + 2 from by ring, pow_add]
    rw [h1, h2]
    ring

lemma one_div_one_add_sq_eq_sum (n : ℕ) (t : ℝ) :
    1 / (1 + t ^ 2) =
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k)) + (-1) ^ n * t ^ (2 * n) / (1 + t ^ 2) := by
  have hpos : 1 + t ^ 2 ≠ 0 := by positivity
  have h := geom_sum_one_add_sq n t
  have h1 : (1 : ℝ) = (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k)) * (1 + t ^ 2) +
      (-1) ^ n * t ^ (2 * n) := by
    rw [mul_comm]; linarith [h]
  calc 1 / (1 + t ^ 2)
      = ((∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k)) * (1 + t ^ 2) +
          (-1) ^ n * t ^ (2 * n)) / (1 + t ^ 2) := by rw [← h1]
    _ = (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k)) + (-1) ^ n * t ^ (2 * n) / (1 + t ^ 2) := by
        field_simp

lemma hasDerivAt_arctan_partial_sum (n : ℕ) (y : ℝ) :
    HasDerivAt (fun z => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * z ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * y ^ (2 * k)) y := by
  have h : ∀ k ∈ Finset.range n,
      HasDerivAt (fun z : ℝ => (-1 : ℝ) ^ k * z ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        ((-1 : ℝ) ^ k * y ^ (2 * k)) y := by
    intro k hk
    have hc : HasDerivAt (fun z : ℝ => ((-1 : ℝ) ^ k / (2 * k + 1 : ℝ)) * z ^ (2 * k + 1))
        (((-1 : ℝ) ^ k / (2 * k + 1 : ℝ)) * ((2 * k + 1 : ℕ) * y ^ ((2 * k + 1) - 1))) y :=
      (hasDerivAt_pow (2 * k + 1) y).const_mul ((-1 : ℝ) ^ k / (2 * k + 1 : ℝ))
    convert hc using 1
    · funext z; ring
    · rw [show (2 * k + 1) - 1 = 2 * k from by omega]
      push_cast
      field_simp
  simpa using HasDerivAt.fun_sum h

lemma arctan_partial_sum_deriv (n : ℕ) (y : ℝ) :
    HasDerivAt (fun z => Real.arctan z -
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * z ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      ((-1 : ℝ) ^ n * y ^ (2 * n) / (1 + y ^ 2)) y := by
  have h1 : HasDerivAt Real.arctan (1 / (1 + y ^ 2)) y := Real.hasDerivAt_arctan y
  have h2 := hasDerivAt_arctan_partial_sum n y
  have h3 := h1.sub h2
  convert h3 using 1
  have h := one_div_one_add_sq_eq_sum n y
  linarith [h]

lemma arctan_series_bound (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) :
    |Real.arctan x - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)|
      ≤ x ^ (2 * n + 1) / (2 * n + 1 : ℝ) := by
  set F : ℝ → ℝ := fun z => Real.arctan z -
    ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * z ^ (2 * k + 1) / (2 * k + 1 : ℝ) with hF
  have hderiv : ∀ y : ℝ, HasDerivAt F ((-1 : ℝ) ^ n * y ^ (2 * n) / (1 + y ^ 2)) y :=
    fun y => arctan_partial_sum_deriv n y
  have hcont : ContinuousOn (fun t : ℝ => (-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2))
      (Set.uIcc 0 x) := by
    have h1 : Continuous (fun t : ℝ => (-1 : ℝ) ^ n * t ^ (2 * n)) := by fun_prop
    have h2 : Continuous (fun t : ℝ => (1 : ℝ) + t ^ 2) := by fun_prop
    exact (h1.div h2 (fun t => by positivity)).continuousOn
  have hd : deriv F = fun t : ℝ => (-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2) := by
    funext y; exact (hderiv y).deriv
  have hFx : F x = ∫ t in (0:ℝ)..x, (-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2) := by
    rw [intervalIntegral.integral_deriv_eq_sub' F hd
      (fun y _ => (hderiv y).differentiableAt) hcont]
    simp [hF, Real.arctan_zero]
  rw [show Real.arctan x - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)
      = F x from rfl, hFx]
  have habs : |∫ t in (0:ℝ)..x, (-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)| ≤
      ∫ t in (0:ℝ)..x, |(-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)| :=
    intervalIntegral.abs_integral_le_integral_abs hx0
  refine le_trans habs ?_
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) x, |(-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)| ≤ t ^ (2 * n) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have habsval : |(-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)| = t ^ (2 * n) / (1 + t ^ 2) := by
      have h1 : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
      have h2 : |t ^ (2 * n)| = t ^ (2 * n) := abs_of_nonneg (pow_nonneg ht0 _)
      have h3 : |1 + t ^ 2| = 1 + t ^ 2 := abs_of_nonneg (by positivity)
      rw [abs_div, abs_mul, h1, h2, h3, one_mul]
    rw [habsval]
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith [pow_nonneg ht0 (2 * n)]
  have hint_abs : IntervalIntegrable
      (fun t : ℝ => |(-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)|) volume 0 x := by
    have h1 : Continuous (fun t : ℝ => (-1 : ℝ) ^ n * t ^ (2 * n)) := by fun_prop
    have h2 : Continuous (fun t : ℝ => (1 : ℝ) + t ^ 2) := by fun_prop
    have hc : Continuous (fun t : ℝ => |(-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2)|) :=
      (h1.div h2 (fun t => by positivity)).abs
    exact hc.continuousOn.intervalIntegrable_of_Icc (μ := volume) hx0
  have hint_pow : IntervalIntegrable (fun t : ℝ => t ^ (2 * n)) volume 0 x := by
    have hc : Continuous (fun t : ℝ => t ^ (2 * n)) := by fun_prop
    exact hc.continuousOn.intervalIntegrable_of_Icc (μ := volume) hx0
  have hmono := intervalIntegral.integral_mono_on hx0 hint_abs hint_pow hpt
  refine le_trans hmono ?_
  have hcalc := integral_sub_pow (a := (0:ℝ)) (b := x) (2 * n)
  simp only [sub_zero] at hcalc
  rw [hcalc]
  push_cast
  rfl

/-- Certified 9-digit enclosure of `π`: `3.141592653 < π < 3.141592654`,
obtained from `π = 4 (arctan (1/2) + arctan (1/3))` and the alternating
series bound at `n = 14`. -/
lemma pi_bounds :
    (3141592653 : ℝ) / 1000000000 < π ∧ π < (3141592654 : ℝ) / 1000000000 := by
  have h1 := arctan_series_bound 14 (x := (1/2 : ℝ)) (by norm_num)
  have h2 := arctan_series_bound 14 (x := (1/3 : ℝ)) (by norm_num)
  rw [abs_le] at h1 h2
  have hsum : Real.arctan (1/2) + Real.arctan (1/3) = π / 4 := by
    have hadd := Real.arctan_add (x := (1/2 : ℝ)) (y := (1/3 : ℝ)) (by norm_num)
    have hval : ((1 : ℝ) / 2 + 1 / 3) / (1 - (1 / 2) * (1 / 3)) = 1 := by norm_num
    rw [hval, Real.arctan_one] at hadd
    linarith
  have hs1u : (∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * k + 1) /
      (2 * k + 1 : ℝ)) ≤ (4636476089488 : ℝ) / 10000000000000 := by
    norm_num [Finset.sum_range_succ]
  have hs1l : (4636476089487 : ℝ) / 10000000000000 ≤
      (∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * k + 1) /
      (2 * k + 1 : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have hs2u : (∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k * (1 / 3 : ℝ) ^ (2 * k + 1) /
      (2 * k + 1 : ℝ)) ≤ (3217505543967 : ℝ) / 10000000000000 := by
    norm_num [Finset.sum_range_succ]
  have hs2l : (3217505543966 : ℝ) / 10000000000000 ≤
      (∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k * (1 / 3 : ℝ) ^ (2 * k + 1) /
      (2 * k + 1 : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have he1 : (1 / 2 : ℝ) ^ (2 * 14 + 1) / (2 * 14 + 1 : ℝ) ≤ (65 : ℝ) / 1000000000000 := by
    norm_num
  have he2 : (1 / 3 : ℝ) ^ (2 * 14 + 1) / (2 * 14 + 1 : ℝ) ≤ (1 : ℝ) / 1000000000000 := by
    norm_num
  constructor
  · linarith [h1.1, h2.1, hs1l, hs2l, he1, he2, hsum]
  · linarith [h1.2, h2.2, hs1u, hs2u, he1, he2, hsum]

end CD005Scalar
