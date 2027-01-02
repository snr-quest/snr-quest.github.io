import CondenserJump
import CondenserPotential
import SqrtComplex
import SqrtBoundary
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma sqrt_mul_self' {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z * Complex.sqrt z = z := by
  rw [sqrt_eq_exp hz, ← Complex.exp_add]
  have h2 : Complex.log z / 2 + Complex.log z / 2 = Complex.log z := by ring
  rw [h2, Complex.exp_log hz]

lemma sqrt_ne_zero' {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro hs
  have hsq := sqrt_mul_self' hz
  rw [hs, zero_mul] at hsq
  exact hz hsq.symm

lemma sqrt_mul_self_arg (z : ℂ) : Complex.sqrt z * Complex.sqrt z = z := by
  by_cases hz : z = 0
  · subst z; simp
  · exact sqrt_mul_self' hz

lemma re_nonneg_sqrt_arg (z : ℂ) : 0 ≤ (‖z‖ + z.re) / 2 := by
  apply div_nonneg _ (by norm_num)
  have h1 := Complex.re_le_norm z
  have h2 := Complex.re_le_norm (-z)
  rw [Complex.neg_re, norm_neg] at h2
  linarith

lemma re_nonneg_sqrt_arg' (z : ℂ) : 0 ≤ (‖z‖ - z.re) / 2 := by
  apply div_nonneg _ (by norm_num)
  have h1 := Complex.re_le_norm z
  have h2 := Complex.re_le_norm (-z)
  rw [Complex.neg_re, norm_neg] at h2
  linarith

lemma sqrt_norm_sq (z : ℂ) : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by
  set A : ℝ := Real.sqrt ((‖z‖ + z.re) / 2)
  set B : ℝ := Real.sqrt ((‖z‖ - z.re) / 2)
  have hA : A ^ 2 = (‖z‖ + z.re) / 2 := Real.sq_sqrt (re_nonneg_sqrt_arg z)
  have hB : B ^ 2 = (‖z‖ - z.re) / 2 := Real.sq_sqrt (re_nonneg_sqrt_arg' z)
  set s : ℂ := if 0 ≤ z.im then (1 : ℂ) else -1
  have hs : Complex.sqrt z = (A : ℂ) + s * (B : ℂ) * Complex.I := by
    dsimp [s, A, B]
    rw [Complex.sqrt_eq_real_add_ite]
  rw [hs, Complex.sq_norm, Complex.normSq_apply]
  have hsre : s.re = if 0 ≤ z.im then 1 else -1 := by
    dsimp [s]; split_ifs <;> simp
  have hsim : s.im = 0 := by
    dsimp [s]; split_ifs <;> simp
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    hsre, hsim, mul_zero, sub_zero, zero_add, add_zero, mul_one]
  split_ifs <;> norm_num at * <;> nlinarith [hA, hB]

lemma norm_sqrt (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  have h := sqrt_norm_sq z
  have hnn : 0 ≤ ‖Complex.sqrt z‖ := norm_nonneg _
  calc
    ‖Complex.sqrt z‖ = Real.sqrt (‖Complex.sqrt z‖ ^ 2) := (Real.sqrt_sq hnn).symm
    _ = Real.sqrt ‖z‖ := by rw [h]

lemma sqrt_re_eq (z : ℂ) :
    (Complex.sqrt z).re = Real.sqrt ((‖z‖ + z.re) / 2) := by
  rw [Complex.sqrt_eq_real_add_ite]
  by_cases h : 0 ≤ z.im <;> simp [h, Complex.add_re, Complex.mul_re]

lemma sqrt_im_eq (z : ℂ) :
    (Complex.sqrt z).im = (if 0 ≤ z.im then (1 : ℝ) else -1) *
      Real.sqrt ((‖z‖ - z.re) / 2) := by
  rw [Complex.sqrt_eq_real_add_ite]
  by_cases h : 0 ≤ z.im <;> simp [h, Complex.add_im, Complex.mul_im]

lemma sqrt_re_nonneg (z : ℂ) : 0 ≤ (Complex.sqrt z).re := by
  rw [sqrt_re_eq]
  exact Real.sqrt_nonneg _

lemma sqrt_re_pos_of_not_real_nonpos {z : ℂ}
    (h : ¬ (z.im = 0 ∧ z.re ≤ 0)) : 0 < (Complex.sqrt z).re := by
  rcases lt_or_eq_of_le (sqrt_re_nonneg z) with hlt | heq
  · exact hlt
  · exfalso
    apply h
    have hrad : (‖z‖ + z.re) / 2 = 0 := by
      have h0 : Real.sqrt ((‖z‖ + z.re) / 2) = 0 := by
        rw [← sqrt_re_eq]; exact heq.symm
      have hsq := Real.sq_sqrt (re_nonneg_sqrt_arg z)
      rw [h0] at hsq
      linarith
    have hnorm : ‖z‖ + z.re = 0 := by linarith
    have hnorm' : ‖z‖ = -z.re := by linarith
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 := by rw [hnorm']; ring
    have hnsq : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_apply]; ring
    have hsq2 : ‖z‖ ^ 2 = Complex.normSq z := Complex.sq_norm z
    have himsq : z.im ^ 2 = 0 := by nlinarith
    have him : z.im = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp himsq
    have hre : z.re ≤ 0 := by
      have := norm_nonneg z
      linarith
    exact ⟨him, hre⟩

lemma neg_sqrt_re_neg {z : ℂ} (h : ¬ (z.im = 0 ∧ z.re ≤ 0)) :
    (- Complex.sqrt z).re < 0 := by
  have := sqrt_re_pos_of_not_real_nonpos h
  simpa using neg_lt_zero.mpr this

lemma sq_eq_of_sq_eq_of_re_neg {P Q : ℂ} (hP : P.re < 0) (hQ : Q.re < 0)
    (hsq : P * P = Q * Q) : P = Q := by
  have hfac : (P - Q) * (P + Q) = 0 := by
    calc (P - Q) * (P + Q) = P * P - Q * Q := by ring
      _ = 0 := by rw [hsq]; ring
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hneg : P = -Q := eq_neg_of_add_eq_zero_left h2
    have : P.re = -Q.re := by rw [hneg]; simp
    linarith

/-- Product of two principal square roots of numbers in the open left half-plane
with the same imaginary part is the negative of the principal square root of
their product. -/
lemma sqrt_mul_sqrt_eq_neg_sqrt {a b : ℂ} (ha : a.re < 0) (hb : b.re < 0)
    (him : a.im = b.im) :
    Complex.sqrt a * Complex.sqrt b = - Complex.sqrt (a * b) := by
  have hane : a ≠ 0 := by intro h; rw [h] at ha; simp at ha
  have hbne : b ≠ 0 := by intro h; rw [h] at hb; simp at hb
  have habne : a * b ≠ 0 := mul_ne_zero hane hbne
  -- Explicit real/imaginary decomposition from `Complex.sqrt_eq_real_add_ite`.
  let A : ℝ := Real.sqrt ((‖a‖ + a.re) / 2)
  let B : ℝ := Real.sqrt ((‖a‖ - a.re) / 2)
  let C : ℝ := Real.sqrt ((‖b‖ + b.re) / 2)
  let D : ℝ := Real.sqrt ((‖b‖ - b.re) / 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 < B := by
    apply Real.sqrt_pos.mpr
    have h1 := Complex.re_le_norm (-a)
    rw [Complex.neg_re, norm_neg] at h1
    have : 0 < ‖a‖ - a.re := by linarith
    linarith
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hD0 : 0 < D := by
    apply Real.sqrt_pos.mpr
    have h1 := Complex.re_le_norm (-b)
    rw [Complex.neg_re, norm_neg] at h1
    have : 0 < ‖b‖ - b.re := by linarith
    linarith
  have hA2 : A ^ 2 = (‖a‖ + a.re) / 2 := Real.sq_sqrt (re_nonneg_sqrt_arg a)
  have hB2 : B ^ 2 = (‖a‖ - a.re) / 2 := Real.sq_sqrt (re_nonneg_sqrt_arg' a)
  have hC2 : C ^ 2 = (‖b‖ + b.re) / 2 := Real.sq_sqrt (re_nonneg_sqrt_arg b)
  have hD2 : D ^ 2 = (‖b‖ - b.re) / 2 := Real.sq_sqrt (re_nonneg_sqrt_arg' b)
  have hAB : A < B := by
    have hsq : A ^ 2 < B ^ 2 := by rw [hA2, hB2]; linarith
    nlinarith [hA0, hB0]
  have hCD : C < D := by
    have hsq : C ^ 2 < D ^ 2 := by rw [hC2, hD2]; linarith
    nlinarith [hC0, hD0]
  let s : ℂ := if 0 ≤ a.im then (1 : ℂ) else -1
  have hsa : Complex.sqrt a = (A : ℂ) + s * (B : ℂ) * Complex.I := by
    dsimp [s, A, B]
    rw [Complex.sqrt_eq_real_add_ite]
  have hsb : Complex.sqrt b = (C : ℂ) + s * (D : ℂ) * Complex.I := by
    dsimp [s, C, D]
    rw [Complex.sqrt_eq_real_add_ite]
    by_cases h : 0 ≤ a.im
    · have hb : 0 ≤ b.im := by rw [← him]; exact h
      simp [h, hb]
    · have hb : ¬ 0 ≤ b.im := by intro h'; exact h (by rw [him]; exact h')
      simp [h, hb]
  have hsre : s.re = if 0 ≤ a.im then 1 else -1 := by
    dsimp [s]; split_ifs <;> simp
  have hsim0 : s.im = 0 := by
    dsimp [s]; split_ifs <;> simp
  have hprod_re : (Complex.sqrt a * Complex.sqrt b).re < 0 := by
    rw [hsa, hsb]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, hsre, hsim0,
      mul_zero, sub_zero, zero_add, add_zero, mul_one]
    split_ifs
    · norm_num; nlinarith [hA0, hB0, hC0, hD0, hAB, hCD]
    · norm_num; nlinarith [hA0, hB0, hC0, hD0, hAB, hCD]
  have hsqrt_neg : (- Complex.sqrt (a * b)).re < 0 := by
    apply neg_sqrt_re_neg
    rintro ⟨him0, hre0⟩
    have hin : (a * b).im = a.im * (a.re + b.re) := by
      rw [Complex.mul_im, ← him]; ring
    have hsum : a.re + b.re < 0 := by linarith
    have hprod0 : a.im * (a.re + b.re) = 0 := by
      rw [← hin]; exact him0
    have hy : a.im = 0 := by
      rcases mul_eq_zero.mp hprod0 with h | h
      · exact h
      · linarith
    have hreab : (a * b).re = a.re * b.re := by
      rw [Complex.mul_re, hy]; ring
    have hpos : 0 < a.re * b.re := mul_pos_of_neg_of_neg ha hb
    linarith
  have hP2 : (Complex.sqrt a * Complex.sqrt b) * (Complex.sqrt a * Complex.sqrt b) = a * b := by
    calc (Complex.sqrt a * Complex.sqrt b) * (Complex.sqrt a * Complex.sqrt b)
        = (Complex.sqrt a * Complex.sqrt a) * (Complex.sqrt b * Complex.sqrt b) := by ring
      _ = a * b := by rw [sqrt_mul_self_arg, sqrt_mul_self_arg]
  have hQ2 : (- Complex.sqrt (a * b)) * (- Complex.sqrt (a * b)) = a * b := by
    rw [neg_mul_neg, sqrt_mul_self_arg]
  exact sq_eq_of_sq_eq_of_re_neg hprod_re hsqrt_neg (hP2.trans hQ2.symm)

/-- Conjugation commutes with the principal square root away from the real axis. -/
lemma sqrt_conj_of_im_ne {z : ℂ} (hz : z.im ≠ 0) :
    Complex.sqrt ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Complex.sqrt z) := by
  have hnorm : ‖(starRingEnd ℂ) z‖ = ‖z‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    simp [Complex.normSq_apply]
  have hre : ((starRingEnd ℂ) z).re = z.re := by simp
  have him : ((starRingEnd ℂ) z).im = -z.im := by simp
  apply Complex.ext
  · rw [Complex.conj_re, sqrt_re_eq, sqrt_re_eq, hnorm, hre]
  · rw [Complex.conj_im, sqrt_im_eq, sqrt_im_eq, hnorm, hre, him]
    have hsign : (if 0 ≤ -z.im then (1 : ℝ) else -1) =
        -(if 0 ≤ z.im then (1 : ℝ) else -1) := by
      by_cases h : 0 ≤ z.im
      · have hneg : ¬ 0 ≤ -z.im := by
          intro h'
          exact hz (by linarith)
        simp [h, hneg]
      · have hpos : 0 ≤ -z.im := by linarith
        have : z.im < 0 := lt_of_not_ge h
        simp [h, hpos]
    rw [hsign]
    ring

end CD005Cauchy
