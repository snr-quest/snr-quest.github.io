import DsgIntegralBoxes
import WindowBounds
import WindowBoxes
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

lemma abs_dsgIth_le {c s θ : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc1 : -(573 : ℝ) / 10 ≤ c) (hc2 : c ≤ -5) :
    |dsgIth c s θ| ≤ 100000 := by
  have hcneg : c < -1 := by linarith
  have hAcoarse := Abar_window_coarse hs
  have hAlt : Abar s < c := by linarith [hAcoarse.2]
  have hdA := dAbar_window_bounds hs
  have hdApos : 0 < dAbar s := by linarith [hdA.1]
  have hdAle : dAbar s ≤ 2290 := le_of_lt hdA.2
  have hy0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hy1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hcos2 : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
  have hu0 : 0 ≤ -1 - c := by linarith
  have hu1 : -1 - c ≤ 57 := by linarith
  have hD : (2 : ℝ) ≤ c + (-1 - c) * Real.sin θ ^ 2 - Abar s := by
    have h1 : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := mul_nonneg hu0 hy0
    have h2 : c - Abar s > 2 := by linarith [hAcoarse.2, hc1]
    linarith
  have hDpos : 0 < c + (-1 - c) * Real.sin θ ^ 2 - Abar s := by linarith
  have hk : (2 : ℝ) ≤ 2 + (-1 - c) * Real.cos θ ^ 2 := by
    have h1 : 0 ≤ (-1 - c) * Real.cos θ ^ 2 := mul_nonneg hu0 hcos2
    linarith
  have hDk1 : (1 : ℝ) ≤ (c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
      (2 + (-1 - c) * Real.cos θ ^ 2) := by nlinarith
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
      (2 + (-1 - c) * Real.cos θ ^ 2)) := by
    have := Real.sqrt_le_sqrt hDk1
    simpa using this
  have hden2 : (2 : ℝ) ≤ (c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
      Real.sqrt ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2)) := by
    have hDpos2 : 0 < c + (-1 - c) * Real.sin θ ^ 2 - Abar s := hDpos
    nlinarith
  rw [dsgIth_eq_coef c s θ hAlt hcneg]
  have hnonneg : 0 ≤ Real.sin θ ^ 2 * (dAbar s * (-1 - c) /
      ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
        Real.sqrt ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
          (2 + (-1 - c) * Real.cos θ ^ 2)))) := by
    have hnum : 0 ≤ dAbar s * (-1 - c) := mul_nonneg hdApos.le hu0
    have hdenpos : 0 < (c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
        Real.sqrt ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
          (2 + (-1 - c) * Real.cos θ ^ 2)) := by nlinarith
    positivity
  rw [abs_of_nonneg hnonneg]
  have h1 : Real.sin θ ^ 2 * (dAbar s * (-1 - c) /
      ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
        Real.sqrt ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
          (2 + (-1 - c) * Real.cos θ ^ 2))))
      = (Real.sin θ ^ 2 * (dAbar s * (-1 - c))) /
        ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
          Real.sqrt ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
            (2 + (-1 - c) * Real.cos θ ^ 2))) := by ring
  rw [h1]
  have hnumle : Real.sin θ ^ 2 * (dAbar s * (-1 - c)) ≤ 2290 * 57 := by
    have ha : Real.sin θ ^ 2 ≤ 1 := hy1
    have hb : 0 ≤ dAbar s * (-1 - c) := mul_nonneg hdApos.le hu0
    have hc : dAbar s * (-1 - c) ≤ 2290 * 57 := by nlinarith
    nlinarith
  have hnum0 : 0 ≤ Real.sin θ ^ 2 * (dAbar s * (-1 - c)) := by
    have := mul_nonneg hy0 (mul_nonneg hdApos.le hu0); exact this
  have hdenpos : 0 < (c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
      Real.sqrt ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2)) := by nlinarith
  have hdiv := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2290 * 57) hnumle
    (by norm_num : (0 : ℝ) < 2) hden2
  refine le_trans hdiv ?_
  norm_num

lemma abs_dsgJth_le {c s θ : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc1 : -(573 : ℝ) / 10 ≤ c) (hc2 : c ≤ -5) :
    |dsgJth c s θ| ≤ 100000 := by
  have hcneg : c < -1 := by linarith
  have hAcoarse := Abar_window_coarse hs
  have hAlt : Abar s < c := by linarith [hAcoarse.2]
  have hRlow := Rbar_window_lower hs
  have hRup := Rbar_window_coarse hs
  have hdA := dAbar_window_bounds hs
  have hdR := dRbar_window_bounds hs
  set v : ℝ := Rbar s - 1 with hv
  have hv1 : 1 ≤ v := by rw [hv]; linarith
  have hv15 : v ≤ 3 / 2 := by rw [hv]; linarith
  have hvpos : 0 < v := by linarith
  set y : ℝ := Real.sin θ ^ 2 with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : y ≤ 1 := by rw [hy]; exact Real.sin_sq_le_one θ
  set L : ℝ := 1 + v * y - c with hL
  have hLpos : 0 < L := by
    rw [hL]; have hvy : 0 ≤ v * y := mul_nonneg hvpos.le hy0; linarith
  have hLge : 1 ≤ L := by rw [hL]; have hvy : 0 ≤ v * y := mul_nonneg hvpos.le hy0; linarith
  have hLle : L ≤ 64 := by
    rw [hL]
    have hvy : v * y ≤ 3 / 2 := by nlinarith
    linarith
  set D : ℝ := 1 + v * y - Abar s with hD
  have hDpos : 0 < D := by
    rw [hD]; have hvy : 0 ≤ v * y := mul_nonneg hvpos.le hy0; linarith
  have hD1 : 1 ≤ D := by rw [hD]; have hvy : 0 ≤ v * y := mul_nonneg hvpos.le hy0; linarith
  set E : ℝ := 2 + v * y with hE
  have hE1 : 1 ≤ E := by rw [hE]; have hvy : 0 ≤ v * y := mul_nonneg hvpos.le hy0; linarith
  have hEpos : 0 < E := by linarith
  have hDE1 : 1 ≤ D * E := by nlinarith
  have hDEpos : 0 < D * E := by nlinarith
  have hsqrtDE1 : 1 ≤ Real.sqrt (D * E) := by
    have := Real.sqrt_le_sqrt hDE1
    simpa using this
  have hsqrtDEpos : 0 < Real.sqrt (D * E) := by linarith
  have hsqrtv : Real.sqrt v ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  have hsqrtL : Real.sqrt L ≤ 8 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  have hgJ : |gJth c s θ| ≤ 32 := by
    have hEq : gJth c s θ = 2 * Real.sqrt v * Real.cos θ * Real.sqrt L / Real.sqrt (D * E) := by
      unfold gJth
      rw [← hv, ← hy, ← hL, ← hD, ← hE]
    rw [hEq, abs_div, abs_of_pos hsqrtDEpos]
    have hnum : |2 * Real.sqrt v * Real.cos θ * Real.sqrt L| ≤ 32 := by
      have heqabs : |2 * Real.sqrt v * Real.cos θ * Real.sqrt L| =
          (2 * Real.sqrt v * |Real.cos θ|) * Real.sqrt L := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (Real.sqrt_pos.mpr hvpos), abs_of_pos (Real.sqrt_pos.mpr hLpos)]
      rw [heqabs]
      have hstep1 : 2 * Real.sqrt v * |Real.cos θ| ≤ 4 := by
        have h1 : 2 * Real.sqrt v ≤ 4 := by linarith
        have h2 := mul_le_mul h1 (Real.abs_cos_le_one θ) (abs_nonneg _) (by norm_num)
        norm_num at h2 ⊢
        linarith
      have hstep2 : (2 * Real.sqrt v * |Real.cos θ|) * Real.sqrt L ≤ 4 * 8 :=
        mul_le_mul hstep1 hsqrtL (Real.sqrt_nonneg _) (by norm_num)
      norm_num at hstep2 ⊢
      exact hstep2
    have hdiv := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 32) hnum
      (by norm_num : (0 : ℝ) < 1) hsqrtDE1
    simpa using hdiv
  have hbracket : |1 / (2 * v) + y / (2 * L) - y / (2 * D) - y / (2 * E)| ≤ 7 / 4 := by
    have ha0 : 0 ≤ 1 / (2 * v) := by positivity
    have hb0 : 0 ≤ y / (2 * L) := div_nonneg hy0 (by positivity)
    have hc0 : 0 ≤ y / (2 * D) := div_nonneg hy0 (by positivity)
    have he0 : 0 ≤ y / (2 * E) := div_nonneg hy0 (by positivity)
    have h1 : 1 / (2 * v) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : y / (2 * L) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 : y / (2 * D) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h4 : y / (2 * E) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hdAabs : |dAbar s| ≤ 2290 := by
    rw [abs_of_pos (by linarith [hdA.1])]
    exact le_of_lt hdA.2
  have hdRabs : |dRbar s| ≤ 87 := by
    have hneg : dRbar s < 0 := by linarith [hdR.2]
    rw [abs_of_neg hneg]
    linarith [hdR.1]
  have hdsgEq : dsgJth c s θ =
      dAbar s * gJth c s θ / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) +
        dRbar s * (gJth c s θ *
          (1 / (2 * (Rbar s - 1)) +
            Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) -
            Real.sin θ ^ 2 / (2 * ((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s)) -
            Real.sin θ ^ 2 / (2 * (2 + (Rbar s - 1) * Real.sin θ ^ 2)))) := rfl
  rw [hdsgEq]
  have hbrEq : (1 / (2 * (Rbar s - 1)) +
            Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) -
            Real.sin θ ^ 2 / (2 * ((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s)) -
            Real.sin θ ^ 2 / (2 * (2 + (Rbar s - 1) * Real.sin θ ^ 2)))
      = 1 / (2 * v) + y / (2 * L) - y / (2 * D) - y / (2 * E) := by
    rw [hv, hy, hL, hD, hE]
  have hDEq : (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) = D := by rw [hD, hv, hy]
  rw [hbrEq, hDEq]
  have hterm1 : |dAbar s * gJth c s θ / (2 * D)| ≤ 2290 * 32 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * D)]
    have hnum : |dAbar s| * |gJth c s θ| ≤ 2290 * 32 :=
      mul_le_mul hdAabs hgJ (abs_nonneg _) (by norm_num)
    have hden : (2 : ℝ) ≤ 2 * D := by linarith
    have h := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2290 * 32) hnum
      (by norm_num : (0 : ℝ) < 2) hden
    norm_num at h ⊢
    exact h
  have hterm2 : |dRbar s * (gJth c s θ *
      (1 / (2 * v) + y / (2 * L) - y / (2 * D) - y / (2 * E)))| ≤ 87 * 32 * 2 := by
    rw [abs_mul, abs_mul]
    have hbr2 : |1 / (2 * v) + y / (2 * L) - y / (2 * D) - y / (2 * E)| ≤ 2 := by linarith
    have h1 : |dRbar s| * |gJth c s θ| ≤ 87 * 32 :=
      mul_le_mul hdRabs hgJ (abs_nonneg _) (by norm_num)
    have h2 : |dRbar s| * |gJth c s θ| * |1 / (2 * v) + y / (2 * L) - y / (2 * D) - y / (2 * E)|
        ≤ (87 * 32) * 2 := by
      exact mul_le_mul h1 hbr2 (abs_nonneg _) (by norm_num)
    calc |dRbar s| * (|gJth c s θ| * |1 / (2 * v) + y / (2 * L) - y / (2 * D) - y / (2 * E)|)
        = |dRbar s| * |gJth c s θ| * |1 / (2 * v) + y / (2 * L) - y / (2 * D) - y / (2 * E)| := by ring
      _ ≤ (87 * 32) * 2 := h2
  have htri := abs_add_le (dAbar s * gJth c s θ / (2 * D))
    (dRbar s * (gJth c s θ * (1 / (2 * v) + y / (2 * L) - y / (2 * D) - y / (2 * E))))
  have hsum : |dAbar s * gJth c s θ / (2 * D)| +
      |dRbar s * (gJth c s θ * (1 / (2 * v) + y / (2 * L) - y / (2 * D) - y / (2 * E)))| ≤ 100000 := by
    nlinarith [hterm1, hterm2]
  exact le_trans htri hsum

end CD005Interval
