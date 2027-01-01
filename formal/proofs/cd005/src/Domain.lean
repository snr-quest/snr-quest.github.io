import Theta
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Scalar

/-- On the whole open window `0 < s < 1/8` the left affine endpoint satisfies
`Abar s < -1`. -/
lemma Abar_lt_neg_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 8) : Abar s < -1 := by
  have hpi : 0 < π := Real.pi_pos
  have hπs0 : 0 < π * s := mul_pos hpi hs0
  have hπs1 : π * s < π / 8 := by
    have h := mul_lt_mul_of_pos_left hs1 hpi
    rwa [show π * (1 / 8 : ℝ) = π / 8 by ring] at h
  have hden : 0 < Real.sin (π / 8) * Real.sin (π * s) := by
    have h1 : 0 < Real.sin (π / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 : 0 < Real.sin (π * s) :=
      Real.sin_pos_of_pos_of_lt_pi hπs0 (by linarith)
    positivity
  have hsum0 : 0 ≤ π / 8 + π * s := by positivity
  have hsumle : π / 8 + π * s ≤ π := by nlinarith
  have hcosgt : -1 < Real.cos (π / 8 + π * s) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hsum0 (le_refl π) (by nlinarith)
    rwa [Real.cos_pi] at h
  rw [Real.cos_add] at hcosgt
  have h1 : (1 : ℝ) <
      (1 + Real.cos (π / 8) * Real.cos (π * s)) /
        (Real.sin (π / 8) * Real.sin (π * s)) := by
    rw [lt_div_iff₀ hden]
    linarith
  unfold Abar
  linarith

/-- On the whole open window `0 < s < 1/8` the right affine endpoint satisfies
`1 < Rbar s`. -/
lemma one_lt_Rbar {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 8) : 1 < Rbar s := by
  have hpi : 0 < π := Real.pi_pos
  have hπs0 : 0 < π * s := mul_pos hpi hs0
  have hπs1 : π * s < π / 8 := by
    have h := mul_lt_mul_of_pos_left hs1 hpi
    rwa [show π * (1 / 8 : ℝ) = π / 8 by ring] at h
  have hden : 0 < Real.sin (π / 8) * Real.sin (π * s) := by
    have h1 : 0 < Real.sin (π / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 : 0 < Real.sin (π * s) :=
      Real.sin_pos_of_pos_of_lt_pi hπs0 (by linarith)
    positivity
  have hdiff0 : 0 < π / 8 - π * s := by nlinarith
  have hdiffle : π / 8 - π * s ≤ π := by nlinarith
  have hcoslt : Real.cos (π / 8 - π * s) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hdiffle hdiff0
    simpa using h
  rw [Real.cos_sub] at hcoslt
  have h1 : (1 : ℝ) <
      (1 - Real.cos (π / 8) * Real.cos (π * s)) /
        (Real.sin (π / 8) * Real.sin (π * s)) := by
    rw [lt_div_iff₀ hden]
    linarith
  unfold Rbar
  linarith

/-- Positivity of the `theta`-integrand of `Is` on the closed quadrant. -/
lemma gIth_nonneg {c s : ℝ} (hA : Abar s < c) (hc : c < -1) :
    ∀ θ ∈ Set.Icc (0:ℝ) (π / 2), 0 ≤ gIth c s θ := by
  intro θ hθ
  have hpi : 0 < π := Real.pi_pos
  have hu : 0 < -1 - c := by linarith
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
  have hS2 : 0 ≤ Real.sin θ ^ 2 := by positivity
  have hC2 : 0 ≤ Real.cos θ ^ 2 := by positivity
  have htA : 0 < (c + (-1 - c) * Real.sin θ ^ 2) - Abar s := by
    have : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := by positivity
    linarith
  have htwo : 0 < 2 + (-1 - c) * Real.cos θ ^ 2 := by positivity
  unfold gIth
  have hnum : 0 ≤ 2 * (-1 - c) * Real.sin θ ^ 2 := by positivity
  have hden : 0 ≤ Real.sqrt (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
      (2 + (-1 - c) * Real.cos θ ^ 2)) := Real.sqrt_nonneg _
  exact div_nonneg hnum hden

lemma gIth_continuousOn {c s : ℝ} (hA : Abar s < c) (hc : c < -1) :
    ContinuousOn (gIth c s) (Set.Icc (0:ℝ) (π / 2)) := by
  have hu : 0 < -1 - c := by linarith
  have hnum : ContinuousOn (fun θ : ℝ => 2 * (-1 - c) * Real.sin θ ^ 2)
      (Set.Icc (0:ℝ) (π / 2)) := by fun_prop
  have hden : ContinuousOn (fun θ : ℝ =>
      Real.sqrt (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2))) (Set.Icc (0:ℝ) (π / 2)) := by fun_prop
  refine hnum.div hden (fun θ hθ => ?_)
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hC2 : 0 ≤ Real.cos θ ^ 2 := by positivity
  have htA : 0 < (c + (-1 - c) * Real.sin θ ^ 2) - Abar s := by
    have : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := by positivity
    linarith
  have htwo : 0 < 2 + (-1 - c) * Real.cos θ ^ 2 := by positivity
  exact (Real.sqrt_pos.mpr (mul_pos htA htwo)).ne'

lemma gIth_pos_at_pi_div_four {c s : ℝ} (hA : Abar s < c) (hc : c < -1) :
    0 < gIth c s (π / 4) := by
  have hu : 0 < -1 - c := by linarith
  have hsin : 0 < Real.sin (π / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hS2 : 0 < Real.sin (π / 4) ^ 2 := by positivity
  have hC2 : 0 ≤ Real.cos (π / 4) ^ 2 := by positivity
  have htA : 0 < (c + (-1 - c) * Real.sin (π / 4) ^ 2) - Abar s := by
    have : 0 ≤ (-1 - c) * Real.sin (π / 4) ^ 2 := by positivity
    linarith
  have htwo : 0 < 2 + (-1 - c) * Real.cos (π / 4) ^ 2 := by positivity
  unfold gIth
  exact div_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos htA htwo))

/-- Positivity of `Is` on the admissible left domain. -/
lemma Is_pos {c s : ℝ} (hA : Abar s < c) (hc : c < -1) : 0 < Is c s := by
  rw [Is_eq_theta c s hc hA]
  exact intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    (gIth_continuousOn hA hc) (fun θ hθ => gIth_nonneg hA hc θ ⟨hθ.1.le, hθ.2⟩)
    ⟨π / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, gIth_pos_at_pi_div_four hA hc⟩

/-- Positivity of the `theta`-integrand of `Js` on the closed quadrant. -/
lemma gJth_nonneg {c s : ℝ} (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) :
    ∀ θ ∈ Set.Icc (0:ℝ) (π / 2), 0 ≤ gJth c s θ := by
  intro θ hθ
  have hpi : 0 < π := Real.pi_pos
  have hv : 0 < Rbar s - 1 := by linarith
  have hR1 : 0 < Rbar s := by linarith
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
  have hcos : 0 ≤ Real.cos θ := by
    rcases eq_or_lt_of_le hθ.2 with h | h
    · rw [h, Real.cos_pi_div_two]
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], h⟩).le
  have ht_ge : 1 ≤ 1 + (Rbar s - 1) * Real.sin θ ^ 2 := by
    have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
    linarith
  have htc : 0 ≤ 1 + (Rbar s - 1) * Real.sin θ ^ 2 - c := by linarith
  have htA : 0 < (1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s := by linarith
  have htp : 0 < 2 + (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
  unfold gJth
  have h1 : 0 ≤ 2 * Real.sqrt (Rbar s - 1) * Real.cos θ := by positivity
  have h2 : 0 ≤ Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) := Real.sqrt_nonneg _
  exact div_nonneg (mul_nonneg h1 h2) (Real.sqrt_nonneg _)

lemma gJth_continuousOn {c s : ℝ} (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) :
    ContinuousOn (gJth c s) (Set.Icc (0:ℝ) (π / 2)) := by
  have hv : 0 < Rbar s - 1 := by linarith
  have hnum : ContinuousOn (fun θ : ℝ =>
      2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
        Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) (Set.Icc (0:ℝ) (π / 2)) := by
    fun_prop
  have hden : ContinuousOn (fun θ : ℝ =>
      Real.sqrt (((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
        (2 + (Rbar s - 1) * Real.sin θ ^ 2))) (Set.Icc (0:ℝ) (π / 2)) := by
    fun_prop
  refine hnum.div hden (fun θ hθ => ?_)
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have ht_ge : 1 ≤ 1 + (Rbar s - 1) * Real.sin θ ^ 2 := by
    have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
    linarith
  have htA : 0 < (1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s := by linarith
  have htp : 0 < 2 + (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
  exact (Real.sqrt_pos.mpr (mul_pos htA htp)).ne'

lemma gJth_pos_at_pi_div_four {c s : ℝ} (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) :
    0 < gJth c s (π / 4) := by
  have hv : 0 < Rbar s - 1 := by linarith
  have hcos : 0 < Real.cos (π / 4) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hsin : 0 ≤ Real.sin (π / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have ht_ge : 1 ≤ 1 + (Rbar s - 1) * Real.sin (π / 4) ^ 2 := by
    have : 0 ≤ (Rbar s - 1) * Real.sin (π / 4) ^ 2 := by positivity
    linarith
  have htc : 0 < 1 + (Rbar s - 1) * Real.sin (π / 4) ^ 2 - c := by linarith
  have htA : 0 < (1 + (Rbar s - 1) * Real.sin (π / 4) ^ 2) - Abar s := by linarith
  have htp : 0 < 2 + (Rbar s - 1) * Real.sin (π / 4) ^ 2 := by positivity
  unfold gJth
  have hnumpos : 0 < 2 * Real.sqrt (Rbar s - 1) * Real.cos (π / 4) *
      Real.sqrt (1 + (Rbar s - 1) * Real.sin (π / 4) ^ 2 - c) := by
    have h1 : 0 < Real.sqrt (Rbar s - 1) := Real.sqrt_pos.mpr hv
    have h2 : 0 < Real.sqrt (1 + (Rbar s - 1) * Real.sin (π / 4) ^ 2 - c) :=
      Real.sqrt_pos.mpr htc
    positivity
  exact div_pos hnumpos (Real.sqrt_pos.mpr (mul_pos htA htp))

/-- Positivity of `Js` on the admissible right domain. -/
lemma Js_pos {c s : ℝ} (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) : 0 < Js c s := by
  rw [Js_eq_theta c s hA hc hR]
  exact intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    (gJth_continuousOn hA hc hR)
    (fun θ hθ => gJth_nonneg hA hc hR θ ⟨hθ.1.le, hθ.2⟩)
    ⟨π / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      gJth_pos_at_pi_div_four hA hc hR⟩

end CD005Scalar
