import PoleRateBound
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar
open CD005ScalarEnvelope CD005Envelope CD005Condenser

namespace CD005Envelope

lemma sqrt_two_bounds : (7 / 5 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (142 / 100 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 142 / 100)]
    norm_num

lemma sin_pi_div_eight_bounds :
    (19 / 50 : ℝ) < Real.sin (π / 8) ∧ Real.sin (π / 8) < (2 / 5 : ℝ) := by
  obtain ⟨hs2lo, hs2hi⟩ := sqrt_two_bounds
  have harg_nonneg : 0 ≤ 2 - Real.sqrt 2 := by linarith
  constructor
  · rw [Real.sin_pi_div_eight]
    have hsqrt : (19 / 25 : ℝ) < Real.sqrt (2 - Real.sqrt 2) := by
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 19 / 25)]
      nlinarith
    linarith
  · rw [Real.sin_pi_div_eight]
    have hsqrt : Real.sqrt (2 - Real.sqrt 2) < (4 / 5 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4 / 5)]
      nlinarith
    linarith

lemma cos_pi_div_eight_lower : (23 / 25 : ℝ) < Real.cos (π / 8) := by
  obtain ⟨hs2lo, _⟩ := sqrt_two_bounds
  rw [Real.cos_pi_div_eight]
  have hsqrt : (46 / 25 : ℝ) < Real.sqrt (2 + Real.sqrt 2) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 46 / 25)]
    nlinarith
  linarith

lemma pi_mul_window_bounds_crude {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    (53 / 1000 : ℝ) ≤ π * s ∧ π * s ≤ 1 / 8 := by
  have hslo : (53 / 2000 : ℝ) ≤ s := by
    have h := hs.1
    norm_num [sLo] at h
    linarith
  have hshi : s ≤ (2651 / 100000 : ℝ) := by simpa [sHi] using hs.2
  have hpi_lo : (2 : ℝ) ≤ π := Real.two_le_pi
  have hpi_hi : π ≤ 4 := Real.pi_le_four
  constructor
  · nlinarith
  · nlinarith

lemma sin_cos_pi_mul_window_crude {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    (1 / 20 : ℝ) < Real.sin (π * s) ∧
      Real.sin (π * s) ≤ 1 / 8 ∧
      (127 / 128 : ℝ) ≤ Real.cos (π * s) := by
  obtain ⟨hθlo, hθhi⟩ := pi_mul_window_bounds_crude hs
  have hθpos : 0 < π * s := by linarith
  have hθnonneg : 0 ≤ π * s := le_of_lt hθpos
  have hsin_lower : π * s - (π * s) ^ 3 / 6 ≤ Real.sin (π * s) :=
    Real.sin_ge_sub_cube hθnonneg
  have hsin_upper : Real.sin (π * s) ≤ π * s := (Real.sin_lt hθpos).le
  have hcos_lower : 1 - (π * s) ^ 2 / 2 ≤ Real.cos (π * s) :=
    Real.one_sub_sq_div_two_le_cos (x := π * s)
  have hθ2_le : (π * s) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [hsin_lower, hθlo, hθhi]
  · linarith
  · nlinarith [hcos_lower, hθ2_le]

lemma cos_mid_add_window_lower {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    (17 / 20 : ℝ) < Real.cos (π / 8 + π * s) := by
  obtain ⟨hsin8_lo, hsin8_hi⟩ := sin_pi_div_eight_bounds
  have hcos8_lo := cos_pi_div_eight_lower
  obtain ⟨hsinθ_lo, hsinθ_hi, hcosθ_lo⟩ := sin_cos_pi_mul_window_crude hs
  have hcos8_pos : 0 < Real.cos (π / 8) := by linarith
  have hsin8_nonneg : 0 ≤ Real.sin (π / 8) := by linarith
  have hcosθ_pos : 0 < Real.cos (π * s) := by linarith
  have hsinθ_nonneg : 0 ≤ Real.sin (π * s) := by linarith
  have hcos_add : Real.cos (π / 8 + π * s) =
      Real.cos (π / 8) * Real.cos (π * s) - Real.sin (π / 8) * Real.sin (π * s) :=
    Real.cos_add _ _
  have hprod_lo : (23 / 25 : ℝ) * (127 / 128) <
      Real.cos (π / 8) * Real.cos (π * s) := by
    calc (23 / 25 : ℝ) * (127 / 128)
        ≤ (23 / 25) * Real.cos (π * s) :=
          mul_le_mul_of_nonneg_left hcosθ_lo (by norm_num)
      _ < Real.cos (π / 8) * Real.cos (π * s) := by
          have := mul_lt_mul_of_pos_right hcos8_lo hcosθ_pos
          nlinarith
  have hprod_hi : Real.sin (π / 8) * Real.sin (π * s) ≤ (1 / 20 : ℝ) := by
    calc Real.sin (π / 8) * Real.sin (π * s)
        ≤ (2 / 5) * Real.sin (π * s) :=
          mul_le_mul_of_nonneg_right hsin8_hi.le hsinθ_nonneg
      _ ≤ (2 / 5) * (1 / 8) := by
          exact mul_le_mul_of_nonneg_left hsinθ_hi (by norm_num)
      _ = 1 / 20 := by norm_num
  rw [hcos_add]
  nlinarith

lemma yBandMax_window_crude {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    yBandMax s < (3 / 20 : ℝ) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hs.2) (by norm_num)
  rw [yBandMax_eq hs0 hs8]
  have hcos := cos_mid_add_window_lower hs
  linarith

lemma R_window_lt_five {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) : R s < 5 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hs.2) (by norm_num)
  obtain ⟨hsin8_lo, _⟩ := sin_pi_div_eight_bounds
  have hcos8_lo := cos_pi_div_eight_lower
  obtain ⟨hsinθ_lo, _, hcosθ_lo⟩ := sin_cos_pi_mul_window_crude hs
  have hcos8_pos : 0 < Real.cos (π / 8) := by linarith
  have hsin8_pos : 0 < Real.sin (π / 8) := by linarith
  have hcosθ_pos : 0 < Real.cos (π * s) := by linarith
  have hsinθ_pos : 0 < Real.sin (π * s) := by linarith
  have hxMid_gt : (2921 / 3200 : ℝ) < xMid s := by
    unfold xMid
    calc (2921 / 3200 : ℝ) = (23 / 25) * (127 / 128) := by norm_num
      _ ≤ (23 / 25) * Real.cos (π * s) :=
          mul_le_mul_of_nonneg_left hcosθ_lo (by norm_num)
      _ < Real.cos (π / 8) * Real.cos (π * s) := by
          have := mul_lt_mul_of_pos_right hcos8_lo hcosθ_pos
          nlinarith
  have hzScale_gt : (19 / 1000 : ℝ) < zScale s := by
    unfold zScale
    calc (19 / 1000 : ℝ) = (19 / 50) * (1 / 20) := by norm_num
      _ < Real.sin (π / 8) * Real.sin (π * s) := by
          exact mul_lt_mul hsin8_lo hsinθ_lo.le (by norm_num) hsin8_pos.le
  have hzScale_pos : 0 < zScale s := by linarith
  rw [R_eq_scalarR]
  apply (div_lt_iff₀ hzScale_pos).2
  have hnum : 1 - xMid s < (279 / 3200 : ℝ) := by linarith
  have hden : 5 * (19 / 1000 : ℝ) < 5 * zScale s := by linarith
  nlinarith

lemma poleRz_R_window_gt_one_tenth {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    (1 / 10 : ℝ) < poleRz (R s) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hs.2) (by norm_num)
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  have hR5 : R s < 5 := R_window_lt_five hs
  have hsq : (R s) ^ 2 - 1 < (R s - 1 / 10) ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt ((R s) ^ 2 - 1) < R s - 1 / 10 := by
    rw [Real.sqrt_lt' (by linarith : (0 : ℝ) < R s - 1 / 10)]
    exact hsq
  unfold poleRz
  linarith

lemma yBandMax_half_le_poleRz_window {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    yBandMax s / 2 ≤ poleRz (R s) := by
  have hy := yBandMax_window_crude hs
  have hp := poleRz_R_window_gt_one_tenth hs
  linarith

end CD005Envelope
