import ScalarDeriv
import NumericBasic
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology

namespace CD005Scalar

lemma sLo_lt_sHi : sLo < sHi := by norm_num [sLo, sHi]

lemma pi_mul_window_bounds {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    (8315 : ℝ) / 100000 < π * s ∧ π * s < (833 : ℝ) / 10000 := by
  have hpi := pi_bounds
  have hs1 : sLo ≤ s := hs.1
  have hs2 : s ≤ sHi := hs.2
  have hs0 : 0 < s := by
    have : (0 : ℝ) < sLo := by norm_num [sLo]
    linarith
  constructor
  · have hpi' : (314 : ℝ) / 100 < π := by linarith [hpi.1]
    have h1 : (314 : ℝ) / 100 * s < π * s := by nlinarith
    have h2 : (314 : ℝ) / 100 * sLo ≤ (314 : ℝ) / 100 * s := by nlinarith
    have h3 : (8315 : ℝ) / 100000 < (314 : ℝ) / 100 * sLo := by norm_num [sLo]
    linarith
  · have hpi' : π < (3142 : ℝ) / 1000 := by linarith [hpi.2]
    have h1 : π * s < (3142 : ℝ) / 1000 * s := by nlinarith
    have h2 : (3142 : ℝ) / 1000 * s ≤ (3142 : ℝ) / 1000 * sHi := by nlinarith
    have h3 : (3142 : ℝ) / 1000 * sHi < (833 : ℝ) / 10000 := by norm_num [sHi]
    linarith

lemma sin_cos_pi_mul_window_bounds {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    (8305 : ℝ) / 100000 < Real.sin (π * s) ∧
      Real.sin (π * s) < (8321 : ℝ) / 100000 ∧
      (9965 : ℝ) / 10000 < Real.cos (π * s) ∧
      Real.cos (π * s) < (9966 : ℝ) / 10000 := by
  have hpiw := pi_mul_window_bounds hs
  have hpi := pi_bounds
  have hupper2 : π * s ≤ π / 2 := by nlinarith [hpiw.2, hpi.1]
  have hsin := sin_interval_bounds (l := (8315 : ℝ) / 100000) (u := (833 : ℝ) / 10000)
    (x := π * s) (by norm_num) hpiw.1.le hpiw.2.le (by norm_num; linarith [hpi.1]) 4
  have hcos := cos_interval_bounds (l := (8315 : ℝ) / 100000) (u := (833 : ℝ) / 10000)
    (x := π * s) (by norm_num) hpiw.1.le hpiw.2.le (by norm_num; linarith [hpi.1]) 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlow : (8305 : ℝ) / 100000 <
        sinPoly 4 ((8315 : ℝ) / 100000) - sinErr 4 ((8315 : ℝ) / 100000) := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.1]
  · have hup : sinPoly 4 ((833 : ℝ) / 10000) + sinErr 4 ((833 : ℝ) / 10000) <
        (8321 : ℝ) / 100000 := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.2]
  · have hlow : (9965 : ℝ) / 10000 <
        cosPoly 4 ((833 : ℝ) / 10000) - cosErr 4 ((833 : ℝ) / 10000) := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.1]
  · have hup : cosPoly 4 ((8315 : ℝ) / 100000) + cosErr 4 ((8315 : ℝ) / 100000) <
        (9966 : ℝ) / 10000 := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.2]

lemma Abar_window_coarse {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    (-61 : ℝ) < Abar s ∧ Abar s < -60 := by
  have h8 := sin_cos_pi_div_eight_bounds
  have hw := sin_cos_pi_mul_window_bounds hs
  obtain ⟨hs8l, hs8u, hc8l, hc8u⟩ := h8
  obtain ⟨hwl, hwu, hcl, hcu⟩ := hw
  have hdenpos : 0 < Real.sin (π / 8) * Real.sin (π * s) := by
    have h1 : 0 < Real.sin (π / 8) := by linarith
    have h2 : 0 < Real.sin (π * s) := by linarith
    positivity
  unfold Abar
  constructor
  · -- Abar > -61  <=>  (1 + c8 cos) / (s8 sin) < 61
    have hlt : (1 + Real.cos (π / 8) * Real.cos (π * s)) /
        (Real.sin (π / 8) * Real.sin (π * s)) < 61 := by
      rw [div_lt_iff₀ hdenpos]
      have hnum : 1 + Real.cos (π / 8) * Real.cos (π * s) <
          1 + (92387954 : ℝ) / 100000000 * ((9966 : ℝ) / 10000) := by nlinarith
      have hden : (38268342 : ℝ) / 100000000 * ((8305 : ℝ) / 100000) <
          Real.sin (π / 8) * Real.sin (π * s) := by nlinarith
      have hkey : 1 + (92387954 : ℝ) / 100000000 * ((9966 : ℝ) / 10000) <
          61 * ((38268342 : ℝ) / 100000000 * ((8305 : ℝ) / 100000)) := by norm_num
      nlinarith
    linarith
  · -- Abar < -60  <=>  60 < (1 + c8 cos) / (s8 sin)
    have hgt : (60 : ℝ) < (1 + Real.cos (π / 8) * Real.cos (π * s)) /
        (Real.sin (π / 8) * Real.sin (π * s)) := by
      rw [lt_div_iff₀ hdenpos]
      have hnum : 1 + (92387953 : ℝ) / 100000000 * ((9965 : ℝ) / 10000) <
          1 + Real.cos (π / 8) * Real.cos (π * s) := by nlinarith
      have hden : Real.sin (π / 8) * Real.sin (π * s) <
          (38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000) := by nlinarith
      have hkey : 60 * ((38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000)) <
          1 + (92387953 : ℝ) / 100000000 * ((9965 : ℝ) / 10000) := by norm_num
      nlinarith
    linarith

lemma Rbar_window_coarse {s : ℝ} (hs : s ∈ Icc sLo sHi) : Rbar s < (5 : ℝ) / 2 := by
  have h8 := sin_cos_pi_div_eight_bounds
  have hw := sin_cos_pi_mul_window_bounds hs
  obtain ⟨hs8l, hs8u, hc8l, hc8u⟩ := h8
  obtain ⟨hwl, hwu, hcl, hcu⟩ := hw
  have hdenpos : 0 < Real.sin (π / 8) * Real.sin (π * s) := by
    have h1 : 0 < Real.sin (π / 8) := by linarith
    have h2 : 0 < Real.sin (π * s) := by linarith
    positivity
  unfold Rbar
  rw [div_lt_iff₀ hdenpos]
  have hnum : 1 - Real.cos (π / 8) * Real.cos (π * s) ≤
      1 - (92387953 : ℝ) / 100000000 * ((9965 : ℝ) / 10000) := by nlinarith
  have hden : (38268342 : ℝ) / 100000000 * ((8305 : ℝ) / 100000) <
      Real.sin (π / 8) * Real.sin (π * s) := by nlinarith
  have hkey : 1 - (92387953 : ℝ) / 100000000 * ((9965 : ℝ) / 10000) <
      (5 : ℝ) / 2 * ((38268342 : ℝ) / 100000000 * ((8305 : ℝ) / 100000)) := by norm_num
  nlinarith

lemma Rbar_window_lower {s : ℝ} (hs : s ∈ Icc sLo sHi) : (2 : ℝ) < Rbar s := by
  have h8 := sin_cos_pi_div_eight_bounds
  have hw := sin_cos_pi_mul_window_bounds hs
  obtain ⟨hs8l, hs8u, hc8l, hc8u⟩ := h8
  obtain ⟨hwl, hwu, hcl, hcu⟩ := hw
  have hdenpos : 0 < Real.sin (π / 8) * Real.sin (π * s) := by
    have h1 : 0 < Real.sin (π / 8) := by linarith
    have h2 : 0 < Real.sin (π * s) := by linarith
    positivity
  unfold Rbar
  rw [lt_div_iff₀ hdenpos]
  have hnum : 1 - (92387954 : ℝ) / 100000000 * ((9966 : ℝ) / 10000) <
      1 - Real.cos (π / 8) * Real.cos (π * s) := by nlinarith
  have hden : Real.sin (π / 8) * Real.sin (π * s) <
      (38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000) := by nlinarith
  have hkey : 2 * ((38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000)) <
      1 - (92387954 : ℝ) / 100000000 * ((9966 : ℝ) / 10000) := by norm_num
  nlinarith

end CD005Scalar



