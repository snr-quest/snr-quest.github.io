import ScalarBounds
import WindowBounds
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

def dAbar (s : ℝ) : ℝ :=
  π * (Real.cos (π / 8) + Real.cos (π * s)) /
    (Real.sin (π / 8) * Real.sin (π * s) ^ 2)

def dRbar (s : ℝ) : ℝ :=
  π * (Real.cos (π / 8) - Real.cos (π * s)) /
    (Real.sin (π / 8) * Real.sin (π * s) ^ 2)

lemma hasDerivAt_Abar_window {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    HasDerivAt Abar (dAbar s) s := by
  have h1 : HasDerivAt (fun z : ℝ => Real.cos (π * z)) (-π * Real.sin (π * s)) s := by
    have h := (Real.hasDerivAt_cos (π * s)).comp s ((hasDerivAt_id s).const_mul π)
    convert h using 1
    · ext z; simp [Function.comp_def]
    · ring
  have h2 : HasDerivAt (fun z : ℝ => Real.sin (π * z)) (π * Real.cos (π * s)) s := by
    have h := (Real.hasDerivAt_sin (π * s)).comp s ((hasDerivAt_id s).const_mul π)
    convert h using 1
    · ext z; simp [Function.comp_def]
    · ring
  have hnum : HasDerivAt (fun z : ℝ => 1 + Real.cos (π / 8) * Real.cos (π * z))
      (Real.cos (π / 8) * (-π * Real.sin (π * s))) s :=
    (h1.const_mul (Real.cos (π / 8))).const_add 1
  have hden : HasDerivAt (fun z : ℝ => Real.sin (π / 8) * Real.sin (π * z))
      (Real.sin (π / 8) * (π * Real.cos (π * s))) s :=
    h2.const_mul (Real.sin (π / 8))
  have h8 := sin_cos_pi_div_eight_bounds
  have hw := sin_cos_pi_mul_window_bounds hs
  have hne : Real.sin (π / 8) * Real.sin (π * s) ≠ 0 := by
    apply ne_of_gt
    have h1 : 0 < Real.sin (π / 8) := by linarith [h8.1]
    have h2 : 0 < Real.sin (π * s) := by linarith [hw.1]
    positivity
  have hdiv := (hnum.div hden hne).neg
  convert hdiv using 1
  · funext z; unfold Abar; rfl
  · unfold dAbar
    have hsc : Real.sin (π * s) ^ 2 + Real.cos (π * s) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hne1 : Real.sin (π / 8) ≠ 0 := by linarith [h8.1]
    have hne2 : Real.sin (π * s) ≠ 0 := by linarith [hw.1]
    field_simp [hne1, hne2]
    ring_nf
    have harg : π * (1 / 8 : ℝ) = π / 8 := by ring
    rw [harg]
    linear_combination -(Real.cos (π / 8)) * hsc

lemma hasDerivAt_Rbar_window {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    HasDerivAt Rbar (dRbar s) s := by
  have h1 : HasDerivAt (fun z : ℝ => Real.cos (π * z)) (-π * Real.sin (π * s)) s := by
    have h := (Real.hasDerivAt_cos (π * s)).comp s ((hasDerivAt_id s).const_mul π)
    convert h using 1
    · ext z; simp [Function.comp_def]
    · ring
  have h2 : HasDerivAt (fun z : ℝ => Real.sin (π * z)) (π * Real.cos (π * s)) s := by
    have h := (Real.hasDerivAt_sin (π * s)).comp s ((hasDerivAt_id s).const_mul π)
    convert h using 1
    · ext z; simp [Function.comp_def]
    · ring
  have hnum : HasDerivAt (fun z : ℝ => 1 - Real.cos (π / 8) * Real.cos (π * z))
      (-(Real.cos (π / 8) * (-π * Real.sin (π * s)))) s :=
    (h1.const_mul (Real.cos (π / 8))).neg.const_add 1
  have hden : HasDerivAt (fun z : ℝ => Real.sin (π / 8) * Real.sin (π * z))
      (Real.sin (π / 8) * (π * Real.cos (π * s))) s :=
    h2.const_mul (Real.sin (π / 8))
  have h8 := sin_cos_pi_div_eight_bounds
  have hw := sin_cos_pi_mul_window_bounds hs
  have hne : Real.sin (π / 8) * Real.sin (π * s) ≠ 0 := by
    apply ne_of_gt
    have h1 : 0 < Real.sin (π / 8) := by linarith [h8.1]
    have h2 : 0 < Real.sin (π * s) := by linarith [hw.1]
    positivity
  have hdiv := hnum.div hden hne
  convert hdiv using 1
  · funext z; unfold Rbar; rfl
  · unfold dRbar
    have hsc : Real.sin (π * s) ^ 2 + Real.cos (π * s) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hne1 : Real.sin (π / 8) ≠ 0 := by linarith [h8.1]
    have hne2 : Real.sin (π * s) ≠ 0 := by linarith [hw.1]
    field_simp [hne1, hne2]
    ring_nf
    have harg : π * (1 / 8 : ℝ) = π / 8 := by ring
    rw [harg]
    linear_combination -(Real.cos (π / 8)) * hsc

lemma dAbar_window_bounds {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    (2200 : ℝ) < dAbar s ∧ dAbar s < 2290 := by
  have h8 := sin_cos_pi_div_eight_bounds
  have hw := sin_cos_pi_mul_window_bounds hs
  have hp := pi_bounds
  obtain ⟨hs8l, hs8u, hc8l, hc8u⟩ := h8
  obtain ⟨hwl, hwu, hcl, hcu⟩ := hw
  have hs8pos : 0 < Real.sin (π / 8) := by linarith
  have hslpos : 0 < Real.sin (π * s) := by linarith
  have hs8pos2 : (0 : ℝ) < Real.sin (π * s) ^ 2 := by positivity
  have hdenpos : 0 < Real.sin (π / 8) * Real.sin (π * s) ^ 2 := mul_pos hs8pos hs8pos2
  unfold dAbar
  constructor
  · rw [lt_div_iff₀ hdenpos]
    have hsl2u : Real.sin (π * s) ^ 2 < ((8321 : ℝ) / 100000) ^ 2 := by
      have h := mul_lt_mul hwu hwu.le hslpos (by linarith [hwu])
      linarith
    have hdenu : Real.sin (π / 8) * Real.sin (π * s) ^ 2 <
        (38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000) ^ 2 := by
      have h := mul_lt_mul hs8u hsl2u.le hs8pos2 (by norm_num : (0 : ℝ) ≤ (38268344 : ℝ) / 100000000)
      linarith
    have hnumlow : (92387953 : ℝ) / 100000000 + (9965 : ℝ) / 10000 <
        Real.cos (π / 8) + Real.cos (π * s) := by linarith
    have hpi' : (3141592653 : ℝ) / 1000000000 < π := by linarith [hp.1]
    have hmul : ((3141592653 : ℝ) / 1000000000) *
        ((92387953 : ℝ) / 100000000 + (9965 : ℝ) / 10000) <
        π * (Real.cos (π / 8) + Real.cos (π * s)) := by
      have h := mul_lt_mul hpi' hnumlow.le (by norm_num) (by linarith [hp.1])
      linarith
    have hkey : (2200 : ℝ) * ((38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000) ^ 2) <
        ((3141592653 : ℝ) / 1000000000) *
          ((92387953 : ℝ) / 100000000 + (9965 : ℝ) / 10000) := by norm_num
    have h1 : (2200 : ℝ) * (Real.sin (π / 8) * Real.sin (π * s) ^ 2) <
        (2200 : ℝ) * ((38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000) ^ 2) :=
      mul_lt_mul_of_pos_left hdenu (by norm_num)
    linarith
  · rw [div_lt_iff₀ hdenpos]
    have hsl2l : ((8305 : ℝ) / 100000) ^ 2 < Real.sin (π * s) ^ 2 := by
      have h := mul_lt_mul hwl hwl.le (by norm_num : (0:ℝ) < (8305 : ℝ) / 100000) (by linarith [hwl])
      linarith
    have hdenl : ((38268342 : ℝ) / 100000000) * ((8305 : ℝ) / 100000) ^ 2 <
        Real.sin (π / 8) * Real.sin (π * s) ^ 2 := by
      have h := mul_lt_mul hs8l hsl2l.le (by norm_num : (0:ℝ) < ((8305 : ℝ)/100000)^2) (by linarith [hs8l])
      linarith
    have hnumup : Real.cos (π / 8) + Real.cos (π * s) <
        (92387954 : ℝ) / 100000000 + (9966 : ℝ) / 10000 := by linarith
    have hpi' : π < (3141592654 : ℝ) / 1000000000 := by linarith [hp.2]
    have hmul : π * (Real.cos (π / 8) + Real.cos (π * s)) <
        ((3141592654 : ℝ) / 1000000000) *
          ((92387954 : ℝ) / 100000000 + (9966 : ℝ) / 10000) := by
      have h := mul_lt_mul hpi' hnumup.le (by linarith [hc8l, hcl]) (by linarith [hp.2])
      linarith
    have hkey : ((3141592654 : ℝ) / 1000000000) *
          ((92387954 : ℝ) / 100000000 + (9966 : ℝ) / 10000) <
        (2290 : ℝ) * ((38268342 : ℝ) / 100000000 * ((8305 : ℝ) / 100000) ^ 2) := by norm_num
    have h1 : (2290 : ℝ) * ((38268342 : ℝ) / 100000000 * ((8305 : ℝ) / 100000) ^ 2) <
        (2290 : ℝ) * (Real.sin (π / 8) * Real.sin (π * s) ^ 2) :=
      mul_lt_mul_of_pos_left hdenl (by norm_num)
    linarith

lemma dRbar_window_bounds {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    -(87 : ℝ) < dRbar s ∧ dRbar s < -(86 : ℝ) := by
  have h8 := sin_cos_pi_div_eight_bounds
  have hw := sin_cos_pi_mul_window_bounds hs
  have hp := pi_bounds
  obtain ⟨hs8l, hs8u, hc8l, hc8u⟩ := h8
  obtain ⟨hwl, hwu, hcl, hcu⟩ := hw
  have hs8pos : 0 < Real.sin (π / 8) := by linarith
  have hslpos : 0 < Real.sin (π * s) := by linarith
  have hs8pos2 : (0 : ℝ) < Real.sin (π * s) ^ 2 := by positivity
  have hdenpos : 0 < Real.sin (π / 8) * Real.sin (π * s) ^ 2 := mul_pos hs8pos hs8pos2
  unfold dRbar
  constructor
  · rw [lt_div_iff₀ hdenpos]
    have hsl2u : Real.sin (π * s) ^ 2 < ((8321 : ℝ) / 100000) ^ 2 := by
      have h := mul_lt_mul hwu hwu.le hslpos (by linarith [hwu])
      linarith
    have hsl2l : ((8305 : ℝ) / 100000) ^ 2 < Real.sin (π * s) ^ 2 := by
      have h := mul_lt_mul hwl hwl.le (by norm_num : (0:ℝ) < (8305 : ℝ) / 100000) (by linarith [hwl])
      linarith
    have hdenl : ((38268342 : ℝ) / 100000000) * ((8305 : ℝ) / 100000) ^ 2 <
        Real.sin (π / 8) * Real.sin (π * s) ^ 2 := by
      have h := mul_lt_mul hs8l hsl2l.le (by norm_num : (0:ℝ) < ((8305 : ℝ)/100000)^2) (by linarith [hs8l])
      linarith
    -- LHS upper bound -(87)*lower
    have hlhs : (-(87 : ℝ)) * (Real.sin (π / 8) * Real.sin (π * s) ^ 2) <
        (-(87 : ℝ)) * (((38268342 : ℝ) / 100000000) * ((8305 : ℝ) / 100000) ^ 2) := by
      have hneg : (-(87 : ℝ)) < 0 := by norm_num
      exact mul_lt_mul_of_neg_left hdenl hneg
    -- RHS lower bound via pi < P2 and cos diff > C - H
    have hdiff : (92387953 : ℝ) / 100000000 - (9966 : ℝ) / 10000 <
        Real.cos (π / 8) - Real.cos (π * s) := by linarith
    have hpi2 : π < (3141592654 : ℝ) / 1000000000 := by linarith [hp.2]
    have hnumlo : ((3141592654 : ℝ) / 1000000000) *
        ((92387953 : ℝ) / 100000000 - (9966 : ℝ) / 10000) <
        π * (Real.cos (π / 8) - Real.cos (π * s)) := by
      have hnegd : Real.cos (π / 8) - Real.cos (π * s) < 0 := by linarith
      have h1 : ((3141592654 : ℝ) / 1000000000) * (Real.cos (π / 8) - Real.cos (π * s)) <
          π * (Real.cos (π / 8) - Real.cos (π * s)) := by
        exact mul_lt_mul_of_neg_right hpi2 hnegd
      have h2 : ((3141592654 : ℝ) / 1000000000) *
          ((92387953 : ℝ) / 100000000 - (9966 : ℝ) / 10000) <
          ((3141592654 : ℝ) / 1000000000) * (Real.cos (π / 8) - Real.cos (π * s)) :=
        mul_lt_mul_of_pos_left hdiff (by norm_num)
      linarith
    have hkey : (-(87 : ℝ)) * (((38268342 : ℝ) / 100000000) * ((8305 : ℝ) / 100000) ^ 2) <
        ((3141592654 : ℝ) / 1000000000) *
          ((92387953 : ℝ) / 100000000 - (9966 : ℝ) / 10000) := by norm_num
    linarith
  · rw [div_lt_iff₀ hdenpos]
    have hsl2u : Real.sin (π * s) ^ 2 < ((8321 : ℝ) / 100000) ^ 2 := by
      have h := mul_lt_mul hwu hwu.le hslpos (by linarith [hwu])
      linarith
    have hdenu : Real.sin (π / 8) * Real.sin (π * s) ^ 2 <
        (38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000) ^ 2 := by
      have h := mul_lt_mul hs8u hsl2u.le hs8pos2 (by norm_num : (0 : ℝ) ≤ (38268344 : ℝ) / 100000000)
      linarith
    have hdiffu : Real.cos (π / 8) - Real.cos (π * s) <
        (92387954 : ℝ) / 100000000 - (9965 : ℝ) / 10000 := by linarith
    have hpi1 : (3141592653 : ℝ) / 1000000000 < π := by linarith [hp.1]
    have hnumup : π * (Real.cos (π / 8) - Real.cos (π * s)) <
        ((3141592653 : ℝ) / 1000000000) *
          ((92387954 : ℝ) / 100000000 - (9965 : ℝ) / 10000) := by
      have hnegd : Real.cos (π / 8) - Real.cos (π * s) < 0 := by linarith
      have h1 : π * (Real.cos (π / 8) - Real.cos (π * s)) <
          ((3141592653 : ℝ) / 1000000000) * (Real.cos (π / 8) - Real.cos (π * s)) := by
        exact mul_lt_mul_of_neg_right hpi1 hnegd
      have h2 : ((3141592653 : ℝ) / 1000000000) * (Real.cos (π / 8) - Real.cos (π * s)) <
          ((3141592653 : ℝ) / 1000000000) *
            ((92387954 : ℝ) / 100000000 - (9965 : ℝ) / 10000) :=
        mul_lt_mul_of_pos_left hdiffu (by norm_num)
      linarith
    have hrhs : (-(86 : ℝ)) * (((38268344 : ℝ) / 100000000) * ((8321 : ℝ) / 100000) ^ 2) <
        (-(86 : ℝ)) * (Real.sin (π / 8) * Real.sin (π * s) ^ 2) := by
      have hneg : (-(86 : ℝ)) < 0 := by norm_num
      exact mul_lt_mul_of_neg_left hdenu hneg
    have hkey : ((3141592653 : ℝ) / 1000000000) *
          ((92387954 : ℝ) / 100000000 - (9965 : ℝ) / 10000) <
        (-(86 : ℝ)) * (((38268344 : ℝ) / 100000000) * ((8321 : ℝ) / 100000) ^ 2) := by norm_num
    linarith

end CD005Scalar
