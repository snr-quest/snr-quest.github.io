import DerivCert
import EndpointSignsBase
import WindowReduction
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval CD005Crossing

namespace CD005Crossing

/-! ### Rational bounds from the derivative integral boxes -/

lemma IsS_star_bounds {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10)) :
    (1228 : ℝ) / 10 ≤ IsS c s ∧ IsS c s ≤ 136 := by
  have hcb := cStarRange_sound hc
  have hA := AWindowBox_sound hs
  have hc2 : c ≤ -2 := by
    have h := hc.2
    norm_num [ratio] at h
    linarith
  have hcA : 1 ≤ c - Abar s := by
    have h := hc.1
    norm_num [ratio] at h
    have hAc := Abar_window_coarse hs
    linarith [hAc.2]
  have hb := IsS_bounds (N := 128) (by norm_num) hs hcb hA hc2 hcA
  refine ⟨?_, ?_⟩
  · have h1 : (1228 : ℝ) / 10 ≤ qval (IsSTotalBox 128 cStarRange AWindowBox).1 := by
      apply rat_le_qval (by norm_num)
      simpa [mul_comm] using IsS_star_cert.1
    exact le_trans h1 hb.1
  · have h1 : qval (IsSTotalBox 128 cStarRange AWindowBox).2 ≤ (136 : ℝ) := by
      have := qval_le_rat (a := (IsSTotalBox 128 cStarRange AWindowBox).2)
        (p := 136) (q := 1) (by norm_num) (by simpa using IsS_star_cert.2)
      simpa using this
    exact le_trans hb.2 h1

lemma JsS_star_bounds {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10)) :
    (-894 : ℝ) / 100 ≤ JsS c s ∧ JsS c s ≤ (-85 : ℝ) / 10 := by
  have hcb := cStarRange_sound hc
  have hA := AWindowBox_sound hs
  have hR := RWindowBox_sound hs
  have hc2 : c ≤ -2 := by
    have h := hc.2; norm_num [ratio] at h; linarith
  have hcA : 1 ≤ c - Abar s := by
    have h := hc.1; norm_num [ratio] at h
    have hAc := Abar_window_coarse hs
    linarith [hAc.2]
  have hb := JsS_bounds (N := 128) (by norm_num) hs hcb hA hR hc2 hcA
  refine ⟨?_, ?_⟩
  · have h1 : (-894 : ℝ) / 100 ≤ qval (JsSTotalBox 128 cStarRange AWindowBox RWindowBox).1 := by
      apply rat_le_qval (by norm_num)
      simpa [mul_comm] using JsS_star_cert.1
    exact le_trans h1 hb.1
  · have h1 : qval (JsSTotalBox 128 cStarRange AWindowBox RWindowBox).2 ≤ (-85 : ℝ) / 10 := by
      apply qval_le_rat (by norm_num)
      simpa [mul_comm] using JsS_star_cert.2
    exact le_trans hb.2 h1

lemma IsS_c0_bounds {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200)) :
    (988 : ℝ) / 100 ≤ IsS c s ∧ IsS c s ≤ (1012 : ℝ) / 100 := by
  have hcb := cC0Range_sound hc
  have hA := AWindowBox_sound hs
  have hc2 : c ≤ -2 := by
    have h := hc.2; norm_num [ratio] at h; linarith
  have hcA : 1 ≤ c - Abar s := by
    have h := hc.1; norm_num [ratio] at h
    have hAc := Abar_window_coarse hs
    linarith [hAc.2]
  have hb := IsS_bounds (N := 128) (by norm_num) hs hcb hA hc2 hcA
  refine ⟨?_, ?_⟩
  · have h1 : (988 : ℝ) / 100 ≤ qval (IsSTotalBox 128 cC0Range AWindowBox).1 := by
      apply rat_le_qval (by norm_num)
      simpa [mul_comm] using IsS_c0_cert.1
    exact le_trans h1 hb.1
  · have h1 : qval (IsSTotalBox 128 cC0Range AWindowBox).2 ≤ (1012 : ℝ) / 100 := by
      apply qval_le_rat (by norm_num)
      simpa [mul_comm] using IsS_c0_cert.2
    exact le_trans hb.2 h1

lemma JsS_c0_bounds {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200)) :
    (-386 : ℝ) / 100 ≤ JsS c s ∧ JsS c s ≤ (-366 : ℝ) / 100 := by
  have hcb := cC0Range_sound hc
  have hA := AWindowBox_sound hs
  have hR := RWindowBox_sound hs
  have hc2 : c ≤ -2 := by
    have h := hc.2; norm_num [ratio] at h; linarith
  have hcA : 1 ≤ c - Abar s := by
    have h := hc.1; norm_num [ratio] at h
    have hAc := Abar_window_coarse hs
    linarith [hAc.2]
  have hb := JsS_bounds (N := 128) (by norm_num) hs hcb hA hR hc2 hcA
  refine ⟨?_, ?_⟩
  · have h1 : (-386 : ℝ) / 100 ≤ qval (JsSTotalBox 128 cC0Range AWindowBox RWindowBox).1 := by
      apply rat_le_qval (by norm_num)
      simpa [mul_comm] using JsS_c0_cert.1
    exact le_trans h1 hb.1
  · have h1 : qval (JsSTotalBox 128 cC0Range AWindowBox RWindowBox).2 ≤ (-366 : ℝ) / 100 := by
      apply qval_le_rat (by norm_num)
      simpa [mul_comm] using JsS_c0_cert.2
    exact le_trans hb.2 h1

/-! ### Uniform `Is` and `Js` bounds -/

lemma MVT_difference_le {f f' : ℝ → ℝ} {a b U : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hU : ∀ x ∈ Set.Ioo a b, f' x ≤ U) :
    f b - f a ≤ U * (b - a) := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst heq; simp
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hsl : f b - f a = f' ξ * (b - a) := by
      rw [hξeq]; field_simp [sub_ne_zero.mpr hlt.ne']
    rw [hsl]
    exact mul_le_mul_of_nonneg_right (hU ξ hξ) (sub_pos.mpr hlt).le

lemma MVT_difference_ge {f f' : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hL : ∀ x ∈ Set.Ioo a b, L ≤ f' x) :
    L * (b - a) ≤ f b - f a := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst heq; simp
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hsl : f b - f a = f' ξ * (b - a) := by
      rw [hξeq]; field_simp [sub_ne_zero.mpr hlt.ne']
    rw [hsl]
    exact mul_le_mul_of_nonneg_right (hL ξ hξ) (sub_pos.mpr hlt).le

end CD005Crossing
