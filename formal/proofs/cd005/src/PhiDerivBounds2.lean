import UniformIJ3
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

lemma div_sqrt_le_neg_rat {N I r : ℝ} (hI : 0 < I) (hNneg : N < 0)
    (hcert : r ^ 2 * I ≤ N ^ 2) : N / Real.sqrt I ≤ -r := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hI)]
  have hsquare : (r * Real.sqrt I) ^ 2 ≤ (-N) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hI.le, neg_sq]
    exact hcert
  have hle := le_of_sq_le_sq hsquare (by linarith)
  linarith

lemma neg_rat_le_div_sqrt {N I r : ℝ} (hI : 0 < I) (hr : 0 ≤ r)
    (hcert : N ^ 2 ≤ r ^ 2 * I) : -r ≤ N / Real.sqrt I := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hI)]
  have hsquare : (-N) ^ 2 ≤ (r * Real.sqrt I) ^ 2 := by
    rw [neg_sq, mul_pow, Real.sq_sqrt hI.le]
    exact hcert
  have hle := le_of_sq_le_sq hsquare (mul_nonneg hr (Real.sqrt_nonneg I))
  linarith

lemma lower_prod_div {a b d al bl dl : ℝ}
    (ha : al ≤ a) (hb : bl ≤ b) (hd : d ≤ dl)
    (hal : 0 ≤ al) (hbl : 0 ≤ bl) (hdpos : 0 < d) :
    al * bl / (2 * dl) ≤ a * b / (2 * d) := by
  have hnum : al * bl ≤ a * b :=
    mul_le_mul ha hb hbl (le_trans hal ha)
  have hc0 : 0 ≤ a * b :=
    mul_nonneg (le_trans hal ha) (le_trans hbl hb)
  have hdenpos : 0 < 2 * d := by linarith
  have hden : 2 * d ≤ 2 * dl := by linarith
  exact div_le_div₀ hc0 hnum hdenpos hden

lemma upper_prod_div {a b d au bu du : ℝ}
    (ha : a ≤ au) (hb : b ≤ bu) (hd : du ≤ d)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hdupos : 0 < du) :
    a * b / (2 * d) ≤ au * bu / (2 * du) := by
  have hnum : a * b ≤ au * bu :=
    mul_le_mul ha hb hb0 (le_trans ha0 ha)
  have hc0 : 0 ≤ au * bu :=
    mul_nonneg (le_trans ha0 ha) (le_trans hb0 hb)
  have hdenpos : 0 < 2 * du := by linarith
  have hden : 2 * du ≤ 2 * d := by linarith
  exact div_le_div₀ hc0 hnum hdenpos hden

lemma dPhiS_star_le {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10)) :
    dPhiS c s ≤ (-135 : ℝ) / 10 := by
  have hIlo := (Is_star_uniform hs hc).1
  have hIhi := (Is_star_uniform hs hc).2
  have hJlo := (Js_star_uniform hs hc).1
  have hJhi := (Js_star_uniform hs hc).2
  have hIsSlo := (IsS_star_bounds hs hc).1
  have hIsShi := (IsS_star_bounds hs hc).2
  have hJsSlo := (JsS_star_bounds hs hc).1
  have hJsShi := (JsS_star_bounds hs hc).2
  have hIpos : 0 < Is c s := by linarith
  have hprod_pos : 0 < Js c s * IsS c s / (2 * Is c s) := by
    have h1 : 0 < Js c s := by linarith
    have h2 : 0 < IsS c s := by linarith
    have h3 : 0 < 2 * Is c s := by linarith
    exact div_pos (mul_pos h1 h2) h3
  have hprod_lower : (151 : ℝ) / 100 * ((1228 : ℝ) / 10) / (2 * ((227 : ℝ) / 50)) ≤
      Js c s * IsS c s / (2 * Is c s) :=
    lower_prod_div hJlo hIsSlo hIhi (by norm_num) (by norm_num) hIpos
  set N : ℝ := JsS c s - Js c s * IsS c s / (2 * Is c s) with hNdef
  have hNle : N ≤ (-289 : ℝ) / 10 := by
    have hPnum : (-85 : ℝ) / 10 - (151 : ℝ) / 100 * ((1228 : ℝ) / 10) / (2 * ((227 : ℝ) / 50)) ≤
        (-289 : ℝ) / 10 := by norm_num
    have h1 : JsS c s - Js c s * IsS c s / (2 * Is c s) ≤
        (-85 : ℝ) / 10 - Js c s * IsS c s / (2 * Is c s) := by linarith [hJsShi]
    have h2 : (-85 : ℝ) / 10 - Js c s * IsS c s / (2 * Is c s) ≤
        (-85 : ℝ) / 10 - ((151 : ℝ) / 100 * ((1228 : ℝ) / 10) / (2 * ((227 : ℝ) / 50))) := by
      linarith [hprod_lower]
    have h3 : (-85 : ℝ) / 10 - ((151 : ℝ) / 100 * ((1228 : ℝ) / 10) / (2 * ((227 : ℝ) / 50))) ≤
        (-289 : ℝ) / 10 := hPnum
    exact le_trans h1 (le_trans h2 h3)
  have hNneg : N < 0 := by linarith
  have hNsq : ((-289 : ℝ) / 10) ^ 2 ≤ N ^ 2 := by
    nlinarith [hNle]
  have hcert : ((135 : ℝ) / 10) ^ 2 * Is c s ≤ N ^ 2 := by
    have hconst : ((135 : ℝ) / 10) ^ 2 * ((227 : ℝ) / 50) ≤ ((-289 : ℝ) / 10) ^ 2 := by
      norm_num
    have hmul : ((135 : ℝ) / 10) ^ 2 * Is c s ≤ ((135 : ℝ) / 10) ^ 2 * ((227 : ℝ) / 50) :=
      mul_le_mul_of_nonneg_left hIhi (by norm_num)
    linarith
  have hd := div_sqrt_le_neg_rat hIpos hNneg hcert
  unfold dPhiS
  simpa [hNdef, neg_div] using hd

lemma dPhiS_c0_ge {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200)) :
    (-126 : ℝ) / 10 ≤ dPhiS c s := by
  have hIlo := (Is_c0_uniform hs hc).1
  have hIhi := (Is_c0_uniform hs hc).2
  have hJlo := (Js_c0_uniform hs hc).1
  have hJhi := (Js_c0_uniform hs hc).2
  have hIsSlo := (IsS_c0_bounds hs hc).1
  have hIsShi := (IsS_c0_bounds hs hc).2
  have hJsSlo := (JsS_c0_bounds hs hc).1
  have hJsShi := (JsS_c0_bounds hs hc).2
  have hIpos : 0 < Is c s := by linarith
  have hJpos : 0 < Js c s := by linarith
  have hIsSpos : 0 < IsS c s := by linarith
  have hprod_nonneg : 0 ≤ Js c s * IsS c s / (2 * Is c s) := by
    have h1 : 0 ≤ Js c s * IsS c s := mul_nonneg hJpos.le hIsSpos.le
    have h2 : 0 < 2 * Is c s := by linarith
    exact div_nonneg h1 h2.le
  have hprod_upper : Js c s * IsS c s / (2 * Is c s) ≤
      ((514 : ℝ) / 1000) * ((1012 : ℝ) / 100) / (2 * ((509 : ℝ) / 1000)) :=
    upper_prod_div hJhi hIsShi hIlo hJpos.le hIsSpos.le (by norm_num)
  set N : ℝ := JsS c s - Js c s * IsS c s / (2 * Is c s) with hNdef
  have hNge : (-897 : ℝ) / 100 ≤ N := by
    have h1 : (-386 : ℝ) / 100 - Js c s * IsS c s / (2 * Is c s) ≤
        JsS c s - Js c s * IsS c s / (2 * Is c s) := by linarith [hJsSlo]
    have h2 : (-386 : ℝ) / 100 - ((514 : ℝ) / 1000) * ((1012 : ℝ) / 100) /
        (2 * ((509 : ℝ) / 1000)) ≤
        (-386 : ℝ) / 100 - Js c s * IsS c s / (2 * Is c s) := by linarith [hprod_upper]
    have h3 : (-897 : ℝ) / 100 ≤ (-386 : ℝ) / 100 -
        ((514 : ℝ) / 1000) * ((1012 : ℝ) / 100) / (2 * ((509 : ℝ) / 1000)) := by
      norm_num
    exact le_trans h3 (le_trans h2 h1)
  have hNnonpos : N ≤ 0 := by
    have h1 : JsS c s ≤ 0 := by linarith
    have h2 : 0 ≤ Js c s * IsS c s / (2 * Is c s) := hprod_nonneg
    linarith
  have hNabs : |N| ≤ (897 : ℝ) / 100 := abs_le.mpr ⟨by linarith [hNge], by linarith [hNnonpos]⟩
  have hNsq : N ^ 2 ≤ ((897 : ℝ) / 100) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg N) hNabs 2
    simpa [sq_abs] using h
  have hcert : N ^ 2 ≤ ((126 : ℝ) / 10) ^ 2 * Is c s := by
    have hconst : ((897 : ℝ) / 100) ^ 2 ≤ ((126 : ℝ) / 10) ^ 2 * ((509 : ℝ) / 1000) := by
      norm_num
    have hmul : ((126 : ℝ) / 10) ^ 2 * ((509 : ℝ) / 1000) ≤ ((126 : ℝ) / 10) ^ 2 * Is c s :=
      mul_le_mul_of_nonneg_left hIlo (by norm_num)
    linarith
  have hd := neg_rat_le_div_sqrt hIpos (by norm_num : (0 : ℝ) ≤ (126 : ℝ) / 10) hcert
  unfold dPhiS
  simpa [hNdef, neg_div] using hd

end CD005Crossing
