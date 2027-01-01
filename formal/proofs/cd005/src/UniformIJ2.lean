import UniformIJ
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

lemma s_sub_sLo_le : ∀ {s : ℝ}, s ∈ Set.Icc sLo sHi → s - sLo ≤ 1 / 100000 := by
  intro s hs
  have hhi : sHi - sLo = 1 / 100000 := by norm_num [sLo, sHi]
  linarith [hs.2]

lemma Is_star_uniform {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10)) :
    (449 : ℝ) / 100 ≤ Is c s ∧ Is c s ≤ (227 : ℝ) / 50 := by
  have hc_lo : -(573 : ℝ) / 10 ≤ c := by
    have h := hc.1; norm_num [ratio] at h; linarith
  have hc_hi : c ≤ -5 := by
    have h := hc.2; norm_num [ratio] at h; linarith
  have hcneg : c < -1 := by linarith
  have hAall : ∀ z ∈ Set.Icc sLo sHi, Abar z < c := by
    intro z hz
    have h := (Abar_window_coarse hz).2
    linarith
  have hanti := Is_strictAntiOn_Icc (s := sLo) hsLo_mem
    (a := ratio (-573) 10) (b := ratio (-568) 10)
    (by have h := (Abar_window_coarse hsLo_mem).2; norm_num [ratio]; linarith)
    (by norm_num [ratio])
  have hL_mem : ratio (-573) 10 ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10) :=
    ⟨le_rfl, by norm_num [ratio]⟩
  have hR_mem : ratio (-568) 10 ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10) :=
    ⟨by norm_num [ratio], le_rfl⟩
  have hsub : Set.Icc sLo s ⊆ Set.Icc sLo sHi := fun z hz => ⟨hz.1, le_trans hz.2 hs.2⟩
  have hcont : ContinuousOn (fun z => Is c z) (Set.Icc sLo s) :=
    continuousOn_Is_in_s_of_subset c hsub (fun z hz => hAall z (hsub hz)) hcneg
  have hderiv : ∀ x ∈ Set.Ioo sLo s, HasDerivAt (fun z => Is c z) (IsS c x) x := by
    intro x hx
    exact hasDerivAt_Is_in_s c x
      ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩ hc_lo hc_hi
  have hge_raw := MVT_difference_ge (L := 0) hs.1 hcont hderiv (fun x hx => by
    have hxw : x ∈ Set.Icc sLo sHi :=
      ⟨le_of_lt hx.1, le_of_lt (lt_of_lt_of_le hx.2 hs.2)⟩
    have h := (IsS_star_bounds hxw hc).1
    linarith)
  have hge0 : (0 : ℝ) ≤ Is c s - Is c sLo := by
    have hz : (0 : ℝ) * (s - sLo) = 0 := by ring
    linarith
  have hle : Is c s - Is c sLo ≤ (136 : ℝ) * (s - sLo) := by
    apply MVT_difference_le (U := 136) hs.1 hcont hderiv
    intro x hx
    have hxw : x ∈ Set.Icc sLo sHi :=
      ⟨le_of_lt hx.1, le_of_lt (lt_of_lt_of_le hx.2 hs.2)⟩
    exact (IsS_star_bounds hxw hc).2
  have hcR_le : Is (ratio (-568) 10) sLo ≤ Is c sLo :=
    hanti.antitoneOn hc hR_mem hc.2
  have hcL_ge : Is c sLo ≤ Is (ratio (-573) 10) sLo :=
    hanti.antitoneOn hL_mem hc hc.1
  have hdiff := s_sub_sLo_le hs
  have h0 : 0 ≤ s - sLo := by linarith [hs.1]
  constructor
  · have hle0 : Is c sLo ≤ Is c s := sub_nonneg.mp hge0
    exact le_trans (le_trans Is_m568_sLo_ge hcR_le) hle0
  · have hmul : (136 : ℝ) * (s - sLo) ≤ 136 * (1 / 100000) :=
      mul_le_mul_of_nonneg_left hdiff (by norm_num)
    have hconst : (4535 : ℝ) / 1000 + 136 * (1 / 100000) ≤ (227 : ℝ) / 50 := by norm_num
    have hstep1 : Is c s ≤ Is c sLo + 136 * (s - sLo) := by linarith [hle]
    have hstep2 : Is c sLo + 136 * (s - sLo) ≤
        Is (ratio (-573) 10) sLo + 136 * (s - sLo) := add_le_add hcL_ge (le_refl _)
    have hstep3 : Is (ratio (-573) 10) sLo + 136 * (s - sLo) ≤
        (4535 : ℝ) / 1000 + 136 * (1 / 100000) := add_le_add Is_m573_sLo_le hmul
    exact le_trans (le_trans hstep1 hstep2) (le_trans hstep3 hconst)

lemma Js_star_uniform {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10)) :
    (151 : ℝ) / 100 ≤ Js c s ∧ Js c s ≤ (153 : ℝ) / 100 := by
  have hc_lo : -(573 : ℝ) / 10 ≤ c := by
    have h := hc.1; norm_num [ratio] at h; linarith
  have hc_hi : c ≤ -5 := by
    have h := hc.2; norm_num [ratio] at h; linarith
  have hcneg : c < -1 := by linarith
  have hAall : ∀ z ∈ Set.Icc sLo sHi, Abar z < c := by
    intro z hz; have h := (Abar_window_coarse hz).2; linarith
  have hanti := Js_strictAnti_Icc (s := sLo) hsLo_mem
    (a := ratio (-573) 10) (b := ratio (-568) 10)
    (by have h := (Abar_window_coarse hsLo_mem).2; norm_num [ratio]; linarith)
    (by norm_num [ratio])
  have hL_mem : ratio (-573) 10 ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10) :=
    ⟨le_rfl, by norm_num [ratio]⟩
  have hR_mem : ratio (-568) 10 ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10) :=
    ⟨by norm_num [ratio], le_rfl⟩
  have hsub : Set.Icc sLo s ⊆ Set.Icc sLo sHi := fun z hz => ⟨hz.1, le_trans hz.2 hs.2⟩
  have hcont : ContinuousOn (fun z => Js c z) (Set.Icc sLo s) :=
    continuousOn_Js_in_s_of_subset c hsub (fun z hz => hAall z (hsub hz)) hcneg
  have hderiv : ∀ x ∈ Set.Ioo sLo s, HasDerivAt (fun z => Js c z) (JsS c x) x := by
    intro x hx
    exact hasDerivAt_Js_in_s c x
      ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩ hc_lo hc_hi
  have hle : Js c s - Js c sLo ≤ (-85 : ℝ) / 10 * (s - sLo) := by
    apply MVT_difference_le (U := (-85 : ℝ) / 10) hs.1 hcont hderiv
    intro x hx
    have hxw : x ∈ Set.Icc sLo sHi :=
      ⟨le_of_lt hx.1, le_of_lt (lt_of_lt_of_le hx.2 hs.2)⟩
    exact (JsS_star_bounds hxw hc).2
  have hge : (-894 : ℝ) / 100 * (s - sLo) ≤ Js c s - Js c sLo :=
    MVT_difference_ge (L := (-894 : ℝ) / 100) hs.1 hcont hderiv (fun x hx => by
      have hxw : x ∈ Set.Icc sLo sHi :=
        ⟨le_of_lt hx.1, le_of_lt (lt_of_lt_of_le hx.2 hs.2)⟩
      exact (JsS_star_bounds hxw hc).1)
  have hcR_le : Js (ratio (-568) 10) sLo ≤ Js c sLo :=
    hanti.antitoneOn hc hR_mem hc.2
  have hcL_ge : Js c sLo ≤ Js (ratio (-573) 10) sLo :=
    hanti.antitoneOn hL_mem hc hc.1
  have hdiff := s_sub_sLo_le hs
  have h0 : 0 ≤ s - sLo := by linarith [hs.1]
  constructor
  · have hmul : (-894 : ℝ) / 100 * (1 / 100000) ≤ (-894 : ℝ) / 100 * (s - sLo) :=
      mul_le_mul_of_nonpos_left hdiff (by norm_num : (-894 : ℝ) / 100 ≤ 0)
    have hconst : (151 : ℝ) / 100 ≤
        (1517 : ℝ) / 1000 + (-894 : ℝ) / 100 * (1 / 100000) := by norm_num
    have hstep1 : Js c sLo + (-894 : ℝ) / 100 * (s - sLo) ≤ Js c s := by linarith [hge]
    have hstep2 : Js (ratio (-568) 10) sLo + (-894 : ℝ) / 100 * (s - sLo) ≤
        Js c sLo + (-894 : ℝ) / 100 * (s - sLo) := add_le_add hcR_le (le_refl _)
    have hstep3 : (1517 : ℝ) / 1000 + (-894 : ℝ) / 100 * (1 / 100000) ≤
        Js (ratio (-568) 10) sLo + (-894 : ℝ) / 100 * (s - sLo) :=
      add_le_add Js_m568_sLo_ge hmul
    have hchain : (1517 : ℝ) / 1000 + (-894 : ℝ) / 100 * (1 / 100000) ≤ Js c s :=
      le_trans (le_trans hstep3 hstep2) hstep1
    exact le_trans hconst hchain
  · have hnonpos : (-85 : ℝ) / 10 * (s - sLo) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-85 : ℝ) / 10 ≤ 0) h0
    have hstep1 : Js c s ≤ Js c sLo := by linarith [hle, hnonpos]
    have hstep2 : Js c sLo ≤ Js (ratio (-573) 10) sLo := hcL_ge
    exact le_trans (le_trans hstep1 hstep2) Js_m573_sLo_le

end CD005Crossing
