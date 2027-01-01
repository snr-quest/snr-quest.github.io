import UniformIJ2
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

lemma ratio_c0_L : ratio (-1043) 200 = ratio (-5215) 1000 := by norm_num [ratio]
lemma ratio_c0_R : ratio (-1033) 200 = ratio (-5165) 1000 := by norm_num [ratio]

lemma Is_c0_uniform {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200)) :
    (509 : ℝ) / 1000 ≤ Is c s ∧ Is c s ≤ (516 : ℝ) / 1000 := by
  have hc_lo : -(573 : ℝ) / 10 ≤ c := by
    have h := hc.1; norm_num [ratio] at h; linarith
  have hc_hi : c ≤ -5 := by
    have h := hc.2; norm_num [ratio] at h; linarith
  have hcneg : c < -1 := by linarith
  have hAall : ∀ z ∈ Set.Icc sLo sHi, Abar z < c := by
    intro z hz; have h := (Abar_window_coarse hz).2
    have h2 := hc.1; norm_num [ratio] at h2; linarith
  have hanti := Is_strictAntiOn_Icc (s := sLo) hsLo_mem
    (a := ratio (-1043) 200) (b := ratio (-1033) 200)
    (by have h := (Abar_window_coarse hsLo_mem).2; norm_num [ratio]; linarith)
    (by norm_num [ratio])
  have hL_mem : ratio (-1043) 200 ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200) :=
    ⟨le_rfl, by norm_num [ratio]⟩
  have hR_mem : ratio (-1033) 200 ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200) :=
    ⟨by norm_num [ratio], le_rfl⟩
  have hsub : Set.Icc sLo s ⊆ Set.Icc sLo sHi := fun z hz => ⟨hz.1, le_trans hz.2 hs.2⟩
  have hcont : ContinuousOn (fun z => Is c z) (Set.Icc sLo s) :=
    continuousOn_Is_in_s_of_subset c hsub (fun z hz => hAall z (hsub hz)) hcneg
  have hderiv : ∀ x ∈ Set.Ioo sLo s, HasDerivAt (fun z => Is c z) (IsS c x) x := by
    intro x hx
    exact hasDerivAt_Is_in_s c x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩ hc_lo hc_hi
  have hge_raw := MVT_difference_ge (L := 0) hs.1 hcont hderiv (fun x hx => by
    have hxw : x ∈ Set.Icc sLo sHi := ⟨le_of_lt hx.1, le_of_lt (lt_of_lt_of_le hx.2 hs.2)⟩
    have h := (IsS_c0_bounds hxw hc).1
    linarith)
  have hge0 : (0 : ℝ) ≤ Is c s - Is c sLo := by
    have hz : (0 : ℝ) * (s - sLo) = 0 := by ring
    linarith
  have hle : Is c s - Is c sLo ≤ (1012 : ℝ) / 100 * (s - sLo) := by
    apply MVT_difference_le (U := (1012 : ℝ) / 100) hs.1 hcont hderiv
    intro x hx
    have hxw : x ∈ Set.Icc sLo sHi := ⟨le_of_lt hx.1, le_of_lt (lt_of_lt_of_le hx.2 hs.2)⟩
    exact (IsS_c0_bounds hxw hc).2
  have hcR_le : Is (ratio (-1033) 200) sLo ≤ Is c sLo :=
    hanti.antitoneOn hc hR_mem hc.2
  have hcL_ge : Is c sLo ≤ Is (ratio (-1043) 200) sLo :=
    hanti.antitoneOn hL_mem hc hc.1
  have hdiff := s_sub_sLo_le hs
  have h0 : 0 ≤ s - sLo := by linarith [hs.1]
  constructor
  · have hle0 : Is c sLo ≤ Is c s := sub_nonneg.mp hge0
    have hbase := Is_m5165_sLo_ge
    have hcR_le' : Is (ratio (-5165) 1000) sLo ≤ Is c sLo := by
      simpa [ratio_c0_R] using hcR_le
    exact le_trans (le_trans hbase hcR_le') hle0
  · have hmul : (1012 : ℝ) / 100 * (s - sLo) ≤ (1012 : ℝ) / 100 * (1 / 100000) :=
      mul_le_mul_of_nonneg_left hdiff (by norm_num)
    have hconst : (5155 : ℝ) / 10000 + (1012 : ℝ) / 100 * (1 / 100000) ≤ (516 : ℝ) / 1000 := by
      norm_num
    have hstep1 : Is c s ≤ Is c sLo + (1012 : ℝ) / 100 * (s - sLo) := by linarith [hle]
    have hcL_ge' : Is c sLo ≤ Is (ratio (-5215) 1000) sLo := by
      simpa [ratio_c0_L] using hcL_ge
    have hstep2 : Is c sLo + (1012 : ℝ) / 100 * (s - sLo) ≤
        Is (ratio (-5215) 1000) sLo + (1012 : ℝ) / 100 * (s - sLo) :=
      add_le_add hcL_ge' (le_refl _)
    have hstep3 : Is (ratio (-5215) 1000) sLo + (1012 : ℝ) / 100 * (s - sLo) ≤
        (5155 : ℝ) / 10000 + (1012 : ℝ) / 100 * (1 / 100000) :=
      add_le_add Is_m5215_sLo_le hmul
    exact le_trans (le_trans hstep1 hstep2) (le_trans hstep3 hconst)

lemma Js_c0_uniform {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200)) :
    (511 : ℝ) / 1000 ≤ Js c s ∧ Js c s ≤ (514 : ℝ) / 1000 := by
  have hc_lo : -(573 : ℝ) / 10 ≤ c := by
    have h := hc.1; norm_num [ratio] at h; linarith
  have hc_hi : c ≤ -5 := by
    have h := hc.2; norm_num [ratio] at h; linarith
  have hcneg : c < -1 := by linarith
  have hAall : ∀ z ∈ Set.Icc sLo sHi, Abar z < c := by
    intro z hz; have h := (Abar_window_coarse hz).2
    have h2 := hc.1; norm_num [ratio] at h2; linarith
  have hanti := Js_strictAnti_Icc (s := sLo) hsLo_mem
    (a := ratio (-1043) 200) (b := ratio (-1033) 200)
    (by have h := (Abar_window_coarse hsLo_mem).2; norm_num [ratio]; linarith)
    (by norm_num [ratio])
  have hL_mem : ratio (-1043) 200 ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200) :=
    ⟨le_rfl, by norm_num [ratio]⟩
  have hR_mem : ratio (-1033) 200 ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200) :=
    ⟨by norm_num [ratio], le_rfl⟩
  have hsub : Set.Icc sLo s ⊆ Set.Icc sLo sHi := fun z hz => ⟨hz.1, le_trans hz.2 hs.2⟩
  have hcont : ContinuousOn (fun z => Js c z) (Set.Icc sLo s) :=
    continuousOn_Js_in_s_of_subset c hsub (fun z hz => hAall z (hsub hz)) hcneg
  have hderiv : ∀ x ∈ Set.Ioo sLo s, HasDerivAt (fun z => Js c z) (JsS c x) x := by
    intro x hx
    exact hasDerivAt_Js_in_s c x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩ hc_lo hc_hi
  have hle : Js c s - Js c sLo ≤ (-366 : ℝ) / 100 * (s - sLo) := by
    apply MVT_difference_le (U := (-366 : ℝ) / 100) hs.1 hcont hderiv
    intro x hx
    have hxw : x ∈ Set.Icc sLo sHi := ⟨le_of_lt hx.1, le_of_lt (lt_of_lt_of_le hx.2 hs.2)⟩
    exact (JsS_c0_bounds hxw hc).2
  have hge : (-386 : ℝ) / 100 * (s - sLo) ≤ Js c s - Js c sLo :=
    MVT_difference_ge (L := (-386 : ℝ) / 100) hs.1 hcont hderiv (fun x hx => by
      have hxw : x ∈ Set.Icc sLo sHi := ⟨le_of_lt hx.1, le_of_lt (lt_of_lt_of_le hx.2 hs.2)⟩
      exact (JsS_c0_bounds hxw hc).1)
  have hcR_le : Js (ratio (-1033) 200) sLo ≤ Js c sLo :=
    hanti.antitoneOn hc hR_mem hc.2
  have hcL_ge : Js c sLo ≤ Js (ratio (-1043) 200) sLo :=
    hanti.antitoneOn hL_mem hc hc.1
  have hdiff := s_sub_sLo_le hs
  have h0 : 0 ≤ s - sLo := by linarith [hs.1]
  constructor
  · have hmul : (-386 : ℝ) / 100 * (1 / 100000) ≤ (-386 : ℝ) / 100 * (s - sLo) :=
      mul_le_mul_of_nonpos_left hdiff (by norm_num : (-386 : ℝ) / 100 ≤ 0)
    have hconst : (511 : ℝ) / 1000 ≤
        (5111 : ℝ) / 10000 + (-386 : ℝ) / 100 * (1 / 100000) := by norm_num
    have hstep1 : Js c sLo + (-386 : ℝ) / 100 * (s - sLo) ≤ Js c s := by linarith [hge]
    have hcR_le' : Js (ratio (-5165) 1000) sLo ≤ Js c sLo := by
      simpa [ratio_c0_R] using hcR_le
    have hstep2 : Js (ratio (-5165) 1000) sLo + (-386 : ℝ) / 100 * (s - sLo) ≤
        Js c sLo + (-386 : ℝ) / 100 * (s - sLo) := add_le_add hcR_le' (le_refl _)
    have hstep3 : (5111 : ℝ) / 10000 + (-386 : ℝ) / 100 * (1 / 100000) ≤
        Js (ratio (-5165) 1000) sLo + (-386 : ℝ) / 100 * (s - sLo) :=
      add_le_add Js_m5165_sLo_ge hmul
    have hchain : (5111 : ℝ) / 10000 + (-386 : ℝ) / 100 * (1 / 100000) ≤ Js c s :=
      le_trans (le_trans hstep3 hstep2) hstep1
    exact le_trans hconst hchain
  · have hnonpos : (-366 : ℝ) / 100 * (s - sLo) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-366 : ℝ) / 100 ≤ 0) h0
    have hstep1 : Js c s ≤ Js c sLo := by linarith [hle, hnonpos]
    have hcL_ge' : Js c sLo ≤ Js (ratio (-5215) 1000) sLo := by
      simpa [ratio_c0_L] using hcL_ge
    exact le_trans (le_trans hstep1 hcL_ge') Js_m5215_sLo_le

end CD005Crossing
