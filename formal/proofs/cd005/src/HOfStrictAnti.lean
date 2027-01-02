import PhiDerivBounds2
import CrossBranchBox
import EndpointSignsLo
import EndpointSignsHi
import Concrete
import WindowContinuity2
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

/-! ### Monotonicity of `Pval` and `c0Fun` in `s` -/

lemma Pval_in_s_strictMono {c s1 s2 : ℝ}
    (hc : c ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200))
    (hs1 : s1 ∈ Set.Icc sLo sHi) (hs2 : s2 ∈ Set.Icc sLo sHi) (h12 : s1 < s2) :
    Pval c s1 < Pval c s2 := by
  have hc_lo : -(573 : ℝ) / 10 ≤ c := by
    have h := hc.1; norm_num [ratio] at h; linarith
  have hc_hi : c ≤ -5 := by
    have h := hc.2; norm_num [ratio] at h; linarith
  have hcneg : c < -1 := by linarith
  have hAall : ∀ z ∈ Set.Icc s1 s2, Abar z < c := by
    intro z hz
    have h := (Abar_window_coarse ⟨le_trans hs1.1 hz.1, le_trans hz.2 hs2.2⟩).2
    have h2 := hc.1; norm_num [ratio] at h2
    linarith
  have hsub : Set.Icc s1 s2 ⊆ Set.Icc sLo sHi := fun z hz =>
    ⟨le_trans hs1.1 hz.1, le_trans hz.2 hs2.2⟩
  have hcont : ContinuousOn (fun z => Pval c z) (Set.Icc s1 s2) :=
    continuousOn_Pval_in_s_of_subset c hsub hAall hcneg
  have hderiv : ∀ x ∈ Set.Ioo s1 s2,
      HasDerivAt (fun z => Pval c z) (IsS c x - JsS c x) x := by
    intro x hx
    exact hasDerivAt_Pval_fixed c x
      ⟨lt_of_le_of_lt hs1.1 hx.1, lt_of_lt_of_le hx.2 hs2.2⟩ hc_lo hc_hi
  have hL : ∀ x ∈ Set.Ioo s1 s2, (13 : ℝ) ≤ IsS c x - JsS c x := by
    intro x hx
    have hxw : x ∈ Set.Icc sLo sHi :=
      ⟨le_of_lt (lt_of_le_of_lt hs1.1 hx.1), le_of_lt (lt_of_lt_of_le hx.2 hs2.2)⟩
    have h1 := (IsS_c0_bounds hxw hc).1
    have h2 := (JsS_c0_bounds hxw hc).2
    linarith
  have hge := MVT_difference_ge (L := (13 : ℝ)) h12.le hcont hderiv hL
  have hpos : 0 < s2 - s1 := sub_pos.mpr h12
  have hmul : 0 < (13 : ℝ) * (s2 - s1) := by positivity
  linarith

lemma c0Fun_mono {s1 s2 : ℝ} (hs1 : s1 ∈ Set.Icc sLo sHi)
    (hs2 : s2 ∈ Set.Icc sLo sHi) (h12 : s1 ≤ s2) : c0Fun s1 ≤ c0Fun s2 := by
  rcases eq_or_lt_of_le h12 with heq | hlt
  · rw [heq]
  · by_contra hnot
    have hltc : c0Fun s2 < c0Fun s1 := lt_of_not_ge hnot
    have hc2 : c0Fun s2 ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200) := by
      have h := c0Fun_mem_ratio_window hs2
      exact ⟨le_of_lt h.1, le_of_lt h.2⟩
    have hinc := Pval_in_s_strictMono hc2 hs1 hs2 hlt
    have hP2 := (c0Fun_spec hs2).2.2
    have hinc' : Pval (c0Fun s2) s1 < 0 := by linarith
    have hA2 : Abar s1 < c0Fun s2 := by
      have h := (c0Fun_mem_ratio_window hs2).1
      have hc_low : ratio (-1043) 200 = -(1043 : ℝ) / 200 := rfl
      have hAb := (Abar_window_coarse hs1).2
      rw [hc_low] at h
      linarith
    have hP1 := (c0Fun_spec hs1)
    have hanti := Pval_strictAnti s1 hs1 hA2 hP1.2.1 hltc
    rw [hP1.2.2] at hanti
    linarith

/-! ### Continuity and MVT helpers for `Phi` at fixed `c` -/

lemma continuousOn_Phi_fixed {c s1 s2 : ℝ} (hs1 : s1 ∈ Set.Icc sLo sHi)
    (hs2 : s2 ∈ Set.Icc sLo sHi) (h12 : s1 ≤ s2) (hcneg : c < -1)
    (hA : ∀ z ∈ Set.Icc s1 s2, Abar z < c) :
    ContinuousOn (fun z => PhiOf Is Js c z) (Set.Icc s1 s2) := by
  have hsub : Set.Icc s1 s2 ⊆ Set.Icc sLo sHi := fun z hz =>
    ⟨le_trans hs1.1 hz.1, le_trans hz.2 hs2.2⟩
  have hIcont := continuousOn_Is_in_s_of_subset c hsub hA hcneg
  have hJcont := continuousOn_Js_in_s_of_subset c hsub hA hcneg
  have hIpos : ∀ z ∈ Set.Icc s1 s2, 0 < Is c z := by
    intro z hz
    exact Is_pos (hA z hz) hcneg
  unfold PhiOf
  exact hJcont.div hIcont.sqrt (fun z hz => (Real.sqrt_pos.mpr (hIpos z hz)).ne')

lemma cStarRange_of_branchStar {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    branchStar s ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10) :=
  branchStar_mem_full hs

/-! ### Envelope difference bounds for the two branches -/

lemma PhiStar_diff_le {s1 s2 : ℝ} (hs1 : s1 ∈ Set.Icc sLo sHi)
    (hs2 : s2 ∈ Set.Icc sLo sHi) (h12 : s1 ≤ s2) :
    PhiOf Is Js (branchStar s2) s2 - PhiOf Is Js (branchStar s1) s1
      ≤ (-135 : ℝ) / 10 * (s2 - s1) := by
  have hc2 : branchStar s2 ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10) :=
    cStarRange_of_branchStar hs2
  have hc2_lo : -(573 : ℝ) / 10 ≤ branchStar s2 := by
    have h := hc2.1; norm_num [ratio] at h; linarith
  have hc2_hi : branchStar s2 ≤ -5 := by
    have h := hc2.2; norm_num [ratio] at h; linarith
  have hc2neg : branchStar s2 < -1 := by linarith
  have hAall : ∀ z ∈ Set.Icc s1 s2, Abar z < branchStar s2 := by
    intro z hz
    have h := (Abar_window_coarse ⟨le_trans hs1.1 hz.1, le_trans hz.2 hs2.2⟩).2
    linarith
  have hcont := continuousOn_Phi_fixed hs1 hs2 h12 hc2neg hAall
  have hderiv : ∀ x ∈ Set.Ioo s1 s2,
      HasDerivAt (fun z => PhiOf Is Js (branchStar s2) z) (dPhiS (branchStar s2) x) x := by
    intro x hx
    exact hasDerivAt_Phi_fixed (branchStar s2) x
      ⟨lt_of_le_of_lt hs1.1 hx.1, lt_of_lt_of_le hx.2 hs2.2⟩ hc2_lo hc2_hi
  have hdiff : PhiOf Is Js (branchStar s2) s2 - PhiOf Is Js (branchStar s2) s1
      ≤ (-135 : ℝ) / 10 * (s2 - s1) :=
    MVT_difference_le (U := (-135 : ℝ) / 10) h12 hcont hderiv (fun x hx => by
      have hxw : x ∈ Set.Icc sLo sHi :=
        ⟨le_of_lt (lt_of_le_of_lt hs1.1 hx.1), le_of_lt (lt_of_lt_of_le hx.2 hs2.2)⟩
      exact dPhiS_star_le hxw hc2)
  -- compare with value at `branchStar s1`
  have hmono := obligationMonotonicity_of_uniformNSigns uniformNSigns
  obtain ⟨hup1, hdown, _⟩ := hmono
  have hc2_le : PhiOf Is Js (branchStar s2) s1 ≤ PhiOf Is Js (branchStar s1) s1 := by
    have hA_s1 : Abar s1 ≤ branchStar s2 := by
      have h := (Abar_window_coarse hs1).2
      have h2 : -(573 : ℝ) / 10 ≤ branchStar s2 := hc2_lo
      linarith
    by_cases hle : branchStar s2 ≤ branchStar s1
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact (hup1 s1 hs1 (branchStar s2) (branchStar s1) hA_s1 hlt le_rfl).le
    · have hlt : branchStar s1 < branchStar s2 := lt_of_not_ge hle
      have hmin : branchStar s2 ≤ branchMin s1 := by
        have hminlow : (-133 : ℝ) / 10 ≤ branchMin s1 := by
          have h := (branchMin_spec hs1).1.1
          norm_num [ratio] at h
          linarith
        have hcu : branchStar s2 ≤ (-568 : ℝ) / 10 := by
          have h := hc2.2
          norm_num [ratio] at h
          linarith
        linarith
      exact (hdown s1 hs1 (branchStar s1) (branchStar s2) le_rfl hlt hmin).le
  have hsplit : PhiOf Is Js (branchStar s2) s2 - PhiOf Is Js (branchStar s1) s1
      = (PhiOf Is Js (branchStar s2) s2 - PhiOf Is Js (branchStar s2) s1) +
        (PhiOf Is Js (branchStar s2) s1 - PhiOf Is Js (branchStar s1) s1) := by ring
  rw [hsplit]
  linarith [hdiff, hc2_le]

lemma Phi0_diff_ge {s1 s2 : ℝ} (hs1 : s1 ∈ Set.Icc sLo sHi)
    (hs2 : s2 ∈ Set.Icc sLo sHi) (h12 : s1 ≤ s2) :
    (-126 : ℝ) / 10 * (s2 - s1)
      ≤ PhiOf Is Js (c0Fun s2) s2 - PhiOf Is Js (c0Fun s1) s1 := by
  set c01 : ℝ := c0Fun s1 with hc01def
  have hc01 : c01 ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200) := by
    have h := c0Fun_mem_ratio_window hs1
    exact ⟨le_of_lt h.1, le_of_lt h.2⟩
  have hc_lo : -(573 : ℝ) / 10 ≤ c01 := by
    have h := hc01.1; norm_num [ratio] at h; linarith
  have hc_hi : c01 ≤ -5 := by
    have h := hc01.2; norm_num [ratio] at h; linarith
  have hcneg : c01 < -1 := by linarith
  have hc01low : (-1043 : ℝ) / 200 ≤ c01 := by
    rw [hc01def]
    have h := (c0Fun_mem_ratio_window hs1).1
    norm_num [ratio] at h
    linarith
  have hAall : ∀ z ∈ Set.Icc s1 s2, Abar z < c01 := by
    intro z hz
    have h := (Abar_window_coarse ⟨le_trans hs1.1 hz.1, le_trans hz.2 hs2.2⟩).2
    linarith
  have hcont := continuousOn_Phi_fixed hs1 hs2 h12 hcneg hAall
  have hderiv : ∀ x ∈ Set.Ioo s1 s2,
      HasDerivAt (fun z => PhiOf Is Js c01 z) (dPhiS c01 x) x := by
    intro x hx
    exact hasDerivAt_Phi_fixed c01 x
      ⟨lt_of_le_of_lt hs1.1 hx.1, lt_of_lt_of_le hx.2 hs2.2⟩ hc_lo hc_hi
  have hdiff : (-126 : ℝ) / 10 * (s2 - s1)
      ≤ PhiOf Is Js c01 s2 - PhiOf Is Js c01 s1 :=
    MVT_difference_ge (L := (-126 : ℝ) / 10) h12 hcont hderiv (fun x hx => by
      have hxw : x ∈ Set.Icc sLo sHi :=
        ⟨le_of_lt (lt_of_le_of_lt hs1.1 hx.1), le_of_lt (lt_of_lt_of_le hx.2 hs2.2)⟩
      exact dPhiS_c0_ge hxw hc01)
  have hmono := obligationMonotonicity_of_uniformNSigns uniformNSigns
  obtain ⟨_, _, hup2⟩ := hmono
  have hmono_le : PhiOf Is Js c01 s2 ≤ PhiOf Is Js (c0Fun s2) s2 := by
    have hc0le : c01 ≤ c0Fun s2 := c0Fun_mono hs1 hs2 h12
    rcases eq_or_lt_of_le hc0le with heq | hlt
    · rw [heq]
    · have hmin_le : branchMin s2 ≤ c01 := by
        have hminup : branchMin s2 ≤ (-126 : ℝ) / 10 := by
          have h := (branchMin_spec hs2).1.2
          norm_num [ratio] at h
          linarith
        have hc0low : (-126 : ℝ) / 10 < c01 := by
          linarith
        linarith
      exact (hup2 s2 hs2 c01 (c0Fun s2) hmin_le hlt le_rfl).le
  have hsplit : PhiOf Is Js (c0Fun s2) s2 - PhiOf Is Js (c0Fun s1) s1
      = (PhiOf Is Js (c0Fun s2) s2 - PhiOf Is Js c01 s2) +
        (PhiOf Is Js c01 s2 - PhiOf Is Js c01 s1) := by
    rw [hc01def]; ring
  rw [hsplit]
  have hnonneg : 0 ≤ PhiOf Is Js (c0Fun s2) s2 - PhiOf Is Js c01 s2 := by linarith [hmono_le]
  linarith [hdiff, hnonneg]

lemma HOf_strictAntiOn :
    StrictAntiOn (fun s => HOf Is Js branchStar c0Fun s) (Set.Icc sLo sHi) := by
  intro s1 hs1 s2 hs2 h12
  have hstar := PhiStar_diff_le hs1 hs2 h12.le
  have hzero := Phi0_diff_ge hs1 hs2 h12.le
  have hΔ : 0 < s2 - s1 := sub_pos.mpr h12
  have hneg := neg_le_neg hzero
  have hsum := add_le_add hstar hneg
  have hbound : HOf Is Js branchStar c0Fun s2 - HOf Is Js branchStar c0Fun s1
      ≤ ((-135 : ℝ) / 10) * (s2 - s1) + -(((-126 : ℝ) / 10) * (s2 - s1)) := by
    unfold HOf
    have hval : (PhiOf Is Js (branchStar s2) s2 - PhiOf Is Js (c0Fun s2) s2) -
        (PhiOf Is Js (branchStar s1) s1 - PhiOf Is Js (c0Fun s1) s1)
        = (PhiOf Is Js (branchStar s2) s2 - PhiOf Is Js (branchStar s1) s1) +
          -(PhiOf Is Js (c0Fun s2) s2 - PhiOf Is Js (c0Fun s1) s1) := by ring
    rw [hval]
    exact hsum
  have hnegval : ((-135 : ℝ) / 10) * (s2 - s1) + -(((-126 : ℝ) / 10) * (s2 - s1))
      = (-9 : ℝ) / 10 * (s2 - s1) := by ring
  have hnegcoef : (-9 : ℝ) / 10 * (s2 - s1) < 0 := by
    exact mul_neg_of_neg_of_pos (by norm_num) hΔ
  have h1 : HOf Is Js branchStar c0Fun s2 - HOf Is Js branchStar c0Fun s1
      ≤ (-9 : ℝ) / 10 * (s2 - s1) := by
    calc HOf Is Js branchStar c0Fun s2 - HOf Is Js branchStar c0Fun s1
        ≤ ((-135 : ℝ) / 10) * (s2 - s1) + -(((-126 : ℝ) / 10) * (s2 - s1)) := hbound
      _ = (-9 : ℝ) / 10 * (s2 - s1) := hnegval
  linarith [h1, hnegcoef]

theorem obligationCrossing_branchStar : ObligationCrossing branchStar c0Fun := by
  have hsLo : sLo ∈ Set.Icc sLo sHi := ⟨le_rfl, sLo_lt_sHi.le⟩
  have hsHi : sHi ∈ Set.Icc sLo sHi := ⟨sLo_lt_sHi.le, le_rfl⟩
  have hpos : 0 < HOf Is Js branchStar c0Fun sLo := HOf_sLo_pos
  have hneg : HOf Is Js branchStar c0Fun sHi < 0 := HOf_sHi_neg
  have hanti := HOf_strictAntiOn
  obtain ⟨s0, hs0, hzero⟩ :=
    exists_HOf_zero_of_sign_change hsLo hsHi sLo_lt_sHi.le hpos hneg
  have hs0lo : sLo < s0 := by
    rcases hs0.1.eq_or_lt with heq | hlt
    · rw [← heq] at hzero
      linarith
    · exact hlt
  have hs0hi : s0 < sHi := by
    rcases hs0.2.eq_or_lt with heq | hlt
    · rw [heq] at hzero
      linarith
    · exact hlt
  refine ⟨s0, hs0lo, hs0hi, hzero, 1, by norm_num, ?_, ?_⟩
  · intro t htlo hts0 hδ
    have htmem : t ∈ Set.Icc sLo sHi := ⟨htlo, le_trans hts0.le hs0.2⟩
    have h := hanti htmem ⟨hs0lo.le, hs0hi.le⟩ hts0
    dsimp only at h
    rw [hzero] at h
    exact h
  · intro t hs0t hthi hδ
    have htmem : t ∈ Set.Icc sLo sHi := ⟨le_trans hs0.1 hs0t.le, hthi⟩
    have h := hanti ⟨hs0lo.le, hs0hi.le⟩ htmem hs0t
    dsimp only at h
    rw [hzero] at h
    exact h

end CD005Crossing
