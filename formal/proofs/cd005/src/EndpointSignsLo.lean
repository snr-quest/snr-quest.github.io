import EndpointSignsBase
import EndpointBoxSLo
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval CD005Crossing

namespace CD005Crossing

lemma HOf_sLo_pos : 0 < HOf Is Js branchStar c0Fun sLo := by
  have hs : sLo ∈ Set.Icc sLo sHi := ⟨le_rfl, sLo_lt_sHi.le⟩
  have hA : Sound ATightBox (Abar sLo) := ATightBox_sound
  have hR : Sound RTightBox (Rbar sLo) := RTightBox_sound
  have hcRef : Sound cbRef (ratio (-571) 10) := by
    simpa [cbRef, ratio] using (ratBox_sound (p := -571) (q := 10) (by norm_num))
  have hAcoarse := Abar_window_coarse hs
  have hAlt_ref : Abar sLo < ratio (-571) 10 := by
    norm_num [ratio]; linarith [hAcoarse.2]
  have hcneg_ref : ratio (-571) 10 < -1 := by norm_num [ratio]
  have hRtwo : (2 : ℝ) ≤ Rbar sLo := (Rbar_window_lower hs).le
  have hRle : Rbar sLo ≤ (5 : ℝ) / 2 := (Rbar_window_coarse hs).le
  have hR1 : 1 < Rbar sLo := by linarith
  have hca_ref : 1 ≤ qval cbRef.1 - qval ATightBox.2 := by
    apply qval_diff_ge_one
    decide +kernel
  -- `Nperiod (-571/10) sLo < 0`
  have hNbox : Sound (NBoxA 128 cbRef ATightBox RTightBox)
      (Nperiod (ratio (-571) 10) sLo) :=
    NBoxA_sound_of_box (N := 128) (by norm_num) hcRef hA hR hAlt_ref hcneg_ref hRtwo hRle hca_ref
  have hNneg : Nperiod (ratio (-571) 10) sLo < 0 := by
    apply nperiod_neg_of_NBoxA hNbox
    rw [(N_sLo_val).2]
    norm_num
  -- `branchStar sLo < -571/10`
  have hspec := branchStar_spec hs
  have hstar_lt : branchStar sLo < ratio (-571) 10 :=
    branchStar_lt_ref_of_Nneg hs hNneg
  have hstar_mem : branchStar sLo ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10) := hspec.1
  have hstar_root : Nperiod (branchStar sLo) sLo = 0 := hspec.2
  have hAstar : Abar sLo < branchStar sLo := (branch_order hs).1
  have hbneg1 : ratio (-571) 10 < -1 := by norm_num [ratio]
  have hantiN := branchStar_strictAnti hs
  have hNsign : ∀ c : ℝ, branchStar sLo < c → c < ratio (-571) 10 →
      Nperiod c sLo < 0 := by
    intro c h1 h2
    have hcmem : c ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10) := by
      constructor
      · exact le_trans hstar_mem.1 h1.le
      · have hup : ratio (-571) 10 ≤ ratio (-566) 10 := by norm_num [ratio]
        exact le_trans h2.le hup
    have h := hantiN hstar_mem hcmem h1
    dsimp only at h
    rw [hstar_root] at h
    exact h
  have hantiPhi : StrictAntiOn (fun c : ℝ => PhiOf Is Js c sLo)
      (Set.Icc (branchStar sLo) (ratio (-571) 10)) :=
    Phi_strictAnti_Icc_of_sign hs hstar_lt hAstar hbneg1 hNsign
  have hPhiRef_lt_PhiStar : PhiOf Is Js (ratio (-571) 10) sLo
      < PhiOf Is Js (branchStar sLo) sLo :=
    hantiPhi ⟨le_rfl, le_of_lt hstar_lt⟩ ⟨le_of_lt hstar_lt, le_rfl⟩ hstar_lt
  -- boxes at `-571/10` for `Js` and `Is`
  have hJbox : Sound (JcosAffineTotalBox 128 cbRef ATightBox RTightBox)
      (Js (ratio (-571) 10) sLo) :=
    Js_affine_bounds_of_domain (N := 128) (by norm_num) hcRef hA hR
      hAlt_ref hcneg_ref hRtwo hRle
  have hJs_ge : qval 1713411212138128 ≤ Js (ratio (-571) 10) sLo := by
    rw [← (J128_sLo_val).1]
    exact hJbox.1
  have hIbox : Sound (ITotalBox 512 cbRef ATightBox) (Is (ratio (-571) 10) sLo) :=
    IBox_sound_of_box (N := 512) (by norm_num) hcRef hA hAlt_ref hcneg_ref hca_ref
  have hIs_le : Is (ratio (-571) 10) sLo ≤ qval 5086955477116502 := by
    rw [← (I512_sLo_val).2]
    exact hIbox.2
  -- localization of `c0Fun sLo`
  have hcLoL : Sound cbC0LoL (ratio (-51909) 10000) := by
    simpa [cbC0LoL, ratio] using (ratBox_sound (p := -51909) (q := 10000) (by norm_num))
  have hcLoU : Sound cbC0LoU (ratio (-51907) 10000) := by
    simpa [cbC0LoU, ratio] using (ratBox_sound (p := -51907) (q := 10000) (by norm_num))
  have hAltLoL : Abar sLo < ratio (-51909) 10000 := by
    norm_num [ratio]; linarith [hAcoarse.2]
  have hAltLoU : Abar sLo < ratio (-51907) 10000 := by
    norm_num [ratio]; linarith [hAcoarse.2]
  have hcnegLoL : ratio (-51909) 10000 < -1 := by norm_num [ratio]
  have hcnegLoU : ratio (-51907) 10000 < -1 := by norm_num [ratio]
  have hcaLoL : 1 ≤ qval cbC0LoL.1 - qval ATightBox.2 := by
    apply qval_diff_ge_one
    decide +kernel
  have hcaLoU : 1 ≤ qval cbC0LoU.1 - qval ATightBox.2 := by
    apply qval_diff_ge_one
    decide +kernel
  have hPLLbox : Sound (PvalBoxA 192 cbC0LoL ATightBox RTightBox)
      (Pval (ratio (-51909) 10000) sLo) :=
    PvalBoxA_sound_of_box (N := 192) (by norm_num) hcLoL hA hR
      hAltLoL hcnegLoL hRtwo hRle hcaLoL
  have hPLUbox : Sound (PvalBoxA 192 cbC0LoU ATightBox RTightBox)
      (Pval (ratio (-51907) 10000) sLo) :=
    PvalBoxA_sound_of_box (N := 192) (by norm_num) hcLoU hA hR
      hAltLoU hcnegLoU hRtwo hRle hcaLoU
  have hPLL : 0 < Pval (ratio (-51909) 10000) sLo := by
    apply pval_pos_of_PvalBoxA hPLLbox
    rw [(P_Lo_L_val).1]
    norm_num
  have hPLU : Pval (ratio (-51907) 10000) sLo < 0 := by
    apply pval_neg_of_PvalBoxA hPLUbox
    rw [(P_Lo_U_val).2]
    norm_num
  have hc0 := c0Fun_spec hs
  have hc0_gt : ratio (-51909) 10000 < c0Fun sLo := by
    rcases lt_trichotomy (c0Fun sLo) (ratio (-51909) 10000) with hlt | heq | hgt
    · have h := Pval_strictAnti sLo hs hc0.1 hcnegLoL hlt
      rw [hc0.2.2] at h
      linarith
    · rw [← heq] at hPLL
      rw [hc0.2.2] at hPLL
      exfalso; exact lt_irrefl 0 hPLL
    · exact hgt
  have hc0_lt : c0Fun sLo < ratio (-51907) 10000 := by
    rcases lt_trichotomy (c0Fun sLo) (ratio (-51907) 10000) with hlt | heq | hgt
    · exact hlt
    · rw [← heq] at hPLU
      rw [hc0.2.2] at hPLU
      exfalso; exact lt_irrefl 0 hPLU
    · have h := Pval_strictAnti sLo hs hAltLoU hc0.2.1 hgt
      rw [hc0.2.2] at h
      linarith
  -- upper bound for `Is (c0Fun sLo) sLo`
  have hI0box : Sound (ITotalBox 128 cbC0LoL ATightBox)
      (Is (ratio (-51909) 10000) sLo) :=
    IBox_sound_of_box (N := 128) (by norm_num) hcLoL hA hAltLoL hcnegLoL hcaLoL
  have hI0_le : Is (c0Fun sLo) sLo ≤ qval 577105632061209 := by
    have hantiIs := Is_strictAnti_Icc_Abar_c0 hs
    have hmem_c0 : c0Fun sLo ∈ Set.Icc (Abar sLo) (c0Fun sLo) := ⟨hc0.1.le, le_rfl⟩
    have hmem_L : ratio (-51909) 10000 ∈ Set.Icc (Abar sLo) (c0Fun sLo) :=
      ⟨hAltLoL.le, hc0_gt.le⟩
    have hltIs : Is (c0Fun sLo) sLo < Is (ratio (-51909) 10000) sLo :=
      hantiIs hmem_L hmem_c0 hc0_gt
    have hbox := hI0box.2
    rw [(I0_Lo_L_val).2] at hbox
    linarith
  -- squared comparison `Phi(c0) < Phi(-571/10)`
  have hcertInt : (577105632061209 : Int) * 5086955477116502
      < (1713411212138128 : Int) * 1713411212138128 := by
    decide +kernel
  have hprod : qval 577105632061209 * qval 5086955477116502
      < (qval 1713411212138128) ^ 2 :=
    qval_cert_sLo hcertInt
  have hJlo_pos : 0 < qval 1713411212138128 := qval_gt_of_int (by norm_num)
  have hI0hi_pos : 0 < qval 577105632061209 := qval_gt_of_int (by norm_num)
  have hIsRef_pos : 0 < Is (ratio (-571) 10) sLo := Is_pos hAlt_ref hcneg_ref
  have hJsRef_pos : 0 < Js (ratio (-571) 10) sLo := Js_pos hAlt_ref hcneg_ref hR1
  have hI0_pos : 0 < Is (c0Fun sLo) sLo := Is_pos hc0.1 hc0.2.1
  have hmul_le1 : Is (c0Fun sLo) sLo * Is (ratio (-571) 10) sLo
      ≤ qval 577105632061209 * Is (ratio (-571) 10) sLo :=
    mul_le_mul_of_nonneg_right hI0_le hIsRef_pos.le
  have hmul_le2 : qval 577105632061209 * Is (ratio (-571) 10) sLo
      ≤ qval 577105632061209 * qval 5086955477116502 :=
    mul_le_mul_of_nonneg_left hIs_le (le_of_lt hI0hi_pos)
  have hJs_sq_ge : (qval 1713411212138128) ^ 2
      ≤ (Js (ratio (-571) 10) sLo) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hJlo_pos) hJs_ge 2
  have hI0_mul_lt_js : Is (c0Fun sLo) sLo * Is (ratio (-571) 10) sLo
      < (Js (ratio (-571) 10) sLo) ^ 2 := by
    linarith [hmul_le1, hmul_le2, hprod, hJs_sq_ge]
  have hI0_lt_div : Is (c0Fun sLo) sLo
      < (Js (ratio (-571) 10) sLo) ^ 2 / Is (ratio (-571) 10) sLo :=
    (lt_div_iff₀ hIsRef_pos).mpr hI0_mul_lt_js
  have hPhi0_sq := phi0_sq_eq hs
  have hPhiRef_sq := phi_sq_eq (c := ratio (-571) 10) hIsRef_pos
  have hPhi0_pos : 0 < PhiOf Is Js (c0Fun sLo) sLo := by
    have hJ0 : Js (c0Fun sLo) sLo = Is (c0Fun sLo) sLo := by
      have hP := hc0.2.2
      unfold Pval at hP
      linarith
    unfold PhiOf
    rw [hJ0]
    exact div_pos hI0_pos (Real.sqrt_pos.mpr hI0_pos)
  have hPhiRef_pos : 0 < PhiOf Is Js (ratio (-571) 10) sLo := by
    unfold PhiOf
    exact div_pos hJsRef_pos (Real.sqrt_pos.mpr hIsRef_pos)
  have hsq_lt : (PhiOf Is Js (c0Fun sLo) sLo) ^ 2
      < (PhiOf Is Js (ratio (-571) 10) sLo) ^ 2 := by
    rw [hPhi0_sq, hPhiRef_sq]
    exact hI0_lt_div
  have hPhi0_lt_PhiRef : PhiOf Is Js (c0Fun sLo) sLo
      < PhiOf Is Js (ratio (-571) 10) sLo :=
    (sq_lt_sq₀ (le_of_lt hPhi0_pos) (le_of_lt hPhiRef_pos)).mp hsq_lt
  unfold HOf
  linarith [hPhi0_lt_PhiRef, hPhiRef_lt_PhiStar]

end CD005Crossing
