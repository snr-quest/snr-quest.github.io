import EndpointSignsBase
import EndpointBoxSHi
import CrossBranchBox
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval CD005Crossing

namespace CD005Crossing

lemma HOf_sHi_neg : HOf Is Js branchStar c0Fun sHi < 0 := by
  have hs : sHi ∈ Set.Icc sLo sHi := ⟨sLo_lt_sHi.le, le_rfl⟩
  have hA : Sound AHiTightBox (Abar sHi) := AHiTightBox_sound
  have hR : Sound RHiTightBox (Rbar sHi) := RHiTightBox_sound
  have hcRef : Sound cbRef (ratio (-571) 10) := by
    simpa [cbRef, ratio] using (ratBox_sound (p := -571) (q := 10) (by norm_num))
  have hAcoarse := Abar_window_coarse hs
  have hAlt_ref : Abar sHi < ratio (-571) 10 := by
    norm_num [ratio]; linarith [hAcoarse.2]
  have hcneg_ref : ratio (-571) 10 < -1 := by norm_num [ratio]
  have hRtwo : (2 : ℝ) ≤ Rbar sHi := (Rbar_window_lower hs).le
  have hRle : Rbar sHi ≤ (5 : ℝ) / 2 := (Rbar_window_coarse hs).le
  have hR1 : 1 < Rbar sHi := by linarith
  have hca_ref : 1 ≤ qval cbRef.1 - qval AHiTightBox.2 := by
    apply qval_diff_ge_one
    decide +kernel
  -- sign and lower bound of `Nperiod (-571/10) sHi`
  have hNbox : Sound (NBoxA 128 cbRef AHiTightBox RHiTightBox)
      (Nperiod (ratio (-571) 10) sHi) :=
    NBoxA_sound_of_box (N := 128) (by norm_num) hcRef hA hR hAlt_ref hcneg_ref hRtwo hRle hca_ref
  have hNneg : Nperiod (ratio (-571) 10) sHi < 0 := by
    apply nperiod_neg_of_NBoxA hNbox
    rw [(N_sHi_val).2]
    norm_num
  have hNbound : -qval 188530983316 ≤ Nperiod (ratio (-571) 10) sHi := by
    have h := hNbox.1
    rw [(N_sHi_val).1] at h
    have hq : qval (-188530983316 : Int) = -qval (188530983316 : Int) := by
      rw [show (-188530983316 : Int) = -(188530983316 : Int) by norm_num, qval_neg]
    rwa [hq] at h
  -- branch localization and bracket curvature bound
  have hstar_gt : ratio (-573) 10 < branchStar sHi := branchStar_gt_573 hs
  have hstar_lt : branchStar sHi < ratio (-571) 10 :=
    branchStar_lt_ref_of_Nneg hs hNneg
  have hIbox : Sound (ITotalBox 512 cbRef AHiTightBox) (Is (ratio (-571) 10) sHi) :=
    IBox_sound_of_box (N := 512) (by norm_num) hcRef hA hAlt_ref hcneg_ref hca_ref
  have hIbound : qval 5088218282276909 ≤ Is (ratio (-571) 10) sHi := by
    rw [← (I512_sHi_val).1]
    exact hIbox.1
  have hstar_le : PhiOf Is Js (branchStar sHi) sHi
      ≤ PhiOf Is Js (ratio (-571) 10) sHi
        + qval 188530983316 / (20 * qval 5088218282276909) :=
    phi_star_le_ref_add hs (Nabs := 188530983316) (Ilo := 5088218282276909)
      (by norm_num) (by decide +kernel) hstar_gt hstar_lt hNbound hIbound
  -- localization of `c0Fun sHi`
  have hcHiL : Sound cbC0HiL (ratio (-51892) 10000) := by
    simpa [cbC0HiL, ratio] using (ratBox_sound (p := -51892) (q := 10000) (by norm_num))
  have hcHiU : Sound cbC0HiU (ratio (-51887) 10000) := by
    simpa [cbC0HiU, ratio] using (ratBox_sound (p := -51887) (q := 10000) (by norm_num))
  have hAltHiL : Abar sHi < ratio (-51892) 10000 := by
    norm_num [ratio]; linarith [hAcoarse.2]
  have hAltHiU : Abar sHi < ratio (-51887) 10000 := by
    norm_num [ratio]; linarith [hAcoarse.2]
  have hcnegHiL : ratio (-51892) 10000 < -1 := by norm_num [ratio]
  have hcnegHiU : ratio (-51887) 10000 < -1 := by norm_num [ratio]
  have hcaHiL : 1 ≤ qval cbC0HiL.1 - qval AHiTightBox.2 := by
    apply qval_diff_ge_one
    decide +kernel
  have hcaHiU : 1 ≤ qval cbC0HiU.1 - qval AHiTightBox.2 := by
    apply qval_diff_ge_one
    decide +kernel
  have hPHiLbox : Sound (PvalBoxA 192 cbC0HiL AHiTightBox RHiTightBox)
      (Pval (ratio (-51892) 10000) sHi) :=
    PvalBoxA_sound_of_box (N := 192) (by norm_num) hcHiL hA hR
      hAltHiL hcnegHiL hRtwo hRle hcaHiL
  have hPHiUbox : Sound (PvalBoxA 192 cbC0HiU AHiTightBox RHiTightBox)
      (Pval (ratio (-51887) 10000) sHi) :=
    PvalBoxA_sound_of_box (N := 192) (by norm_num) hcHiU hA hR
      hAltHiU hcnegHiU hRtwo hRle hcaHiU
  have hPHiL : 0 < Pval (ratio (-51892) 10000) sHi := by
    apply pval_pos_of_PvalBoxA hPHiLbox
    rw [(P_Hi_L_val).1]
    norm_num
  have hPHiU : Pval (ratio (-51887) 10000) sHi < 0 := by
    apply pval_neg_of_PvalBoxA hPHiUbox
    rw [(P_Hi_U_val).2]
    norm_num
  have hc0 := c0Fun_spec hs
  have hc0_gt : ratio (-51892) 10000 < c0Fun sHi := by
    rcases lt_trichotomy (c0Fun sHi) (ratio (-51892) 10000) with hlt | heq | hgt
    · have h := Pval_strictAnti sHi hs hc0.1 hcnegHiL hlt
      rw [hc0.2.2] at h
      linarith
    · rw [← heq] at hPHiL
      rw [hc0.2.2] at hPHiL
      exfalso; exact lt_irrefl 0 hPHiL
    · exact hgt
  have hc0_lt : c0Fun sHi < ratio (-51887) 10000 := by
    rcases lt_trichotomy (c0Fun sHi) (ratio (-51887) 10000) with hlt | heq | hgt
    · exact hlt
    · rw [← heq] at hPHiU
      rw [hc0.2.2] at hPHiU
      exfalso; exact lt_irrefl 0 hPHiU
    · have h := Pval_strictAnti sHi hs hAltHiU hc0.2.1 hgt
      rw [hc0.2.2] at h
      linarith
  -- lower bound for `Is (c0Fun sHi) sHi`
  have hI0Ubox : Sound (ITotalBox 128 cbC0HiU AHiTightBox)
      (Is (ratio (-51887) 10000) sHi) :=
    IBox_sound_of_box (N := 128) (by norm_num) hcHiU hA hAltHiU hcnegHiU hcaHiU
  have hI0_ge : qval 576935045861758 ≤ Is (c0Fun sHi) sHi := by
    have hAa : Abar sHi < ratio (-573) 10 := by
      norm_num [ratio]; linarith [hAcoarse.2]
    have hb1 : ratio (-51887) 10000 < -1 := by norm_num [ratio]
    have hanti := Is_strictAntiOn_Icc (s := sHi) hs (a := ratio (-573) 10)
      (b := ratio (-51887) 10000) hAa hb1
    have hmem_c0 : c0Fun sHi ∈ Set.Icc (ratio (-573) 10) (ratio (-51887) 10000) := by
      constructor
      · have hlower := (c0Fun_mem_bracket hs).1
        have h1 : ratio (-573) 10 < ratio (-55) 10 := by norm_num [ratio]
        exact le_of_lt (lt_of_lt_of_le h1 hlower)
      · exact hc0_lt.le
    have hmem_b : ratio (-51887) 10000 ∈
        Set.Icc (ratio (-573) 10) (ratio (-51887) 10000) :=
      ⟨by norm_num [ratio], le_rfl⟩
    have hltIs : Is (ratio (-51887) 10000) sHi < Is (c0Fun sHi) sHi :=
      hanti hmem_c0 hmem_b hc0_lt
    have hbox := hI0Ubox.1
    rw [(I0_Hi_U_val).1] at hbox
    linarith
  -- upper bound for `Js` at `-571/10`
  have hJbox : Sound (JcosAffineTotalBox 128 cbRef AHiTightBox RHiTightBox)
      (Js (ratio (-571) 10) sHi) :=
    Js_affine_bounds_of_domain (N := 128) (by norm_num) hcRef hA hR
      hAlt_ref hcneg_ref hRtwo hRle
  have hJhi_upper : Js (ratio (-571) 10) sHi ≤ qval 1713331185948331 := by
    rw [← (J128_sHi_val).2]
    exact hJbox.2
  have hIsRef_pos : 0 < Is (ratio (-571) 10) sHi := Is_pos hAlt_ref hcneg_ref
  have hJsRef_pos : 0 < Js (ratio (-571) 10) sHi := Js_pos hAlt_ref hcneg_ref hR1
  have hIlo_pos : 0 < qval 5088218282276909 := qval_gt_of_int (by norm_num)
  have hJhi_pos : 0 < qval 1713331185948331 := qval_gt_of_int (by norm_num)
  have hNabs_pos : 0 < qval 188530983316 := qval_gt_of_int (by norm_num)
  have hIlo4 : (4 : ℝ) ≤ qval 5088218282276909 := by
    have h := qval_mono (a := (4 : Int) * SCALE) (b := 5088218282276909)
      (by decide +kernel)
    have hq4 : qval ((4 : Int) * SCALE) = (4 : ℝ) := by
      rw [qval_int_mul, qval_scale]; norm_num
    rwa [hq4] at h
  -- squared upper bound for `Phi(-571/10)`
  have hPhiRef_sq := phi_sq_eq (c := ratio (-571) 10) hIsRef_pos
  have hPhi0_sq := phi0_sq_eq hs
  have hPhi0_pos : 0 < PhiOf Is Js (c0Fun sHi) sHi := by
    have hJ0 : Js (c0Fun sHi) sHi = Is (c0Fun sHi) sHi := by
      have hP := hc0.2.2
      unfold Pval at hP
      linarith
    have hI0 : 0 < Is (c0Fun sHi) sHi := Is_pos hc0.1 hc0.2.1
    unfold PhiOf
    rw [hJ0]
    exact div_pos hI0 (Real.sqrt_pos.mpr hI0)
  have hPhiRef_pos : 0 < PhiOf Is Js (ratio (-571) 10) sHi := by
    unfold PhiOf
    exact div_pos hJsRef_pos (Real.sqrt_pos.mpr hIsRef_pos)
  have hJr_sq_le : (Js (ratio (-571) 10) sHi) ^ 2
      ≤ (qval 1713331185948331) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hJsRef_pos) hJhi_upper 2
  have hdiv1 : (Js (ratio (-571) 10) sHi) ^ 2 / Is (ratio (-571) 10) sHi
      ≤ (qval 1713331185948331) ^ 2 / Is (ratio (-571) 10) sHi :=
    div_le_div_of_nonneg_right hJr_sq_le hIsRef_pos.le
  have hdiv2 : (qval 1713331185948331) ^ 2 / Is (ratio (-571) 10) sHi
      ≤ (qval 1713331185948331) ^ 2 / qval 5088218282276909 :=
    div_le_div_of_nonneg_left (sq_nonneg _) hIlo_pos hIbound
  have hPhiRef_sq_le : (PhiOf Is Js (ratio (-571) 10) sHi) ^ 2
      ≤ (qval 1713331185948331) ^ 2 / qval 5088218282276909 := by
    rw [hPhiRef_sq]
    exact le_trans hdiv1 hdiv2
  have hsqrt2_ref : (2 : ℝ) ≤ Real.sqrt (Is (ratio (-571) 10) sHi) := by
    have h4 : (4 : ℝ) ≤ Is (ratio (-571) 10) sHi := le_trans hIlo4 hIbound
    nlinarith [Real.sq_sqrt hIsRef_pos.le, Real.sqrt_nonneg (Is (ratio (-571) 10) sHi)]
  have hPhiRef_le : PhiOf Is Js (ratio (-571) 10) sHi
      ≤ qval 1713331185948331 / 2 := by
    unfold PhiOf
    have h1 : Js (ratio (-571) 10) sHi / Real.sqrt (Is (ratio (-571) 10) sHi)
        ≤ qval 1713331185948331 / Real.sqrt (Is (ratio (-571) 10) sHi) :=
      div_le_div_of_nonneg_right hJhi_upper (Real.sqrt_nonneg _)
    have h2 : qval 1713331185948331 / Real.sqrt (Is (ratio (-571) 10) sHi)
        ≤ qval 1713331185948331 / 2 :=
      div_le_div_of_nonneg_left (le_of_lt hJhi_pos) (by norm_num) hsqrt2_ref
    linarith
  -- combine with the curvature term
  set L : ℝ := qval 188530983316 / (20 * qval 5088218282276909) with hLdef
  have hL_nonneg : 0 ≤ L := by
    rw [hLdef]
    apply div_nonneg (le_of_lt hNabs_pos)
    linarith
  have hcross : 2 * PhiOf Is Js (ratio (-571) 10) sHi * L
      ≤ qval 1713331185948331 * L := by
    have h2 : 2 * PhiOf Is Js (ratio (-571) 10) sHi ≤ qval 1713331185948331 := by
      calc
        2 * PhiOf Is Js (ratio (-571) 10) sHi
            = PhiOf Is Js (ratio (-571) 10) sHi + PhiOf Is Js (ratio (-571) 10) sHi := by ring
        _ ≤ qval 1713331185948331 / 2 + qval 1713331185948331 / 2 :=
              add_le_add hPhiRef_le hPhiRef_le
        _ = qval 1713331185948331 := by ring
    exact mul_le_mul_of_nonneg_right h2 hL_nonneg
  have hsq_upper : (PhiOf Is Js (ratio (-571) 10) sHi + L) ^ 2
      ≤ (qval 1713331185948331) ^ 2 / qval 5088218282276909
        + qval 1713331185948331 * L + L ^ 2 := by
    have hexp : (PhiOf Is Js (ratio (-571) 10) sHi + L) ^ 2
        = (PhiOf Is Js (ratio (-571) 10) sHi) ^ 2
          + 2 * PhiOf Is Js (ratio (-571) 10) sHi * L + L ^ 2 := by ring
    rw [hexp]
    nlinarith [hPhiRef_sq_le, hcross]
  -- certified arithmetic comparison
  have hcertInt : 400 * (1713331185948331 : Int) ^ 2 * 5088218282276909
      + 20 * (1713331185948331 : Int) * 188530983316 * 5088218282276909
      + SCALE * (188530983316 : Int) ^ 2
      < 400 * (576935045861758 : Int) * 5088218282276909 ^ 2 := by
    decide +kernel
  have hIloInt_pos : (0 : Int) < 5088218282276909 := by norm_num
  have harith := qval_cert_sHi (Jhi := 1713331185948331) (Ilo := 5088218282276909)
    (Nabs := 188530983316) (I0lo := 576935045861758) hIloInt_pos hcertInt
  have harith' : (qval 1713331185948331) ^ 2 / qval 5088218282276909
      + qval 1713331185948331 * L + L ^ 2 < qval 576935045861758 := by
    simpa [L] using harith
  have hsq_lt : (PhiOf Is Js (ratio (-571) 10) sHi + L) ^ 2
      < Is (c0Fun sHi) sHi :=
    lt_of_lt_of_le (lt_of_le_of_lt hsq_upper harith') hI0_ge
  have hPhiRefL_nonneg : 0 ≤ PhiOf Is Js (ratio (-571) 10) sHi + L := by
    linarith [le_of_lt hPhiRef_pos, hL_nonneg]
  have hPhiRefL_lt_Phi0 : PhiOf Is Js (ratio (-571) 10) sHi + L
      < PhiOf Is Js (c0Fun sHi) sHi := by
    have hsq_comp : (PhiOf Is Js (ratio (-571) 10) sHi + L) ^ 2
        < (PhiOf Is Js (c0Fun sHi) sHi) ^ 2 := by
      rw [hPhi0_sq]
      exact hsq_lt
    exact (sq_lt_sq₀ hPhiRefL_nonneg (le_of_lt hPhi0_pos)).mp hsq_comp
  have hPhiStar_le : PhiOf Is Js (branchStar sHi) sHi
      ≤ PhiOf Is Js (ratio (-571) 10) sHi + L := by
    simpa [L] using hstar_le
  have hPhiStar_lt_Phi0 : PhiOf Is Js (branchStar sHi) sHi
      < PhiOf Is Js (c0Fun sHi) sHi :=
    lt_of_le_of_lt hPhiStar_le hPhiRefL_lt_Phi0
  unfold HOf
  linarith

end CD005Crossing
