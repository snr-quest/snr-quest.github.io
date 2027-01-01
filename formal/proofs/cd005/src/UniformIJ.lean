import DerivPhiBounds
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

lemma hsLo_mem : sLo ∈ Set.Icc sLo sHi := ⟨le_rfl, sLo_lt_sHi.le⟩

lemma cI573_sound : Sound cI573 (ratio (-573) 10) := by
  simpa [cI573, ratio] using (ratBox_sound (p := -573) (q := 10) (by norm_num))
lemma cI568_sound : Sound cI568 (ratio (-568) 10) := by
  simpa [cI568, ratio] using (ratBox_sound (p := -568) (q := 10) (by norm_num))
lemma cI5165_sound : Sound cI5165 (ratio (-5165) 1000) := by
  simpa [cI5165, ratio] using (ratBox_sound (p := -5165) (q := 1000) (by norm_num))
lemma cI5215_sound : Sound cI5215 (ratio (-5215) 1000) := by
  simpa [cI5215, ratio] using (ratBox_sound (p := -5215) (q := 1000) (by norm_num))

lemma hAlt_sLo_573 : Abar sLo < ratio (-573) 10 := by
  have h := (Abar_window_coarse hsLo_mem).2
  norm_num [ratio]; linarith
lemma hAlt_sLo_568 : Abar sLo < ratio (-568) 10 := by
  have h := (Abar_window_coarse hsLo_mem).2
  norm_num [ratio]; linarith
lemma hAlt_sLo_5165 : Abar sLo < ratio (-5165) 1000 := by
  have h := (Abar_window_coarse hsLo_mem).2
  norm_num [ratio]; linarith
lemma hAlt_sLo_5215 : Abar sLo < ratio (-5215) 1000 := by
  have h := (Abar_window_coarse hsLo_mem).2
  norm_num [ratio]; linarith

lemma Is_sLo_573_sound : Sound (ITotalBox 128 cI573 ATightBox) (Is (ratio (-573) 10) sLo) := by
  apply IBox_sound_of_box (N := 128) (by norm_num) cI573_sound ATightBox_sound
  · exact hAlt_sLo_573
  · norm_num [ratio]
  · apply qval_diff_ge_one; decide +kernel

lemma Is_sLo_568_sound : Sound (ITotalBox 128 cI568 ATightBox) (Is (ratio (-568) 10) sLo) := by
  apply IBox_sound_of_box (N := 128) (by norm_num) cI568_sound ATightBox_sound
  · exact hAlt_sLo_568
  · norm_num [ratio]
  · apply qval_diff_ge_one; decide +kernel

lemma Is_sLo_5165_sound :
    Sound (ITotalBox 128 cI5165 ATightBox) (Is (ratio (-5165) 1000) sLo) := by
  apply IBox_sound_of_box (N := 128) (by norm_num) cI5165_sound ATightBox_sound
  · exact hAlt_sLo_5165
  · norm_num [ratio]
  · apply qval_diff_ge_one; decide +kernel

lemma Is_sLo_5215_sound :
    Sound (ITotalBox 128 cI5215 ATightBox) (Is (ratio (-5215) 1000) sLo) := by
  apply IBox_sound_of_box (N := 128) (by norm_num) cI5215_sound ATightBox_sound
  · exact hAlt_sLo_5215
  · norm_num [ratio]
  · apply qval_diff_ge_one; decide +kernel

lemma Rbar_sLo_two : (2 : ℝ) ≤ Rbar sLo := (Rbar_window_lower hsLo_mem).le
lemma Rbar_sLo_le : Rbar sLo ≤ (5 : ℝ) / 2 := (Rbar_window_coarse hsLo_mem).le

lemma Js_sLo_573_sound :
    Sound (JcosAffineTotalBox 128 cI573 ATightBox RTightBox) (Js (ratio (-573) 10) sLo) :=
  Js_affine_bounds_of_domain (N := 128) (by norm_num) cI573_sound ATightBox_sound RTightBox_sound
    hAlt_sLo_573 (by norm_num [ratio]) Rbar_sLo_two Rbar_sLo_le

lemma Js_sLo_568_sound :
    Sound (JcosAffineTotalBox 128 cI568 ATightBox RTightBox) (Js (ratio (-568) 10) sLo) :=
  Js_affine_bounds_of_domain (N := 128) (by norm_num) cI568_sound ATightBox_sound RTightBox_sound
    hAlt_sLo_568 (by norm_num [ratio]) Rbar_sLo_two Rbar_sLo_le

lemma Js_sLo_5215_sound :
    Sound (JcosAffineTotalBox 128 cI5215 ATightBox RTightBox) (Js (ratio (-5215) 1000) sLo) :=
  Js_affine_bounds_of_domain (N := 128) (by norm_num) cI5215_sound ATightBox_sound RTightBox_sound
    hAlt_sLo_5215 (by norm_num [ratio]) Rbar_sLo_two Rbar_sLo_le

lemma Js_sLo_5165_sound :
    Sound (JcosAffineTotalBox 128 cI5165 ATightBox RTightBox) (Js (ratio (-5165) 1000) sLo) :=
  Js_affine_bounds_of_domain (N := 128) (by norm_num) cI5165_sound ATightBox_sound RTightBox_sound
    hAlt_sLo_5165 (by norm_num [ratio]) Rbar_sLo_two Rbar_sLo_le

lemma Is_m568_sLo_ge : (449 : ℝ) / 100 ≤ Is (ratio (-568) 10) sLo := by
  have h1 : (449 : ℝ) / 100 ≤ qval (ITotalBox 128 cI568 ATightBox).1 := by
    apply rat_le_qval (by norm_num)
    simpa [mul_comm] using Is_m568_cert
  exact le_trans h1 Is_sLo_568_sound.1

lemma Is_m573_sLo_le : Is (ratio (-573) 10) sLo ≤ (4535 : ℝ) / 1000 := by
  have h1 : qval (ITotalBox 128 cI573 ATightBox).2 ≤ (4535 : ℝ) / 1000 := by
    apply qval_le_rat (by norm_num)
    simpa [mul_comm] using Is_m573_cert
  exact le_trans Is_sLo_573_sound.2 h1

lemma Js_m573_sLo_le : Js (ratio (-573) 10) sLo ≤ (153 : ℝ) / 100 := by
  have h1 : qval (JcosAffineTotalBox 128 cI573 ATightBox RTightBox).2 ≤ (153 : ℝ) / 100 := by
    apply qval_le_rat (by norm_num)
    simpa [mul_comm] using Js_m573_cert
  exact le_trans Js_sLo_573_sound.2 h1

lemma Js_m568_sLo_ge : (1517 : ℝ) / 1000 ≤ Js (ratio (-568) 10) sLo := by
  have h1 : (1517 : ℝ) / 1000 ≤ qval (JcosAffineTotalBox 128 cI568 ATightBox RTightBox).1 := by
    apply rat_le_qval (by norm_num)
    simpa [mul_comm] using Js_m568_cert
  exact le_trans h1 Js_sLo_568_sound.1

lemma Is_m5165_sLo_ge : (509 : ℝ) / 1000 ≤ Is (ratio (-5165) 1000) sLo := by
  have h1 : (509 : ℝ) / 1000 ≤ qval (ITotalBox 128 cI5165 ATightBox).1 := by
    apply rat_le_qval (by norm_num)
    simpa [mul_comm] using Is_m5165_cert
  exact le_trans h1 Is_sLo_5165_sound.1

lemma Is_m5215_sLo_le : Is (ratio (-5215) 1000) sLo ≤ (5155 : ℝ) / 10000 := by
  have h1 : qval (ITotalBox 128 cI5215 ATightBox).2 ≤ (5155 : ℝ) / 10000 := by
    apply qval_le_rat (by norm_num)
    simpa [mul_comm] using Is_m5215_cert
  exact le_trans Is_sLo_5215_sound.2 h1

lemma Js_m5215_sLo_le : Js (ratio (-5215) 1000) sLo ≤ (514 : ℝ) / 1000 := by
  have h1 : qval (JcosAffineTotalBox 128 cI5215 ATightBox RTightBox).2 ≤ (514 : ℝ) / 1000 := by
    apply qval_le_rat (by norm_num)
    simpa [mul_comm] using Js_m5215_cert
  exact le_trans Js_sLo_5215_sound.2 h1

lemma Js_m5165_sLo_ge : (5111 : ℝ) / 10000 ≤ Js (ratio (-5165) 1000) sLo := by
  have h1 : (5111 : ℝ) / 10000 ≤ qval (JcosAffineTotalBox 128 cI5165 ATightBox RTightBox).1 := by
    apply rat_le_qval (by norm_num)
    simpa [mul_comm] using Js_m5165_cert
  exact le_trans h1 Js_sLo_5165_sound.1

end CD005Crossing
