import WindowRootCertificates3
import Continuity
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval

namespace CD005Scalar

def cbC0L : QBox := ratBox (-55) 10
def cbC0R : QBox := ratBox (-5) 1

def PvalBox (N : Nat) (cb Ab Rb : QBox) : QBox :=
  boxSub (ITotalBox N cb Ab) (JcosTotalBox N cb Ab Rb)

lemma PvalBox_sound {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hQge : ∀ j < N, ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      1 ≤ Qreal c (Abar s) θ) :
    Sound (PvalBox N cb Ab Rb) (Pval c s) := by
  have hI : Sound (ITotalBox N cb Ab) (Is c s) := Is_bounds hN hc hA hAlt hcneg hQge
  have hJ : Sound (JcosTotalBox N cb Ab Rb) (Js c s) :=
    Js_cos_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo
  unfold PvalBox Pval
  convert boxSub_sound hI hJ using 1 <;> ring

lemma certPvalWindow {cb : QBox} {s c : ℝ} (hbox : Sound cb c)
    (hs : s ∈ Set.Icc sLo sHi) (hAlt : Abar s < c) (hcneg : c < -1)
    (hca : SCALE ≤ cb.1 - AWindowBox.2) :
    Sound (PvalBox 64 cb AWindowBox RWindowBox) (Pval c s) := by
  apply PvalBox_sound (by norm_num) hbox (AWindowBox_sound hs) (RWindowBox_sound hs)
    hAlt hcneg (by have hR := Rbar_window_lower hs; linarith)
  intro j hj θ hθ
  exact Qreal_ge_one hbox (AWindowBox_sound hs) hcneg (by
    rw [← qval_sub, ← qval_scale]
    exact qval_mono hca) θ

lemma cbC0L_sound : Sound cbC0L (ratio (-55) 10) := by
  simpa [cbC0L, ratio] using (ratBox_sound (p := -55) (q := 10) (by norm_num))

lemma cbC0R_sound : Sound cbC0R (ratio (-5) 1) := by
  simpa [cbC0R, ratio] using (ratBox_sound (p := -5) (q := 1) (by norm_num))

lemma c0Left_pos {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) : 0 < Pval (ratio (-55) 10) s := by
  have hAlt : Abar s < ratio (-55) 10 := by
    obtain ⟨_, hA⟩ := Abar_window_coarse hs
    norm_num [ratio]
    linarith
  have hca : SCALE ≤ cbC0L.1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (PvalBox 64 cbC0L AWindowBox RWindowBox) (Pval (ratio (-55) 10) s) :=
    certPvalWindow cbC0L_sound hs hAlt (by norm_num [ratio]) hca
  have hsignInt : 0 < (PvalBox 64 cbC0L AWindowBox RWindowBox).1 := by decide +kernel
  have hsign : 0 < qval (PvalBox 64 cbC0L AWindowBox RWindowBox).1 := by
    unfold qval
    exact div_pos (by exact_mod_cast hsignInt) RSCALE_pos
  apply lt_of_lt_of_le hsign
  exact hcert.1

lemma c0Right_neg {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) : Pval (ratio (-5) 1) s < 0 := by
  have hAlt : Abar s < ratio (-5) 1 := by
    obtain ⟨_, hA⟩ := Abar_window_coarse hs
    norm_num [ratio]
    linarith
  have hca : SCALE ≤ cbC0R.1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (PvalBox 64 cbC0R AWindowBox RWindowBox) (Pval (ratio (-5) 1) s) :=
    certPvalWindow cbC0R_sound hs hAlt (by norm_num [ratio]) hca
  have hsignInt : (PvalBox 64 cbC0R AWindowBox RWindowBox).2 < 0 := by decide +kernel
  have hsign : qval (PvalBox 64 cbC0R AWindowBox RWindowBox).2 < 0 := by
    unfold qval
    exact div_neg_of_neg_of_pos (by exact_mod_cast hsignInt) RSCALE_pos
  apply lt_of_le_of_lt hcert.2
  exact hsign

lemma c0Fun_mem_bracket {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    c0Fun s ∈ Set.Icc (ratio (-55) 10) (ratio (-5) 1) := by
  obtain ⟨hA, hc, hP⟩ := c0Fun_spec hs
  constructor
  · by_contra! h
    have hm := Pval_strictAnti s hs hA (by norm_num [ratio]) h
    rw [hP] at hm
    have hp := c0Left_pos hs
    norm_num [ratio] at hm hp ⊢
    linarith
  · by_contra! h
    have hAlt : Abar s < ratio (-5) 1 := by
      obtain ⟨_, hA'⟩ := Abar_window_coarse hs
      norm_num [ratio]
      linarith
    have hm := Pval_strictAnti s hs hAlt hc h
    rw [hP] at hm
    have hp := c0Right_neg hs
    norm_num [ratio] at hm hp ⊢
    linarith

end CD005Scalar
