import TightBoxes
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

def sinHiTightBox : QBox :=
  ((ratBox 83187376506 1000000000000).1, (ratBox 83187376534 1000000000000).2)
def cosHiTightBox : QBox :=
  ((ratBox 996533923349 1000000000000).1, (ratBox 996533923352 1000000000000).2)
def sinWindowBox : QBox := (sinLoTightBox.1, sinHiTightBox.2)
def cosWindowBox : QBox := (cosHiTightBox.1, cosLoTightBox.2)
def sinDenWindowBox : QBox := boxMul sin8TightBox sinWindowBox
def cosProdWindowBox : QBox := boxMul cos8TightBox cosWindowBox
def ANumWindowBox : QBox := boxAdd (boxConst 1) cosProdWindowBox
def RNumWindowBox : QBox := boxSub (boxConst 1) cosProdWindowBox
def AWindowBox : QBox := boxNeg (boxMul ANumWindowBox (boxInvPos sinDenWindowBox))
def RWindowBox : QBox := boxMul RNumWindowBox (boxInvPos sinDenWindowBox)

lemma sinHiTightBox_sound : Sound sinHiTightBox (Real.sin (π * sHi)) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_pi_mul_sHi_tight
  exact ⟨(ratBox_sound (p := 83187376506) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83187376534) (q := 1000000000000) (by norm_num)).2⟩

lemma cosHiTightBox_sound : Sound cosHiTightBox (Real.cos (π * sHi)) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_pi_mul_sHi_tight
  exact ⟨(ratBox_sound (p := 996533923349) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996533923352) (q := 1000000000000) (by norm_num)).2⟩

lemma sin_window_mono {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    Real.sin (π * sLo) ≤ Real.sin (π * s) ∧ Real.sin (π * s) ≤ Real.sin (π * sHi) := by
  have hsLo0 : 0 ≤ π * sLo := by
    have : 0 ≤ sLo := by norm_num [sLo]
    positivity
  have hs0 : 0 ≤ π * s := by
    have : 0 ≤ s := by norm_num [sLo] at hs ⊢; linarith [hs.1]
    positivity
  have hargLo : π * sLo ≤ π * s := mul_le_mul_of_nonneg_left hs.1 Real.pi_pos.le
  have hargHi : π * s ≤ π * sHi := mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le
  have hsHi_half : π * sHi ≤ π / 2 := by
    have h := mul_le_mul_of_nonneg_left (show sHi ≤ 1 / 2 by norm_num [sHi]) Real.pi_pos.le
    linarith
  constructor
  · apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) _ hargLo
    exact hargHi.trans hsHi_half
  · apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hsHi_half hargHi

lemma cos_window_mono {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    Real.cos (π * sHi) ≤ Real.cos (π * s) ∧ Real.cos (π * s) ≤ Real.cos (π * sLo) := by
  have hsLo0 : 0 ≤ π * sLo := by
    have : 0 ≤ sLo := by norm_num [sLo]
    positivity
  have hs0 : 0 ≤ π * s := by
    have : 0 ≤ s := by norm_num [sLo] at hs ⊢; linarith [hs.1]
    positivity
  have hargLo : π * sLo ≤ π * s := mul_le_mul_of_nonneg_left hs.1 Real.pi_pos.le
  have hargHi : π * s ≤ π * sHi := mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le
  have hsHi_pi : π * sHi ≤ π := by
    have h := mul_le_mul_of_nonneg_left (show sHi ≤ 1 by norm_num [sHi]) Real.pi_pos.le
    linarith
  have hs_pi : π * s ≤ π := hargHi.trans hsHi_pi
  constructor
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hs0 hsHi_pi hargHi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hsLo0 hs_pi hargLo

lemma sinWindowBox_sound {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    Sound sinWindowBox (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_window_mono hs
  exact ⟨sinLoTightBox_sound.1.trans hlo, hhi.trans sinHiTightBox_sound.2⟩

lemma cosWindowBox_sound {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    Sound cosWindowBox (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_window_mono hs
  exact ⟨cosHiTightBox_sound.1.trans hlo, hhi.trans cosLoTightBox_sound.2⟩

lemma AWindowBox_sound {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) : Sound AWindowBox (Abar s) := by
  have hden : Sound sinDenWindowBox (Real.sin (π / 8) * Real.sin (π * s)) :=
    boxMul_sound sin8TightBox_sound (sinWindowBox_sound hs)
  have hdenpos : 0 < sinDenWindowBox.1 := by decide +kernel
  have hinv := boxInvPos_sound hden hdenpos
  have hcos := boxMul_sound cos8TightBox_sound (cosWindowBox_sound hs)
  have hnum : Sound ANumWindowBox (1 + Real.cos (π / 8) * Real.cos (π * s)) := by
    simpa [ANumWindowBox, cosProdWindowBox] using boxAdd_sound (boxConst_sound 1) hcos
  have h := boxNeg_sound (boxMul_sound hnum hinv)
  unfold Abar
  simpa [AWindowBox, ANumWindowBox, sinDenWindowBox, cosProdWindowBox,
    div_eq_mul_inv, one_div] using h

lemma RWindowBox_sound {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) : Sound RWindowBox (Rbar s) := by
  have hden : Sound sinDenWindowBox (Real.sin (π / 8) * Real.sin (π * s)) :=
    boxMul_sound sin8TightBox_sound (sinWindowBox_sound hs)
  have hdenpos : 0 < sinDenWindowBox.1 := by decide +kernel
  have hinv := boxInvPos_sound hden hdenpos
  have hcos := boxMul_sound cos8TightBox_sound (cosWindowBox_sound hs)
  have hnum : Sound RNumWindowBox (1 - Real.cos (π / 8) * Real.cos (π * s)) := by
    simpa [RNumWindowBox, cosProdWindowBox] using boxSub_sound (boxConst_sound 1) hcos
  have h := boxMul_sound hnum hinv
  unfold Rbar
  simpa [RWindowBox, RNumWindowBox, sinDenWindowBox, cosProdWindowBox,
    div_eq_mul_inv, one_div] using h

end CD005Interval
