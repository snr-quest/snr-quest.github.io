import IntervalN
import TightNumeric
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

def sin8TightBox : QBox :=
  ((ratBox 382683432296 1000000000000).1, (ratBox 382683432413 1000000000000).2)
def cos8TightBox : QBox :=
  ((ratBox 923879532491 1000000000000).1, (ratBox 923879532540 1000000000000).2)
def sinLoTightBox : QBox :=
  ((ratBox 83156069428 1000000000000).1, (ratBox 83156069456 1000000000000).2)
def cosLoTightBox : QBox :=
  ((ratBox 996536536265 1000000000000).1, (ratBox 996536536269 1000000000000).2)

def sinDenTightBox : QBox := boxMul sin8TightBox sinLoTightBox
def cosProdTightBox : QBox := boxMul cos8TightBox cosLoTightBox
def ANumTightBox : QBox := boxAdd (boxConst 1) cosProdTightBox
def RNumTightBox : QBox := boxSub (boxConst 1) cosProdTightBox
def ATightBox : QBox := boxNeg (boxMul ANumTightBox (boxInvPos sinDenTightBox))
def RTightBox : QBox := boxMul RNumTightBox (boxInvPos sinDenTightBox)

lemma sin8TightBox_sound : Sound sin8TightBox (Real.sin (π / 8)) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_pi_div_eight_tight
  exact ⟨(ratBox_sound (p := 382683432296) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 382683432413) (q := 1000000000000) (by norm_num)).2⟩

lemma cos8TightBox_sound : Sound cos8TightBox (Real.cos (π / 8)) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_pi_div_eight_tight
  exact ⟨(ratBox_sound (p := 923879532491) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 923879532540) (q := 1000000000000) (by norm_num)).2⟩

lemma sinLoTightBox_sound : Sound sinLoTightBox (Real.sin (π * sLo)) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_pi_mul_sLo_tight
  exact ⟨(ratBox_sound (p := 83156069428) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83156069456) (q := 1000000000000) (by norm_num)).2⟩

lemma cosLoTightBox_sound : Sound cosLoTightBox (Real.cos (π * sLo)) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_pi_mul_sLo_tight
  exact ⟨(ratBox_sound (p := 996536536265) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996536536269) (q := 1000000000000) (by norm_num)).2⟩

lemma ATightBox_sound : Sound ATightBox (Abar sLo) := by
  have hden : Sound sinDenTightBox (Real.sin (π / 8) * Real.sin (π * sLo)) :=
    boxMul_sound sin8TightBox_sound sinLoTightBox_sound
  have hdenpos : 0 < sinDenTightBox.1 := by decide +kernel
  have hinv := boxInvPos_sound hden hdenpos
  have hcos := boxMul_sound cos8TightBox_sound cosLoTightBox_sound
  have hnum : Sound ANumTightBox (1 + Real.cos (π / 8) * Real.cos (π * sLo)) := by
    simpa [ANumTightBox, cosProdTightBox] using boxAdd_sound (boxConst_sound 1) hcos
  have h := boxNeg_sound (boxMul_sound hnum hinv)
  unfold Abar
  simpa [ATightBox, ANumTightBox, RNumTightBox, sinDenTightBox, cosProdTightBox,
    div_eq_mul_inv, one_div] using h

lemma RTightBox_sound : Sound RTightBox (Rbar sLo) := by
  have hden : Sound sinDenTightBox (Real.sin (π / 8) * Real.sin (π * sLo)) :=
    boxMul_sound sin8TightBox_sound sinLoTightBox_sound
  have hdenpos : 0 < sinDenTightBox.1 := by decide +kernel
  have hinv := boxInvPos_sound hden hdenpos
  have hcos := boxMul_sound cos8TightBox_sound cosLoTightBox_sound
  have hnum : Sound RNumTightBox (1 - Real.cos (π / 8) * Real.cos (π * sLo)) := by
    simpa [RNumTightBox, cosProdTightBox] using boxSub_sound (boxConst_sound 1) hcos
  have h := boxMul_sound hnum hinv
  unfold Rbar
  simpa [RTightBox, ANumTightBox, RNumTightBox, sinDenTightBox, cosProdTightBox,
    div_eq_mul_inv, one_div] using h

end CD005Interval
