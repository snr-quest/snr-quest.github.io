import CrossingNumerics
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

def AHiTightBox : QBox :=
  boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosGrid16Box))
    (boxInvPos (boxMul sin8TightBox sinGrid16Box)))

def RHiTightBox : QBox :=
  boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosGrid16Box))
    (boxInvPos (boxMul sin8TightBox sinGrid16Box))

lemma AHiTightBox_sound : Sound AHiTightBox (Abar sHi) := by
  have hs : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
  have hsin : Sound sinGrid16Box (Real.sin (π * sHi)) := by
    rw [hs]; exact sinGrid16Box_sound
  have hcos : Sound cosGrid16Box (Real.cos (π * sHi)) := by
    rw [hs]; exact cosGrid16Box_sound
  unfold AHiTightBox
  exact ABox_sound_of_trig hsin hcos (by decide +kernel)

lemma RHiTightBox_sound : Sound RHiTightBox (Rbar sHi) := by
  have hs : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
  have hsin : Sound sinGrid16Box (Real.sin (π * sHi)) := by
    rw [hs]; exact sinGrid16Box_sound
  have hcos : Sound cosGrid16Box (Real.cos (π * sHi)) := by
    rw [hs]; exact cosGrid16Box_sound
  unfold RHiTightBox
  exact RBox_sound_of_trig hsin hcos (by decide +kernel)

end CD005Crossing
