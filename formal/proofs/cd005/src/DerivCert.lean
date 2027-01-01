import ScalarSDeriv
import DsgCellBounds
import JsAffine
import RatioBoxes
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 400000
set_option maxHeartbeats 20000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval

namespace CD005Crossing

def cStarRange : QBox := ((ratBox (-573) 10).1, (ratBox (-568) 10).2)
def cC0Range : QBox := ((ratBox (-1043) 200).1, (ratBox (-1033) 200).2)

lemma cStarRange_sound {c : ℝ} (hc : c ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10)) :
    Sound cStarRange c := by
  constructor
  · have h := (ratBox_sound (p := -573) (q := 10) (by norm_num)).1
    exact h.trans (by simpa [ratio] using hc.1)
  · have h := (ratBox_sound (p := -568) (q := 10) (by norm_num)).2
    have h2 : c ≤ (-568 : ℝ) / 10 := by simpa [ratio] using hc.2
    exact h2.trans h

lemma cC0Range_sound {c : ℝ} (hc : c ∈ Set.Icc (ratio (-1043) 200) (ratio (-1033) 200)) :
    Sound cC0Range c := by
  constructor
  · have h := (ratBox_sound (p := -1043) (q := 200) (by norm_num)).1
    exact h.trans (by simpa [ratio] using hc.1)
  · have h := (ratBox_sound (p := -1033) (q := 200) (by norm_num)).2
    have h2 : c ≤ (-1033 : ℝ) / 200 := by simpa [ratio] using hc.2
    exact h2.trans h

/-! ### Integer certificates for the derivative integral boxes -/

lemma IsS_star_cert :
    (1228 : Int) * SCALE ≤ 10 * (IsSTotalBox 128 cStarRange AWindowBox).1 ∧
      (IsSTotalBox 128 cStarRange AWindowBox).2 ≤ 136 * SCALE := by
  decide +kernel

lemma JsS_star_cert :
    (-894 : Int) * SCALE ≤ 100 * (JsSTotalBox 128 cStarRange AWindowBox RWindowBox).1 ∧
      (JsSTotalBox 128 cStarRange AWindowBox RWindowBox).2 * 10 ≤ -85 * SCALE := by
  decide +kernel

lemma IsS_c0_cert :
    (988 : Int) * SCALE ≤ 100 * (IsSTotalBox 128 cC0Range AWindowBox).1 ∧
      (IsSTotalBox 128 cC0Range AWindowBox).2 * 100 ≤ 1012 * SCALE := by
  decide +kernel

lemma JsS_c0_cert :
    (-386 : Int) * SCALE ≤ 100 * (JsSTotalBox 128 cC0Range AWindowBox RWindowBox).1 ∧
      (JsSTotalBox 128 cC0Range AWindowBox RWindowBox).2 * 100 ≤ -366 * SCALE := by
  decide +kernel

/-! ### Integer certificates for the endpoint `Is`/`Js` boxes at `sLo` -/

def cI573 : QBox := ratBox (-573) 10
def cI568 : QBox := ratBox (-568) 10
def cI5165 : QBox := ratBox (-5165) 1000
def cI5215 : QBox := ratBox (-5215) 1000

lemma Is_m568_cert :
    (449 : Int) * SCALE ≤ 100 * (ITotalBox 128 cI568 ATightBox).1 := by
  decide +kernel

lemma Is_m573_cert :
    (ITotalBox 128 cI573 ATightBox).2 * 1000 ≤ 4535 * SCALE := by
  decide +kernel

lemma Js_m573_cert :
    (JcosAffineTotalBox 128 cI573 ATightBox RTightBox).2 * 100 ≤ 153 * SCALE := by
  decide +kernel

lemma Js_m568_cert :
    (1517 : Int) * SCALE ≤ 1000 * (JcosAffineTotalBox 128 cI568 ATightBox RTightBox).1 := by
  decide +kernel

lemma Is_m5165_cert :
    (509 : Int) * SCALE ≤ 1000 * (ITotalBox 128 cI5165 ATightBox).1 := by
  decide +kernel

lemma Is_m5215_cert :
    (ITotalBox 128 cI5215 ATightBox).2 * 10000 ≤ 5155 * SCALE := by
  decide +kernel

lemma Js_m5215_cert :
    (JcosAffineTotalBox 128 cI5215 ATightBox RTightBox).2 * 1000 ≤ 514 * SCALE := by
  decide +kernel

lemma Js_m5165_cert :
    (5111 : Int) * SCALE ≤ 10000 * (JcosAffineTotalBox 128 cI5165 ATightBox RTightBox).1 := by
  decide +kernel

end CD005Crossing
