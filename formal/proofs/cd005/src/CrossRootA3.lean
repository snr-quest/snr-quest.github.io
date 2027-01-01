import CrossingNumerics2
import CrossingTight
import RatioBoxes
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 400000
set_option maxHeartbeats 20000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval CD005Crossing

namespace CD005Crossing

lemma Nperiod_pos_573_G3 {s : ℝ}
    (hs : s ∈ Set.Icc ((42412 : ℝ) / 1600000) ((42416 : ℝ) / 1600000)) :
    0 < Nperiod (ratio (-573) 10) s := by
  have hwin : s ∈ Set.Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; norm_num [sLo] at hs ⊢; linarith [hs.1]
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; exact le_trans hs.2 (by norm_num)
  have hA : Sound AG3 (Abar s) := AG3_sound hs
  have hR : Sound RWindowBox (Rbar s) := RWindowBox_sound hwin
  have hc : Sound (ratBox (-573) 10) (ratio (-573) 10) := by
    simpa [ratio] using (ratBox_sound (p := -573) (q := 10) (by norm_num))
  have hAcoarse := Abar_window_coarse hwin
  have hAlt : Abar s < ratio (-573) 10 := by
    norm_num [ratio]; linarith [hAcoarse.2]
  have hcneg : ratio (-573) 10 < -1 := by norm_num [ratio]
  have hRtwo : (2 : ℝ) ≤ Rbar s := (Rbar_window_lower hwin).le
  have hRle : Rbar s ≤ 5 / 2 := (Rbar_window_coarse hwin).le
  have hca : 1 ≤ qval (ratBox (-573) 10).1 - qval AG3.2 := by
    rw [← qval_sub, ← qval_scale]
    exact qval_mono (by decide +kernel : SCALE ≤ (ratBox (-573) 10).1 - AG3.2)
  have hsnd : Sound (NBoxA 256 (ratBox (-573) 10) AG3 RWindowBox)
      (Nperiod (ratio (-573) 10) s) :=
    NBoxA_sound_of_box (N := 256) (by norm_num) hc hA hR hAlt hcneg hRtwo hRle hca
  exact nperiod_pos_of_NBoxA hsnd (by decide +kernel)

end CD005Crossing
