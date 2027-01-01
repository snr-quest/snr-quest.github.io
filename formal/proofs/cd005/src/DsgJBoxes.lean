import DsgBoxes
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

def gjVBox (Rb : QBox) : QBox := boxSub Rb (boxConst 1)

def gjLBox (N j : Nat) (cb Rb : QBox) : QBox :=
  boxSub (boxAdd (boxConst 1) (boxMul (gjVBox Rb) (yCellBox N j))) cb

def gjDBox (N j : Nat) (Ab Rb : QBox) : QBox :=
  boxSub (boxAdd (boxConst 1) (boxMul (gjVBox Rb) (yCellBox N j))) Ab

def gjEBox (N j : Nat) (Rb : QBox) : QBox :=
  boxAdd (boxConst 2) (boxMul (gjVBox Rb) (yCellBox N j))

def gjFactorBox (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxMul (boxConst 2)
    (boxMul (sqrtSafe (gjVBox Rb))
      (boxMul (sqrtSafe (gjLBox N j cb Rb))
        (sqrtInvSafe (boxMul (gjDBox N j Ab Rb) (gjEBox N j Rb)))))

lemma gjFactorBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hc0 : c ≤ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1))) :
    Sound (gjFactorBox N j cb Ab Rb)
      (2 * Real.sqrt (Rbar s - 1) *
        Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) /
        Real.sqrt ((1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) *
          (2 + (Rbar s - 1) * Real.sin θ ^ 2))) := by
  set y : ℝ := Real.sin θ ^ 2 with hydef
  have hyb : Sound (yCellBox N j) y := by
    rw [hydef]; exact yCellBox_sound hN hj (by simpa [gridAng] using hθ)
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hRlow : (2 : ℝ) < Rbar s := Rbar_window_lower hs
  have hAup : Abar s < -60 := (Abar_window_coarse hs).2
  have hvS : Sound (gjVBox Rb) (Rbar s - 1) := by
    simpa [gjVBox] using (boxSub_sound hR (boxConst_sound 1))
  set v : ℝ := Rbar s - 1 with hvdef
  have hv1 : 1 ≤ v := by rw [hvdef]; linarith
  have hv0 : 0 ≤ v := le_trans (by norm_num) hv1
  have hvy0 : 0 ≤ v * y := mul_nonneg hv0 hy0
  have hLS : Sound (gjLBox N j cb Rb) (1 + v * y - c) := by
    rw [hvdef]
    simpa [gjLBox] using (boxSub_sound (boxAdd_sound (boxConst_sound 1)
      (boxMul_sound hvS hyb)) hc)
  have hL1 : 1 ≤ 1 + v * y - c := by linarith
  have hDS : Sound (gjDBox N j Ab Rb) (1 + v * y - Abar s) := by
    rw [hvdef]
    simpa [gjDBox] using (boxSub_sound (boxAdd_sound (boxConst_sound 1)
      (boxMul_sound hvS hyb)) hA)
  have hD1 : 1 ≤ 1 + v * y - Abar s := by linarith
  have hES : Sound (gjEBox N j Rb) (2 + v * y) := by
    rw [hvdef]
    simpa [gjEBox] using (boxAdd_sound (boxConst_sound 2) (boxMul_sound hvS hyb))
  have hE1 : 1 ≤ 2 + v * y := by linarith
  have hsvS : Sound (sqrtSafe (gjVBox Rb)) (Real.sqrt v) := sqrtSafe_sound hvS hv1
  have hsL : Sound (sqrtSafe (gjLBox N j cb Rb)) (Real.sqrt (1 + v * y - c)) :=
    sqrtSafe_sound hLS hL1
  have hDES : Sound (boxMul (gjDBox N j Ab Rb) (gjEBox N j Rb))
      ((1 + v * y - Abar s) * (2 + v * y)) := boxMul_sound hDS hES
  have hDE1 : 1 ≤ (1 + v * y - Abar s) * (2 + v * y) := by nlinarith
  have hsinv : Sound (sqrtInvSafe (boxMul (gjDBox N j Ab Rb) (gjEBox N j Rb)))
      (1 / Real.sqrt ((1 + v * y - Abar s) * (2 + v * y))) :=
    sqrtInvSafe_sound hDES hDE1
  have hM : Sound
      (boxMul (boxConst 2) (boxMul (sqrtSafe (gjVBox Rb))
        (boxMul (sqrtSafe (gjLBox N j cb Rb))
          (sqrtInvSafe (boxMul (gjDBox N j Ab Rb) (gjEBox N j Rb))))))
      (2 * (Real.sqrt v * (Real.sqrt (1 + v * y - c) *
        (1 / Real.sqrt ((1 + v * y - Abar s) * (2 + v * y)))))) := by
    have h := boxMul_sound (boxConst_sound 2)
      (boxMul_sound hsvS (boxMul_sound hsL hsinv))
    convert h using 1 <;> ring
  convert hM using 1
  · rfl
  · rw [hvdef, hydef]
    field_simp

def hBracketBox (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  let yb := yCellBox N j
  let vb := gjVBox Rb
  boxAdd (invSafe (boxMul (boxConst 2) vb))
    (boxSub
      (boxSub (boxMul yb (invSafe (boxMul (boxConst 2) (gjLBox N j cb Rb))))
        (boxMul yb (invSafe (boxMul (boxConst 2) (gjDBox N j Ab Rb)))))
      (boxMul yb (invSafe (boxMul (boxConst 2) (gjEBox N j Rb)))))

def hFunBox (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxAdd (boxMul dAbarBox (invSafe (boxMul (boxConst 2) (gjDBox N j Ab Rb))))
    (boxMul dRbarBox (hBracketBox N j cb Ab Rb))

def dsgJCoefBox (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxMul (gjFactorBox N j cb Ab Rb) (hFunBox N j cb Ab Rb)

lemma dsgJCoefBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hc0 : c ≤ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1))) :
    Sound (dsgJCoefBox N j cb Ab Rb)
      ((2 * Real.sqrt (Rbar s - 1) *
        Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) /
        Real.sqrt ((1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) *
          (2 + (Rbar s - 1) * Real.sin θ ^ 2))) *
        (dAbar s / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) +
          dRbar s * (1 / (2 * (Rbar s - 1)) +
            Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) -
            Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) -
            Real.sin θ ^ 2 / (2 * (2 + (Rbar s - 1) * Real.sin θ ^ 2))))) := by
  set y : ℝ := Real.sin θ ^ 2 with hydef
  have hyb : Sound (yCellBox N j) y := by
    rw [hydef]; exact yCellBox_sound hN hj (by simpa [gridAng] using hθ)
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hRlow : (2 : ℝ) < Rbar s := Rbar_window_lower hs
  have hAup : Abar s < -60 := (Abar_window_coarse hs).2
  have hvS : Sound (gjVBox Rb) (Rbar s - 1) := by
    simpa [gjVBox] using (boxSub_sound hR (boxConst_sound 1))
  set v : ℝ := Rbar s - 1 with hvdef
  have hv1 : 1 ≤ v := by rw [hvdef]; linarith
  have hv0 : 0 ≤ v := le_trans (by norm_num) hv1
  have hvy0 : 0 ≤ v * y := mul_nonneg hv0 hy0
  have hLS : Sound (gjLBox N j cb Rb) (1 + v * y - c) := by
    rw [hvdef]
    simpa [gjLBox] using (boxSub_sound (boxAdd_sound (boxConst_sound 1)
      (boxMul_sound hvS hyb)) hc)
  have hL1 : 1 ≤ 1 + v * y - c := by linarith
  have hDS : Sound (gjDBox N j Ab Rb) (1 + v * y - Abar s) := by
    rw [hvdef]
    simpa [gjDBox] using (boxSub_sound (boxAdd_sound (boxConst_sound 1)
      (boxMul_sound hvS hyb)) hA)
  have hD1 : 1 ≤ 1 + v * y - Abar s := by linarith
  have hES : Sound (gjEBox N j Rb) (2 + v * y) := by
    rw [hvdef]
    simpa [gjEBox] using (boxAdd_sound (boxConst_sound 2) (boxMul_sound hvS hyb))
  have hE1 : 1 ≤ 2 + v * y := by linarith
  have hD2 : Sound (boxMul (boxConst 2) (gjDBox N j Ab Rb)) (2 * (1 + v * y - Abar s)) :=
    boxMul_sound (boxConst_sound 2) hDS
  have hL2 : Sound (boxMul (boxConst 2) (gjLBox N j cb Rb)) (2 * (1 + v * y - c)) :=
    boxMul_sound (boxConst_sound 2) hLS
  have hE2 : Sound (boxMul (boxConst 2) (gjEBox N j Rb)) (2 * (2 + v * y)) :=
    boxMul_sound (boxConst_sound 2) hES
  have hv2 : Sound (boxMul (boxConst 2) (gjVBox Rb)) (2 * v) :=
    boxMul_sound (boxConst_sound 2) hvS
  have hD21 : 1 ≤ 2 * (1 + v * y - Abar s) := by linarith
  have hL21 : 1 ≤ 2 * (1 + v * y - c) := by linarith
  have hE21 : 1 ≤ 2 * (2 + v * y) := by linarith
  have hv21 : 1 ≤ 2 * v := by linarith
  have hbr1 : Sound (invSafe (boxMul (boxConst 2) (gjVBox Rb))) (1 / (2 * v)) :=
    invSafe_sound hv2 hv21
  have hbrL : Sound (boxMul (yCellBox N j) (invSafe (boxMul (boxConst 2) (gjLBox N j cb Rb))))
      (y * (1 / (2 * (1 + v * y - c)))) :=
    boxMul_sound hyb (invSafe_sound hL2 hL21)
  have hbrD : Sound (boxMul (yCellBox N j) (invSafe (boxMul (boxConst 2) (gjDBox N j Ab Rb))))
      (y * (1 / (2 * (1 + v * y - Abar s)))) :=
    boxMul_sound hyb (invSafe_sound hD2 hD21)
  have hbrE : Sound (boxMul (yCellBox N j) (invSafe (boxMul (boxConst 2) (gjEBox N j Rb))))
      (y * (1 / (2 * (2 + v * y)))) :=
    boxMul_sound hyb (invSafe_sound hE2 hE21)
  have hbrS : Sound (hBracketBox N j cb Ab Rb)
      (1 / (2 * v) + (y * (1 / (2 * (1 + v * y - c))) -
        y * (1 / (2 * (1 + v * y - Abar s))) - y * (1 / (2 * (2 + v * y))))) := by
    have h := boxAdd_sound hbr1 (boxSub_sound (boxSub_sound hbrL hbrD) hbrE)
    simpa [hBracketBox] using h
  have hdA := dAbarBox_sound hs
  have hdR := dRbarBox_sound hs
  have hfirst : Sound (boxMul dAbarBox (invSafe (boxMul (boxConst 2) (gjDBox N j Ab Rb))))
      (dAbar s * (1 / (2 * (1 + v * y - Abar s)))) := by
    have h := boxMul_sound hdA (invSafe_sound hD2 hD21)
    simpa using h
  have hHS : Sound (hFunBox N j cb Ab Rb)
      (dAbar s * (1 / (2 * (1 + v * y - Abar s))) +
        dRbar s * (1 / (2 * v) + (y * (1 / (2 * (1 + v * y - c))) -
          y * (1 / (2 * (1 + v * y - Abar s))) - y * (1 / (2 * (2 + v * y)))))) := by
    have h := boxAdd_sound hfirst (boxMul_sound hdR hbrS)
    simpa [hFunBox] using h
  have hgj := gjFactorBox_sound hN hj hs hc hA hR hc0 hθ
  have h := boxMul_sound hgj hHS
  convert h using 1
  · rfl
  · rw [hydef, hvdef]
    ring

end CD005Interval
