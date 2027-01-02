import WindowDerivI
import WindowBoxes
import WindowDerivS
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

/-! ### Safe interval operations -/

def sqrtSafe (B : QBox) : QBox := boxSqrtPos (qSafeBox B)

lemma sqrtSafe_sound {B : QBox} {x : ℝ} (h : Sound B x) (hx : 1 ≤ x) :
    Sound (sqrtSafe B) (Real.sqrt x) :=
  boxSqrtPos_sound (qSafeBox_sound h hx) (qSafeBox_lo_pos B)

def invSafe (B : QBox) : QBox := boxInvPos (qSafeBox B)

lemma invSafe_sound {B : QBox} {x : ℝ} (h : Sound B x) (hx : 1 ≤ x) :
    Sound (invSafe B) (1 / x) :=
  boxInvPos_sound (qSafeBox_sound h hx) (qSafeBox_lo_pos B)

def sqrtInvSafe (B : QBox) : QBox := invSafe (sqrtSafe B)

lemma sqrtInvSafe_sound {B : QBox} {x : ℝ} (h : Sound B x) (hx : 1 ≤ x) :
    Sound (sqrtInvSafe B) (1 / Real.sqrt x) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx
    simpa using this
  exact invSafe_sound (sqrtSafe_sound h hx) h1

/-! ### Rational boxes for `dAbar` and `dRbar` -/

def piRangeBox : QBox :=
  ((ratBox 3141592653 1000000000).1, (ratBox 3141592654 1000000000).2)

lemma piRangeBox_sound : Sound piRangeBox Real.pi := by
  have hp := pi_bounds
  constructor
  · have h1 : (3141592653 : ℝ) / 1000000000 ≤ Real.pi := le_of_lt hp.1
    exact (ratBox_sound (p := 3141592653) (q := 1000000000) (by norm_num)).1.trans h1
  · have h2 : Real.pi ≤ (3141592654 : ℝ) / 1000000000 := le_of_lt hp.2
    exact h2.trans (ratBox_sound (p := 3141592654) (q := 1000000000) (by norm_num)).2

def sinDen2Box : QBox :=
  boxMul sin8TightBox (boxMul sinWindowBox sinWindowBox)

lemma sinDen2Box_lo_pos : 0 < sinDen2Box.1 := by decide +kernel

lemma sinDen2Box_sound {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    Sound sinDen2Box (Real.sin (π / 8) * Real.sin (π * s) ^ 2) := by
  have hsin := sinWindowBox_sound hs
  have hsq : Sound (boxMul sinWindowBox sinWindowBox) (Real.sin (π * s) * Real.sin (π * s)) :=
    boxMul_sound hsin hsin
  have h := boxMul_sound sin8TightBox_sound hsq
  simpa [sinDen2Box, pow_two] using h

def dAbarBox : QBox :=
  boxMul (boxMul piRangeBox (boxAdd cos8TightBox cosWindowBox))
    (boxInvPos sinDen2Box)

lemma dAbarBox_sound {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    Sound dAbarBox (dAbar s) := by
  have hnum := boxMul_sound piRangeBox_sound
    (boxAdd_sound cos8TightBox_sound (cosWindowBox_sound hs))
  have hinv := boxInvPos_sound (sinDen2Box_sound hs) sinDen2Box_lo_pos
  have h := boxMul_sound hnum hinv
  unfold dAbar
  simpa [dAbarBox, div_eq_mul_inv, mul_assoc] using h

def dRbarBox : QBox :=
  boxMul (boxMul piRangeBox (boxSub cos8TightBox cosWindowBox))
    (boxInvPos sinDen2Box)

lemma dRbarBox_sound {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    Sound dRbarBox (dRbar s) := by
  have hnum := boxMul_sound piRangeBox_sound
    (boxSub_sound cos8TightBox_sound (cosWindowBox_sound hs))
  have hinv := boxInvPos_sound (sinDen2Box_sound hs) sinDen2Box_lo_pos
  have h := boxMul_sound hnum hinv
  unfold dRbar
  simpa [dRbarBox, div_eq_mul_inv, mul_assoc] using h

/-! ### Coefficient boxes for the `s`-derivative integrands -/

def dsgICoefBox (N j : Nat) (cb Ab : QBox) : QBox :=
  let yb := yCellBox N j
  let ub := boxSub (boxConst (-1)) cb
  let Db := boxSub (boxAdd cb (boxMul ub yb)) Ab
  let kb := boxAdd (boxConst 2) (boxMul ub (boxSub (boxConst 1) yb))
  let den := boxMul Db (sqrtSafe (boxMul Db kb))
  boxMul (boxMul dAbarBox ub) (invSafe den)

lemma dsgICoefBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab : QBox} {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : Sound cb c) (hA : Sound Ab (Abar s))
    (hc2 : c ≤ -2) (hcA : 1 ≤ c - Abar s)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1))) :
    Sound (dsgICoefBox N j cb Ab)
      (dAbar s * (-1 - c) /
        ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
          Real.sqrt ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
            (2 + (-1 - c) * Real.cos θ ^ 2)))) := by
  set y : ℝ := Real.sin θ ^ 2 with hydef
  set u : ℝ := -1 - c with hudef
  have hyb : Sound (yCellBox N j) y := by
    rw [hydef]
    exact yCellBox_sound hN hj (by simpa [gridAng] using hθ)
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hy1 : y ≤ 1 := by rw [hydef]; exact Real.sin_sq_le_one θ
  have hcos2 : Real.cos θ ^ 2 = 1 - y := by
    rw [hydef]; linarith [Real.sin_sq_add_cos_sq θ]
  have huS : Sound (boxSub (boxConst (-1)) cb) u := by
    have h := boxSub_sound (boxConst_sound (-1)) hc
    convert h using 1 <;> rw [hudef] <;> ring
  have hu1 : 1 ≤ u := by rw [hudef]; linarith
  have hu0 : 0 ≤ u := le_trans (by norm_num) hu1
  have hDS : Sound (boxSub (boxAdd cb (boxMul (boxSub (boxConst (-1)) cb) (yCellBox N j))) Ab)
      (c + u * y - Abar s) := by
    have h := boxSub_sound (boxAdd_sound hc (boxMul_sound huS hyb)) hA
    convert h using 1 <;> ring
  set D : ℝ := c + u * y - Abar s with hDdef
  have hD1 : 1 ≤ D := by
    rw [hDdef]
    have huy : 0 ≤ u * y := mul_nonneg hu0 hy0
    linarith
  have hkS : Sound (boxAdd (boxConst 2) (boxMul (boxSub (boxConst (-1)) cb)
      (boxSub (boxConst 1) (yCellBox N j))))
      (2 + u * (1 - y)) := by
    have h := boxAdd_sound (boxConst_sound 2) (boxMul_sound huS (boxSub_sound (boxConst_sound 1) hyb))
    convert h using 1 <;> ring
  set k : ℝ := 2 + u * (1 - y) with hkdef
  have hk1 : 1 ≤ k := by
    rw [hkdef]
    have h1y : 0 ≤ 1 - y := by linarith
    have huy : 0 ≤ u * (1 - y) := mul_nonneg hu0 h1y
    linarith
  have hDkS : Sound (boxMul (boxSub (boxAdd cb (boxMul (boxSub (boxConst (-1)) cb) (yCellBox N j))) Ab)
      (boxAdd (boxConst 2) (boxMul (boxSub (boxConst (-1)) cb) (boxSub (boxConst 1) (yCellBox N j)))))
      (D * k) := boxMul_sound hDS hkS
  have hDk1 : 1 ≤ D * k := by nlinarith
  have hsqrtS : Sound (sqrtSafe (boxMul (boxSub (boxAdd cb (boxMul (boxSub (boxConst (-1)) cb) (yCellBox N j))) Ab)
      (boxAdd (boxConst 2) (boxMul (boxSub (boxConst (-1)) cb) (boxSub (boxConst 1) (yCellBox N j))))))
      (Real.sqrt (D * k)) := sqrtSafe_sound hDkS hDk1
  have hsqrt1 : 1 ≤ Real.sqrt (D * k) := by
    have := Real.sqrt_le_sqrt hDk1
    simpa using this
  set den : ℝ := D * Real.sqrt (D * k) with hdendef
  have hden1 : 1 ≤ den := by
    rw [hdendef]
    have hDpos : 0 < D := by linarith
    nlinarith
  have hdenS : Sound (boxMul (boxSub (boxAdd cb (boxMul (boxSub (boxConst (-1)) cb) (yCellBox N j))) Ab)
      (sqrtSafe (boxMul (boxSub (boxAdd cb (boxMul (boxSub (boxConst (-1)) cb) (yCellBox N j))) Ab)
        (boxAdd (boxConst 2) (boxMul (boxSub (boxConst (-1)) cb) (boxSub (boxConst 1) (yCellBox N j)))))))
      den := by
    rw [hdendef]
    exact boxMul_sound hDS hsqrtS
  have hinvS : Sound (invSafe (boxMul (boxSub (boxAdd cb (boxMul (boxSub (boxConst (-1)) cb) (yCellBox N j))) Ab)
      (sqrtSafe (boxMul (boxSub (boxAdd cb (boxMul (boxSub (boxConst (-1)) cb) (yCellBox N j))) Ab)
        (boxAdd (boxConst 2) (boxMul (boxSub (boxConst (-1)) cb) (boxSub (boxConst 1) (yCellBox N j))))))))
      (1 / den) := invSafe_sound hdenS hden1
  have hdAS : Sound dAbarBox (dAbar s) := dAbarBox_sound hs
  have hnumS : Sound (boxMul (boxMul dAbarBox (boxSub (boxConst (-1)) cb))
      (invSafe (boxMul (boxSub (boxAdd cb (boxMul (boxSub (boxConst (-1)) cb) (yCellBox N j))) Ab)
        (sqrtSafe (boxMul (boxSub (boxAdd cb (boxMul (boxSub (boxConst (-1)) cb) (yCellBox N j))) Ab)
          (boxAdd (boxConst 2) (boxMul (boxSub (boxConst (-1)) cb) (boxSub (boxConst 1) (yCellBox N j)))))))))
      (dAbar s * u * (1 / den)) := by
    have h := boxMul_sound (boxMul_sound hdAS huS) hinvS
    convert h using 1 <;> ring
  convert hnumS using 1
  · rfl
  · have hkcos : k = 2 + (-1 - c) * Real.cos θ ^ 2 := by
      rw [hkdef, hudef, ← hcos2]
    rw [← hkcos, hudef, ← hdendef, div_eq_mul_one_div]

end CD005Interval
