import IntervalEngine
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

/-! Constant-cell interval bounds for the right Abelian period `Js`.
The boxes in this file are deliberately simple: all angular dependence is
enclosed on one cell, and the resulting constant integrand bound is integrated.
This is coarser than the affine `Is` boxes but needs no new derivative bounds. -/

def cosCellBox (N j : Nat) : QBox :=
  ((gridCosBox N (j + 1)).1, (gridCosBox N j).2)

lemma cosCellBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi * (j : ℝ) / (2 * (N : ℝ)))
      (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ)))) :
    Sound (cosCellBox N j) (Real.cos θ) := by
  have ha0 : 0 ≤ Real.pi * (j : ℝ) / (2 * (N : ℝ)) := by positivity
  have hbπ : Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ)) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    rw [Nat.cast_add, Nat.cast_one]
    have hjN : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have h : Real.pi * ((j : ℝ) + 1) ≤ Real.pi * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hjN (le_of_lt Real.pi_pos)
    nlinarith [Real.pi_pos]
  have hθ0 : 0 ≤ θ := ha0.trans hθ.1
  have hθπ : θ ≤ Real.pi := hθ.2.trans hbπ
  have hca : Sound (gridCosBox N j)
      (Real.cos (Real.pi * (j : ℝ) / (2 * (N : ℝ)))) := by
    simpa [gridCosBox] using (gridTrig_sound hN j).2
  have hcb : Sound (gridCosBox N (j + 1))
      (Real.cos (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ)))) := by
    simpa [gridCosBox] using (gridTrig_sound hN (j + 1)).2
  have hlow : Real.cos (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))) ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hθ0 hbπ hθ.2
  have hhigh : Real.cos θ ≤ Real.cos (Real.pi * (j : ℝ) / (2 * (N : ℝ))) :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha0 hθπ hθ.1
  constructor
  · exact hcb.1.trans hlow
  · exact hhigh.trans hca.2

/-- Same positivity and strict-width contract as `qTightBox`, but without
forcing the real interval width to be at least one. -/
def qTightBox (qb : QBox) : QBox :=
  let lo := max SCALE qb.1
  (lo, max (lo + 1) qb.2)

lemma qTightBox_sound {qb : QBox} {x : ℝ} (hqb : Sound qb x) (hx1 : 1 ≤ x) :
    Sound (qTightBox qb) x := by
  constructor
  · dsimp [qTightBox]
    have hmax : max SCALE qb.1 = SCALE ∨ max SCALE qb.1 = qb.1 := by omega
    rcases hmax with h | h
    · rw [h, qval_scale]
      exact hx1
    · rw [h]
      exact hqb.1
  · dsimp [qTightBox]
    have hle : qb.2 ≤ max (max SCALE qb.1 + 1) qb.2 := le_max_right _ _
    exact le_trans hqb.2 (qval_mono hle)

lemma qTightBox_lt (qb : QBox) : (qTightBox qb).1 < (qTightBox qb).2 := by
  dsimp [qTightBox]
  have h1 : max SCALE qb.1 + 1 ≤ max (max SCALE qb.1 + 1) qb.2 := le_max_left _ _
  omega

lemma qTightBox_lo_pos (qb : QBox) : 0 < (qTightBox qb).1 := by
  dsimp [qTightBox]
  have hS : 0 < SCALE := SCALE_pos
  have : SCALE ≤ max SCALE qb.1 := le_max_left _ _
  linarith

def JvRaw (Rb : QBox) : QBox := boxSub Rb (boxConst 1)
def JvBox (Rb : QBox) : QBox := qTightBox (JvRaw Rb)
def JtRaw (Rb yb : QBox) : QBox :=
  boxAdd (boxConst 1) (boxMul (JvRaw Rb) yb)
def JlRaw (cb Rb yb : QBox) : QBox := boxSub (JtRaw Rb yb) cb
def JdRaw (Ab Rb yb : QBox) : QBox := boxSub (JtRaw Rb yb) Ab
def JeRaw (Rb yb : QBox) : QBox := boxAdd (boxConst 1) (JtRaw Rb yb)
def JlBox (cb Rb yb : QBox) : QBox := qTightBox (JlRaw cb Rb yb)
def JdBox (Ab Rb yb : QBox) : QBox := qTightBox (JdRaw Ab Rb yb)
def JeBox (Rb yb : QBox) : QBox := qTightBox (JeRaw Rb yb)
def JqBox (cb Ab Rb yb : QBox) : QBox :=
  qTightBox (boxMul (JdBox Ab Rb yb) (JeBox Rb yb))

def JnumBox (N j : Nat) (cb Rb : QBox) : QBox :=
  boxMul
    (boxMul (boxMul (boxConst 2) (boxSqrtPos (JvBox Rb))) (cosCellBox N j))
    (boxSqrtPos (JlBox cb Rb (yCellBox N j)))

def JdenBox (cb Ab Rb : QBox) (N j : Nat) : QBox :=
  boxSqrtPos (JqBox cb Ab Rb (yCellBox N j))

def J_cellBox (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxMul (JnumBox N j cb Rb) (boxInvPos (JdenBox cb Ab Rb N j))

def JLreal (c R θ : ℝ) : ℝ := 1 + (R - 1) * Real.sin θ ^ 2 - c
def JDreal (A R θ : ℝ) : ℝ := 1 + (R - 1) * Real.sin θ ^ 2 - A
def JEreal (R θ : ℝ) : ℝ := 2 + (R - 1) * Real.sin θ ^ 2
def JQreal (c A R θ : ℝ) : ℝ := JDreal A R θ * JEreal R θ

def gjGen (c A R θ : ℝ) : ℝ :=
  2 * Real.sqrt (R - 1) * Real.cos θ * Real.sqrt (JLreal c R θ) /
    Real.sqrt (JQreal c A R θ)

lemma boxSqrtPos_lo_pos {A : QBox} (hpos : 0 < A.1) : 0 < (boxSqrtPos A).1 := by
  have h := sqrtPointBox_lo_pos (q := A.1) hpos
  simpa [sqrtPointBox, boxSqrtPos, boxPoint] using h

lemma JvRaw_sound {Rb : QBox} {R : ℝ} (hR : Sound Rb R) :
    Sound (JvRaw Rb) (R - 1) := by
  simpa [JvRaw] using boxSub_sound hR (boxConst_sound 1)

lemma JtRaw_sound {Rb yb : QBox} {R y : ℝ}
    (hR : Sound Rb R) (hy : Sound yb y) :
    Sound (JtRaw Rb yb) (1 + (R - 1) * y) := by
  simpa [JtRaw] using boxAdd_sound (boxConst_sound 1) (boxMul_sound (JvRaw_sound hR) hy)

lemma JlRaw_sound {cb Rb yb : QBox} {c R y : ℝ}
    (hc : Sound cb c) (hR : Sound Rb R) (hy : Sound yb y) :
    Sound (JlRaw cb Rb yb) (1 + (R - 1) * y - c) := by
  simpa [JlRaw] using boxSub_sound (JtRaw_sound hR hy) hc

lemma JdRaw_sound {Ab Rb yb : QBox} {A R y : ℝ}
    (hA : Sound Ab A) (hR : Sound Rb R) (hy : Sound yb y) :
    Sound (JdRaw Ab Rb yb) (1 + (R - 1) * y - A) := by
  simpa [JdRaw] using boxSub_sound (JtRaw_sound hR hy) hA

lemma JeRaw_sound {Rb yb : QBox} {R y : ℝ}
    (hR : Sound Rb R) (hy : Sound yb y) :
    Sound (JeRaw Rb yb) (2 + (R - 1) * y) := by
  have h := boxAdd_sound (boxConst_sound 1) (JtRaw_sound hR hy)
  change Sound (boxAdd (boxConst 1) (JtRaw Rb yb)) (2 + (R - 1) * y)
  rw [show 2 + (R - 1) * y = 1 + (1 + (R - 1) * y) by ring]
  exact h

lemma J_cellBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R θ : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R)
    (hθ : θ ∈ Set.Icc (Real.pi * (j : ℝ) / (2 * (N : ℝ)))
      (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))))
    (hv : 1 ≤ R - 1) (hL : 1 ≤ JLreal c R θ)
    (hD : 1 ≤ JDreal A R θ) (hE : 1 ≤ JEreal R θ)
    (hQ : 1 ≤ JQreal c A R θ) :
    Sound (J_cellBox N j cb Ab Rb) (gjGen c A R θ) := by
  have hy : Sound (yCellBox N j) (Real.sin θ ^ 2) := yCellBox_sound hN hj hθ
  have hco : Sound (cosCellBox N j) (Real.cos θ) := cosCellBox_sound hN hj hθ
  have hvraw : Sound (JvRaw Rb) (R - 1) := JvRaw_sound hR
  have hvbox : Sound (JvBox Rb) (R - 1) := qTightBox_sound hvraw hv
  have hlraw : Sound (JlRaw cb Rb (yCellBox N j)) (JLreal c R θ) := by
    simpa [JLreal] using JlRaw_sound hc hR hy
  have hdraw : Sound (JdRaw Ab Rb (yCellBox N j)) (JDreal A R θ) := by
    simpa [JDreal] using JdRaw_sound hA hR hy
  have heraw : Sound (JeRaw Rb (yCellBox N j)) (JEreal R θ) := by
    simpa [JEreal] using JeRaw_sound hR hy
  have hlbox : Sound (JlBox cb Rb (yCellBox N j)) (JLreal c R θ) :=
    qTightBox_sound hlraw hL
  have hdbox : Sound (JdBox Ab Rb (yCellBox N j)) (JDreal A R θ) :=
    qTightBox_sound hdraw hD
  have hebox : Sound (JeBox Rb (yCellBox N j)) (JEreal R θ) :=
    qTightBox_sound heraw hE
  have hqraw : Sound (boxMul (JdBox Ab Rb (yCellBox N j)) (JeBox Rb (yCellBox N j)))
      (JQreal c A R θ) := boxMul_sound hdbox hebox
  have hqbox : Sound (JqBox cb Ab Rb (yCellBox N j)) (JQreal c A R θ) :=
    qTightBox_sound hqraw hQ
  have hsqrtv : Sound (boxSqrtPos (JvBox Rb)) (Real.sqrt (R - 1)) :=
    boxSqrtPos_sound hvbox (qTightBox_lo_pos _)
  have hsqrtl : Sound (boxSqrtPos (JlBox cb Rb (yCellBox N j)))
      (Real.sqrt (JLreal c R θ)) :=
    boxSqrtPos_sound hlbox (qTightBox_lo_pos _)
  have hsqrtq : Sound (JdenBox cb Ab Rb N j) (Real.sqrt (JQreal c A R θ)) := by
    simpa [JdenBox] using boxSqrtPos_sound hqbox (qTightBox_lo_pos _)
  have hnum : Sound (JnumBox N j cb Rb)
      (2 * Real.sqrt (R - 1) * Real.cos θ * Real.sqrt (JLreal c R θ)) := by
    have h1 := boxMul_sound (boxConst_sound 2) hsqrtv
    have h2 := boxMul_sound h1 hco
    have h3 := boxMul_sound h2 hsqrtl
    simpa [JnumBox] using h3
  have hinv : Sound (boxInvPos (JdenBox cb Ab Rb N j))
      (1 / Real.sqrt (JQreal c A R θ)) :=
    boxInvPos_sound hsqrtq (boxSqrtPos_lo_pos (qTightBox_lo_pos _))
  have hfinal := boxMul_sound hnum hinv
  unfold J_cellBox gjGen
  simpa [div_eq_mul_inv, one_div] using hfinal

def J_cellLow (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxMul (M0Box N) (boxPoint (J_cellBox N j cb Ab Rb).1)

def J_cellHigh (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxMul (M0Box N) (boxPoint (J_cellBox N j cb Ab Rb).2)

lemma gjGen_continuousOn {c A R a b : ℝ}
    (hQpos : ∀ θ ∈ Set.Icc a b, 0 < JQreal c A R θ) :
    ContinuousOn (fun θ : ℝ => gjGen c A R θ) (Set.Icc a b) := by
  have hQcont : Continuous (fun θ : ℝ => JQreal c A R θ) := by
    unfold JQreal JDreal JEreal
    fun_prop
  have hnum : Continuous (fun θ : ℝ =>
      2 * Real.sqrt (R - 1) * Real.cos θ * Real.sqrt (JLreal c R θ)) := by
    unfold JLreal
    fun_prop
  have hden : ContinuousOn (fun θ : ℝ => Real.sqrt (JQreal c A R θ)) (Set.Icc a b) :=
    hQcont.continuousOn.sqrt
  have hne : ∀ θ ∈ Set.Icc a b, Real.sqrt (JQreal c A R θ) ≠ 0 := by
    intro θ hθ
    exact (Real.sqrt_pos.mpr (hQpos θ hθ)).ne'
  unfold gjGen
  exact hnum.continuousOn.div hden hne

lemma J_cell_lower_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) (hv : 1 ≤ R - 1)
    (hpos : ∀ θ ∈ Set.Icc (Real.pi * (j : ℝ) / (2 * (N : ℝ)))
      (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))),
      1 ≤ JLreal c R θ ∧ 1 ≤ JDreal A R θ ∧ 1 ≤ JEreal R θ ∧ 1 ≤ JQreal c A R θ) :
    qval (J_cellLow N j cb Ab Rb).1 ≤
      ∫ θ in (Real.pi * (j : ℝ) / (2 * (N : ℝ)))..
        (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))), gjGen c A R θ := by
  let a : ℝ := Real.pi * (j : ℝ) / (2 * (N : ℝ))
  let b : ℝ := Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))
  have hab : a ≤ b := (cell_grid_basic hN hj).1
  have hpos' : ∀ θ ∈ Set.Icc a b,
      1 ≤ JLreal c R θ ∧ 1 ≤ JDreal A R θ ∧ 1 ≤ JEreal R θ ∧ 1 ≤ JQreal c A R θ := by
    intro θ hθ
    exact hpos θ (by simpa [a, b] using hθ)
  have hbox : ∀ θ ∈ Set.Icc a b, Sound (J_cellBox N j cb Ab Rb) (gjGen c A R θ) := by
    intro θ hθ
    obtain ⟨hL, hD, hE, hQ⟩ := hpos' θ hθ
    exact J_cellBox_sound hN hj hc hA hR (by simpa [a, b] using hθ) hv hL hD hE hQ
  have hQpos : ∀ θ ∈ Set.Icc a b, 0 < JQreal c A R θ := by
    intro θ hθ
    exact zero_lt_one.trans_le (hpos' θ hθ).2.2.2
  have hGint : IntervalIntegrable (fun θ : ℝ => gjGen c A R θ) volume a b :=
    (gjGen_continuousOn hQpos).intervalIntegrable_of_Icc (μ := volume) hab
  have hm := (momentsAt_sound (N := N) (j := j) hN).1
  have hm0 : Sound (M0Box N) (b - a) := by
    have hrm : RMom j N 0 = b - a := rfl
    rw [hrm] at hm
    simpa [momentsAt] using hm
  have hmul := boxMul_sound hm0 (boxPoint_sound (J_cellBox N j cb Ab Rb).1)
  have hlowreal : qval (J_cellLow N j cb Ab Rb).1 ≤
      (b - a) * qval (J_cellBox N j cb Ab Rb).1 := by
    exact hmul.1
  have hmono := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := qval (J_cellBox N j cb Ab Rb).1)) hGint
    (fun θ hθ => (hbox θ hθ).1)
  have hconst : (∫ _θ in a..b, qval (J_cellBox N j cb Ab Rb).1) =
      (b - a) * qval (J_cellBox N j cb Ab Rb).1 := by simp
  rw [hconst] at hmono
  exact hlowreal.trans (by simpa [a, b] using hmono)

lemma J_cell_upper_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) (hv : 1 ≤ R - 1)
    (hpos : ∀ θ ∈ Set.Icc (Real.pi * (j : ℝ) / (2 * (N : ℝ)))
      (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))),
      1 ≤ JLreal c R θ ∧ 1 ≤ JDreal A R θ ∧ 1 ≤ JEreal R θ ∧ 1 ≤ JQreal c A R θ) :
    (∫ θ in (Real.pi * (j : ℝ) / (2 * (N : ℝ)))..
        (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))), gjGen c A R θ) ≤
      qval (J_cellHigh N j cb Ab Rb).2 := by
  let a : ℝ := Real.pi * (j : ℝ) / (2 * (N : ℝ))
  let b : ℝ := Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))
  have hab : a ≤ b := (cell_grid_basic hN hj).1
  have hpos' : ∀ θ ∈ Set.Icc a b,
      1 ≤ JLreal c R θ ∧ 1 ≤ JDreal A R θ ∧ 1 ≤ JEreal R θ ∧ 1 ≤ JQreal c A R θ := by
    intro θ hθ
    exact hpos θ (by simpa [a, b] using hθ)
  have hbox : ∀ θ ∈ Set.Icc a b, Sound (J_cellBox N j cb Ab Rb) (gjGen c A R θ) := by
    intro θ hθ
    obtain ⟨hL, hD, hE, hQ⟩ := hpos' θ hθ
    exact J_cellBox_sound hN hj hc hA hR (by simpa [a, b] using hθ) hv hL hD hE hQ
  have hQpos : ∀ θ ∈ Set.Icc a b, 0 < JQreal c A R θ := by
    intro θ hθ
    exact zero_lt_one.trans_le (hpos' θ hθ).2.2.2
  have hGint : IntervalIntegrable (fun θ : ℝ => gjGen c A R θ) volume a b :=
    (gjGen_continuousOn hQpos).intervalIntegrable_of_Icc (μ := volume) hab
  have hm := (momentsAt_sound (N := N) (j := j) hN).1
  have hm0 : Sound (M0Box N) (b - a) := by
    have hrm : RMom j N 0 = b - a := rfl
    rw [hrm] at hm
    simpa [momentsAt] using hm
  have hmul := boxMul_sound hm0 (boxPoint_sound (J_cellBox N j cb Ab Rb).2)
  have hhighreal : (b - a) * qval (J_cellBox N j cb Ab Rb).2 ≤
      qval (J_cellHigh N j cb Ab Rb).2 := by
    exact hmul.2
  have hmono := intervalIntegral.integral_mono_on hab hGint
    (intervalIntegrable_const (c := qval (J_cellBox N j cb Ab Rb).2))
    (fun θ hθ => (hbox θ hθ).2)
  have hconst : (∫ _θ in a..b, qval (J_cellBox N j cb Ab Rb).2) =
      (b - a) * qval (J_cellBox N j cb Ab Rb).2 := by simp
  rw [hconst] at hmono
  refine le_trans ?_ hhighreal
  simpa [a, b] using hmono

lemma Js_grid_bounds {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) (hv : 1 ≤ R - 1)
    (hpos : ∀ j < N, ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      1 ≤ JLreal c R θ ∧ 1 ≤ JDreal A R θ ∧ 1 ≤ JEreal R θ ∧ 1 ≤ JQreal c A R θ) :
    qval (∑ j ∈ Finset.range N, (J_cellLow N j cb Ab Rb).1) ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 2), gjGen c A R θ ∧
      (∫ θ in (0 : ℝ)..(Real.pi / 2), gjGen c A R θ) ≤
        qval (∑ j ∈ Finset.range N, (J_cellHigh N j cb Ab Rb).2) := by
  have hNpos : 0 < N := by omega
  have hlow_cell : ∀ j < N, qval (J_cellLow N j cb Ab Rb).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), gjGen c A R θ := by
    intro j hj
    have h := J_cell_lower_sound hN hj hc hA hR hv (by
      simpa [gridAng] using hpos j hj)
    simpa [gridAng] using h
  have high_cell : ∀ j < N,
      (∫ θ in (gridAng N j)..(gridAng N (j + 1)), gjGen c A R θ) ≤
        qval (J_cellHigh N j cb Ab Rb).2 := by
    intro j hj
    have h := J_cell_upper_sound hN hj hc hA hR hv (by
      simpa [gridAng] using hpos j hj)
    simpa [gridAng] using h
  have hint : ∀ j < N, IntervalIntegrable (fun θ : ℝ => gjGen c A R θ) volume
      (gridAng N j) (gridAng N (j + 1)) := by
    intro j hj
    have hb := cell_grid_basic hN hj
    have hab : gridAng N j ≤ gridAng N (j + 1) := by simpa [gridAng] using hb.1
    have hQpos : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
        0 < JQreal c A R θ := by
      intro θ hθ
      exact zero_lt_one.trans_le (hpos j hj θ hθ).2.2.2
    exact (gjGen_continuousOn hQpos).intervalIntegrable_of_Icc (μ := volume) hab
  have hsumint := intervalIntegral.sum_integral_adjacent_intervals
    (a := gridAng N) (n := N) (f := fun θ : ℝ => gjGen c A R θ) (μ := volume) hint
  rw [gridAng_zero N, gridAng_N hNpos] at hsumint
  constructor
  · rw [qval_sum]
    calc
      ∑ j ∈ Finset.range N, qval (J_cellLow N j cb Ab Rb).1
          ≤ ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j + 1)),
              gjGen c A R θ :=
        Finset.sum_le_sum (fun j hj => hlow_cell j (Finset.mem_range.mp hj))
      _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), gjGen c A R θ := hsumint
  · rw [qval_sum]
    calc
      (∫ θ in (0 : ℝ)..(Real.pi / 2), gjGen c A R θ) =
          ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j + 1)),
            gjGen c A R θ := hsumint.symm
      _ ≤ ∑ j ∈ Finset.range N, qval (J_cellHigh N j cb Ab Rb).2 :=
        Finset.sum_le_sum (fun j hj => high_cell j (Finset.mem_range.mp hj))

lemma gJth_eq_gjGen (c s θ : ℝ) : gJth c s θ = gjGen c (Abar s) (Rbar s) θ := by
  rfl

lemma Jdomain_pos {c A R θ : ℝ} (hAc : A < c) (hc : c < -1) (hR : 2 ≤ R) :
    1 ≤ R - 1 ∧ 1 ≤ JLreal c R θ ∧ 1 ≤ JDreal A R θ ∧
      1 ≤ JEreal R θ ∧ 1 ≤ JQreal c A R θ := by
  have hy : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hv0 : 0 ≤ R - 1 := by linarith
  have hvy : 0 ≤ (R - 1) * Real.sin θ ^ 2 := mul_nonneg hv0 hy
  have hv : 1 ≤ R - 1 := by linarith
  have hL : 1 ≤ JLreal c R θ := by
    unfold JLreal
    linarith
  have hD : 1 ≤ JDreal A R θ := by
    unfold JDreal
    linarith
  have hE : 1 ≤ JEreal R θ := by
    unfold JEreal
    linarith
  have hQ : 1 ≤ JQreal c A R θ := by
    unfold JQreal
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hE)]
  exact ⟨hv, hL, hD, hE, hQ⟩

lemma Js_bounds_of_domain {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s) :
    qval (∑ j ∈ Finset.range N, (J_cellLow N j cb Ab Rb).1) ≤ Js c s ∧
      Js c s ≤ qval (∑ j ∈ Finset.range N, (J_cellHigh N j cb Ab Rb).2) := by
  have hp : ∀ θ : ℝ, 1 ≤ Rbar s - 1 ∧ 1 ≤ JLreal c (Rbar s) θ ∧
      1 ≤ JDreal (Abar s) (Rbar s) θ ∧ 1 ≤ JEreal (Rbar s) θ ∧
      1 ≤ JQreal c (Abar s) (Rbar s) θ := by
    intro θ
    exact Jdomain_pos hAlt hcneg hRtwo
  have hg := Js_grid_bounds hN hc hA hR (hp 0).1 (by
    intro j hj θ hθ
    exact (hp θ).2)
  have hJs : Js c s = ∫ θ in (0 : ℝ)..(Real.pi / 2), gjGen c (Abar s) (Rbar s) θ := by
    rw [Js_eq_theta c s hAlt hcneg (by linarith [(hp 0).1])]
    apply intervalIntegral.integral_congr
    intro θ _
    exact gJth_eq_gjGen c s θ
  rw [hJs]
  exact hg

lemma div_le_qval_of_int {p q a : Int} (hq : 0 < q)
    (h : p * SCALE ≤ q * a) : (p : ℝ) / (q : ℝ) ≤ qval a := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [qval, div_le_div_iff₀ hqR RSCALE_pos]
  have h' : ((p * SCALE : Int) : ℝ) ≤ ((q * a : Int) : ℝ) := by exact_mod_cast h
  push_cast at h'
  simpa [RSCALE, mul_comm] using h'

lemma qval_le_div_of_int {p q a : Int} (hq : 0 < q)
    (h : q * a ≤ p * SCALE) : qval a ≤ (p : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [qval, div_le_div_iff₀ RSCALE_pos hqR]
  have h' : ((q * a : Int) : ℝ) ≤ ((p * SCALE : Int) : ℝ) := by exact_mod_cast h
  push_cast at h'
  simpa [RSCALE, mul_comm] using h'

end CD005Interval
