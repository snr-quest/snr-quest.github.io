import IntervalCommon
import DerivSigns
set_option linter.all false

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

def giDerivGen (c A θ : ℝ) : ℝ := -(1 / Real.sqrt (Qreal c A θ))

def IdCellBox (N j : Nat) (cb Ab : QBox) : QBox :=
  boxNeg (boxInvPos (boxSqrtPos (I_cellQBox N j cb Ab)))

lemma QI_eq_Qreal (c s θ : ℝ) : QI c s θ = Qreal c (Abar s) θ := by
  have hsin : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hfac : 2 + (-1 - c) * Real.cos θ ^ 2 =
      1 - c - (-1 - c) * Real.sin θ ^ 2 := by
    have h1 : (2 + (-1 - c) * Real.cos θ ^ 2) -
        (1 - c - (-1 - c) * Real.sin θ ^ 2) =
        (-1 - c) * (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) := by ring
    rw [hsin] at h1
    linarith
  unfold QI Qreal
  rw [hfac]
  congr 1
  ring

lemma gIp_eq_giDerivGen (c s θ : ℝ) : gIp c s θ = giDerivGen c (Abar s) θ := by
  unfold gIp giDerivGen
  rw [QI_eq_Qreal]
  ring

lemma IdCellBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab : QBox} {c A θ : ℝ} (hc : Sound cb c) (hA : Sound Ab A) (hcneg : c < -1)
    (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)))
    (hQge : 1 ≤ Qreal c A θ) :
    Sound (IdCellBox N j cb Ab) (giDerivGen c A θ) := by
  have hy : Sound (yCellBox N j) (Real.sin θ ^ 2) := by
    apply yCellBox_sound hN hj
    simpa [gridAng] using hθ
  have hqraw : Sound (QI_cell cb Ab (yCellBox N j)) (Qreal c A θ) := by
    simpa [Qreal] using QI_cell_sound hc hA hy
  have hqbox : Sound (I_cellQBox N j cb Ab) (Qreal c A θ) := by
    simpa [I_cellQBox] using qSafeBox_sound hqraw hQge
  have hsqrt : Sound (boxSqrtPos (I_cellQBox N j cb Ab)) (Real.sqrt (Qreal c A θ)) :=
    boxSqrtPos_sound hqbox (qSafeBox_lo_pos _)
  have hinv : Sound (boxInvPos (boxSqrtPos (I_cellQBox N j cb Ab)))
      (1 / Real.sqrt (Qreal c A θ)) :=
    boxInvPos_sound hsqrt (boxSqrtPos_lo_pos (qSafeBox_lo_pos _))
  have hneg := boxNeg_sound hinv
  simpa [IdCellBox, giDerivGen] using hneg

lemma giDerivGen_continuousOn {c A a b : ℝ}
    (hQge : ∀ θ ∈ Set.Icc a b, 1 ≤ Qreal c A θ) :
    ContinuousOn (fun θ : ℝ => giDerivGen c A θ) (Set.Icc a b) := by
  have hQcont : Continuous (fun θ : ℝ => Qreal c A θ) := by
    unfold Qreal
    fun_prop
  have hden : ContinuousOn (fun θ : ℝ => Real.sqrt (Qreal c A θ)) (Set.Icc a b) :=
    hQcont.continuousOn.sqrt
  have hne : ∀ θ ∈ Set.Icc a b, Real.sqrt (Qreal c A θ) ≠ 0 := by
    intro θ hθ
    exact (Real.sqrt_pos.mpr (zero_lt_one.trans_le (hQge θ hθ))).ne'
  unfold giDerivGen
  exact (continuousOn_const.div hden hne).neg

lemma IsDeriv_bounds {N : Nat} (hN : 2 ≤ N) {cb Ab : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hcneg : c < -1)
    (hQge : ∀ j < N, ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      1 ≤ Qreal c (Abar s) θ) :
    qval (∑ j ∈ Finset.range N, (constCellLow N (IdCellBox N j cb Ab)).1) ≤
        IsDeriv c s ∧
      IsDeriv c s ≤
        qval (∑ j ∈ Finset.range N, (constCellHigh N (IdCellBox N j cb Ab)).2) := by
  have hg := constGrid_bounds hN
    (B := fun j => IdCellBox N j cb Ab) (f := fun θ => giDerivGen c (Abar s) θ)
    (by
      intro j hj θ hθ
      exact IdCellBox_sound hN hj hc hA hcneg hθ (hQge j hj θ hθ))
    (by
      intro j hj
      exact giDerivGen_continuousOn (hQge j hj))
  have hIs : IsDeriv c s = ∫ θ in (0 : ℝ)..(Real.pi / 2), giDerivGen c (Abar s) θ := by
    unfold IsDeriv
    apply intervalIntegral.integral_congr
    intro θ _
    exact gIp_eq_giDerivGen c s θ
  rw [hIs]
  exact hg

lemma IsDeriv_bounds_of_box {N : Nat} (hN : 2 ≤ N) {cb Ab : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hcneg : c < -1)
    (hca : 1 ≤ qval cb.1 - qval Ab.2) :
    qval (∑ j ∈ Finset.range N, (constCellLow N (IdCellBox N j cb Ab)).1) ≤
        IsDeriv c s ∧
      IsDeriv c s ≤
        qval (∑ j ∈ Finset.range N, (constCellHigh N (IdCellBox N j cb Ab)).2) := by
  apply IsDeriv_bounds hN hc hA hcneg
  intro j hj θ hθ
  exact Qreal_ge_one hc hA hcneg hca θ

end CD005Interval
