import IntervalSecond
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Scalar

def Nperiod (c s : ℝ) : ℝ :=
  2 * JsDeriv c s * Is c s - Js c s * IsDeriv c s

end CD005Scalar

namespace CD005Interval

def ITotalBox (N : Nat) (cb Ab : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (I_cellLow N j cb Ab).1,
   ∑ j ∈ Finset.range N, (I_cellHigh N j cb Ab).2)

def JTotalBox (N : Nat) (cb Ab Rb : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (J_cellLow N j cb Ab Rb).1,
   ∑ j ∈ Finset.range N, (J_cellHigh N j cb Ab Rb).2)

def IdTotalBox (N : Nat) (cb Ab : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (constCellLow N (IdCellBox N j cb Ab)).1,
   ∑ j ∈ Finset.range N, (constCellHigh N (IdCellBox N j cb Ab)).2)

def JdTotalBox (N : Nat) (cb Ab Rb : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (constCellLow N (JdCellBox N j cb Ab Rb)).1,
   ∑ j ∈ Finset.range N, (constCellHigh N (JdCellBox N j cb Ab Rb)).2)

def NBoxFrom (bI bJ bId bJd : QBox) : QBox :=
  boxSub (boxMul (boxMul (boxConst 2) bJd) bI) (boxMul bJ bId)

def NCellBox (N : Nat) (cb Ab Rb : QBox) : QBox :=
  NBoxFrom (ITotalBox N cb Ab) (JTotalBox N cb Ab Rb)
    (IdTotalBox N cb Ab) (JdTotalBox N cb Ab Rb)

lemma NBoxFrom_sound {bI bJ bId bJd : QBox} {I J Id Jd : ℝ}
    (hI : Sound bI I) (hJ : Sound bJ J) (hId : Sound bId Id) (hJd : Sound bJd Jd) :
    Sound (NBoxFrom bI bJ bId bJd) (2 * Jd * I - J * Id) := by
  have hleft := boxMul_sound (boxMul_sound (boxConst_sound 2) hJd) hI
  have hright := boxMul_sound hJ hId
  have h := boxSub_sound hleft hright
  unfold NBoxFrom
  convert h using 1 <;> ring

lemma NCellBox_sound_of_bounds {N : Nat} {cb Ab Rb : QBox} {c s : ℝ}
    (hI : qval (ITotalBox N cb Ab).1 ≤ Is c s ∧ Is c s ≤ qval (ITotalBox N cb Ab).2)
    (hJ : qval (JTotalBox N cb Ab Rb).1 ≤ Js c s ∧ Js c s ≤ qval (JTotalBox N cb Ab Rb).2)
    (hId : qval (IdTotalBox N cb Ab).1 ≤ IsDeriv c s ∧
      IsDeriv c s ≤ qval (IdTotalBox N cb Ab).2)
    (hJd : qval (JdTotalBox N cb Ab Rb).1 ≤ JsDeriv c s ∧
      JsDeriv c s ≤ qval (JdTotalBox N cb Ab Rb).2) :
    Sound (NCellBox N cb Ab Rb) (Nperiod c s) := by
  have h := NBoxFrom_sound hI hJ hId hJd
  simpa [NCellBox, Nperiod, mul_assoc] using h

lemma Nperiod_cell_sound {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hQge : ∀ j < N, ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      1 ≤ Qreal c (Abar s) θ) :
    Sound (NCellBox N cb Ab Rb) (Nperiod c s) := by
  apply NCellBox_sound_of_bounds
  · exact Is_bounds hN hc hA hAlt hcneg hQge
  · exact Js_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo
  · exact IsDeriv_bounds hN hc hA hcneg hQge
  · exact JsDeriv_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo

lemma Nperiod_cell_sound_of_box {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hca : 1 ≤ qval cb.1 - qval Ab.2) :
    Sound (NCellBox N cb Ab Rb) (Nperiod c s) := by
  apply Nperiod_cell_sound hN hc hA hR hAlt hcneg hRtwo
  intro j hj θ hθ
  exact Qreal_ge_one hc hA hcneg hca θ

lemma Nperiod_pos_of_cell {N : Nat} {cb Ab Rb : QBox} {c s : ℝ}
    (h : Sound (NCellBox N cb Ab Rb) (Nperiod c s))
    (hpos : 0 < (NCellBox N cb Ab Rb).1) : 0 < Nperiod c s := by
  have hq : 0 < qval (NCellBox N cb Ab Rb).1 := by
    unfold qval
    exact div_pos (by exact_mod_cast hpos) RSCALE_pos
  exact hq.trans_le h.1

lemma Nperiod_neg_of_cell {N : Nat} {cb Ab Rb : QBox} {c s : ℝ}
    (h : Sound (NCellBox N cb Ab Rb) (Nperiod c s))
    (hneg : (NCellBox N cb Ab Rb).2 < 0) : Nperiod c s < 0 := by
  have hq : qval (NCellBox N cb Ab Rb).2 < 0 := by
    unfold qval
    exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) RSCALE_pos
  exact h.2.trans_lt hq

end CD005Interval
