import IntervalJAffine
import IntervalIdAffine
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

def Nderiv (c s : ℝ) : ℝ :=
  2 * JsDeriv2 c s * Is c s + JsDeriv c s * IsDeriv c s - Js c s * IsDeriv2 c s

lemma hasDerivAt_Nperiod (c s : ℝ) (hA : Abar s < c) (hc : c < -1)
    (hR : 1 < Rbar s) : HasDerivAt (fun z => Nperiod z s) (Nderiv c s) c := by
  have hI := hasDerivAt_Is' c s hA hc
  have hJ := hasDerivAt_Js' c s hA hc hR
  have hId := hasDerivAt_IsDeriv c s hA hc
  have hJd := hasDerivAt_JsDeriv c s hA hc hR
  unfold Nperiod Nderiv
  convert ((hJd.const_mul 2).mul hI).sub (hJ.mul hId) using 1 <;> ring

end CD005Scalar

namespace CD005Interval

def NAffineBox (N : Nat) (cb Ab Rb : QBox) : QBox :=
  NBoxFrom (ITotalBox N cb Ab) (JcosTotalBox N cb Ab Rb)
    (IdAffineTotalBox N cb Ab) (JdAffineTotalBox N cb Ab Rb)

def I2TotalBox (N : Nat) (cb Ab : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (constCellLow N (IppCellBox N j cb Ab)).1,
   ∑ j ∈ Finset.range N, (constCellHigh N (IppCellBox N j cb Ab)).2)

def J2TotalBox (N : Nat) (cb Ab Rb : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (constCellLow N (JppCellBox N j cb Ab Rb)).1,
   ∑ j ∈ Finset.range N, (constCellHigh N (JppCellBox N j cb Ab Rb)).2)

def NdBoxFrom (bI bJ bId bJd bI2 bJ2 : QBox) : QBox :=
  boxAdd
    (boxAdd (boxMul (boxMul (boxConst 2) bJ2) bI) (boxMul bJd bId))
    (boxNeg (boxMul bJ bI2))

def NdAffineBox (N : Nat) (cb Ab Rb : QBox) : QBox :=
  NdBoxFrom (ITotalBox N cb Ab) (JcosTotalBox N cb Ab Rb)
    (IdAffineTotalBox N cb Ab) (JdAffineTotalBox N cb Ab Rb)
    (I2TotalBox N cb Ab) (J2TotalBox N cb Ab Rb)

lemma NAffineBox_sound {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hQge : ∀ j < N, ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      1 ≤ Qreal c (Abar s) θ) :
    Sound (NAffineBox N cb Ab Rb) (Nperiod c s) := by
  have hI : Sound (ITotalBox N cb Ab) (Is c s) := Is_bounds hN hc hA hAlt hcneg hQge
  have hJ : Sound (JcosTotalBox N cb Ab Rb) (Js c s) :=
    Js_cos_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo
  have hId : Sound (IdAffineTotalBox N cb Ab) (IsDeriv c s) :=
    IsDeriv_affine_bounds hN hc hA hQge
  have hJd : Sound (JdAffineTotalBox N cb Ab Rb) (JsDeriv c s) :=
    JsDeriv_affine_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo
  unfold NAffineBox Nperiod
  convert NBoxFrom_sound hI hJ hId hJd using 1 <;> ring

lemma NAffineBox_sound_of_box {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hca : 1 ≤ qval cb.1 - qval Ab.2) :
    Sound (NAffineBox N cb Ab Rb) (Nperiod c s) := by
  apply NAffineBox_sound hN hc hA hR hAlt hcneg hRtwo
  intro j hj θ hθ
  exact Qreal_ge_one hc hA hcneg hca θ

lemma NdBoxFrom_sound {bI bJ bId bJd bI2 bJ2 : QBox} {I J Id Jd I2 J2 : ℝ}
    (hI : Sound bI I) (hJ : Sound bJ J) (hId : Sound bId Id) (hJd : Sound bJd Jd)
    (hI2 : Sound bI2 I2) (hJ2 : Sound bJ2 J2) :
    Sound (NdBoxFrom bI bJ bId bJd bI2 bJ2) (2 * J2 * I + Jd * Id - J * I2) := by
  have h1 := boxMul_sound (boxMul_sound (boxConst_sound 2) hJ2) hI
  have h2 := boxMul_sound hJd hId
  have h3 := boxMul_sound hJ hI2
  have h := boxAdd_sound (boxAdd_sound h1 h2) (boxNeg_sound h3)
  unfold NdBoxFrom
  convert h using 1 <;> ring

lemma NdAffineBox_sound {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hQge : ∀ j < N, ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      1 ≤ Qreal c (Abar s) θ) :
    Sound (NdAffineBox N cb Ab Rb) (Nderiv c s) := by
  have hI : Sound (ITotalBox N cb Ab) (Is c s) := Is_bounds hN hc hA hAlt hcneg hQge
  have hJ : Sound (JcosTotalBox N cb Ab Rb) (Js c s) :=
    Js_cos_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo
  have hId : Sound (IdAffineTotalBox N cb Ab) (IsDeriv c s) :=
    IsDeriv_affine_bounds hN hc hA hQge
  have hJd : Sound (JdAffineTotalBox N cb Ab Rb) (JsDeriv c s) :=
    JsDeriv_affine_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo
  have hI2 : Sound (I2TotalBox N cb Ab) (IsDeriv2 c s) := IsDeriv2_bounds hN hc hA hQge
  have hJ2 : Sound (J2TotalBox N cb Ab Rb) (JsDeriv2 c s) :=
    JsDeriv2_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo
  unfold NdAffineBox Nderiv
  convert NdBoxFrom_sound hI hJ hId hJd hI2 hJ2 using 1 <;> ring

lemma NdAffineBox_sound_of_box {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hca : 1 ≤ qval cb.1 - qval Ab.2) :
    Sound (NdAffineBox N cb Ab Rb) (Nderiv c s) := by
  apply NdAffineBox_sound hN hc hA hR hAlt hcneg hRtwo
  intro j hj θ hθ
  exact Qreal_ge_one hc hA hcneg hca θ

lemma Nperiod_pos_of_affine {N : Nat} {cb Ab Rb : QBox} {c s : ℝ}
    (h : Sound (NAffineBox N cb Ab Rb) (Nperiod c s))
    (hpos : 0 < (NAffineBox N cb Ab Rb).1) : 0 < Nperiod c s := by
  have hq : 0 < qval (NAffineBox N cb Ab Rb).1 := by
    unfold qval
    exact div_pos (by exact_mod_cast hpos) RSCALE_pos
  exact hq.trans_le h.1

lemma Nperiod_neg_of_affine {N : Nat} {cb Ab Rb : QBox} {c s : ℝ}
    (h : Sound (NAffineBox N cb Ab Rb) (Nperiod c s))
    (hneg : (NAffineBox N cb Ab Rb).2 < 0) : Nperiod c s < 0 := by
  have hq : qval (NAffineBox N cb Ab Rb).2 < 0 := by
    unfold qval
    exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) RSCALE_pos
  exact h.2.trans_lt hq

lemma Nderiv_pos_of_affine {N : Nat} {cb Ab Rb : QBox} {c s : ℝ}
    (h : Sound (NdAffineBox N cb Ab Rb) (Nderiv c s))
    (hpos : 0 < (NdAffineBox N cb Ab Rb).1) : 0 < Nderiv c s := by
  have hq : 0 < qval (NdAffineBox N cb Ab Rb).1 := by
    unfold qval
    exact div_pos (by exact_mod_cast hpos) RSCALE_pos
  exact hq.trans_le h.1

lemma Nderiv_neg_of_affine {N : Nat} {cb Ab Rb : QBox} {c s : ℝ}
    (h : Sound (NdAffineBox N cb Ab Rb) (Nderiv c s))
    (hneg : (NdAffineBox N cb Ab Rb).2 < 0) : Nderiv c s < 0 := by
  have hq : qval (NdAffineBox N cb Ab Rb).2 < 0 := by
    unfold qval
    exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) RSCALE_pos
  exact h.2.trans_lt hq

end CD005Interval
