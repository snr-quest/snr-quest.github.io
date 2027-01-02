import JsAffine
import RatioBoxes
import UniformNSignsFinish
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval

namespace CD005Crossing

/-- New upper Nperiod box using the affine `Js` quadrature. -/
def NBoxA (N : Nat) (cb Ab Rb : QBox) : QBox :=
  NBoxFrom (ITotalBox N cb Ab) (JcosAffineTotalBox N cb Ab Rb)
    (IdAffineTotalBox N cb Ab) (JdAffineTotalBox N cb Ab Rb)

lemma NBoxA_sound {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hRle : Rbar s ≤ 5 / 2) (hQge : ∀ j < N,
      ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), 1 ≤ Qreal c (Abar s) θ) :
    Sound (NBoxA N cb Ab Rb) (Nperiod c s) := by
  have hI : Sound (ITotalBox N cb Ab) (Is c s) := Is_bounds hN hc hA hAlt hcneg hQge
  have hJ : Sound (JcosAffineTotalBox N cb Ab Rb) (Js c s) :=
    Js_affine_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo hRle
  have hId : Sound (IdAffineTotalBox N cb Ab) (IsDeriv c s) :=
    IsDeriv_affine_bounds hN hc hA hQge
  have hJd : Sound (JdAffineTotalBox N cb Ab Rb) (JsDeriv c s) :=
    JsDeriv_affine_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo
  unfold NBoxA Nperiod
  convert NBoxFrom_sound hI hJ hId hJd using 1 <;> ring

lemma NBoxA_sound_of_box {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hRle : Rbar s ≤ 5 / 2) (hca : 1 ≤ qval cb.1 - qval Ab.2) :
    Sound (NBoxA N cb Ab Rb) (Nperiod c s) :=
  NBoxA_sound hN hc hA hR hAlt hcneg hRtwo hRle
    (fun j hj θ _hθ => Qreal_ge_one hc hA hcneg hca θ)

def PvalBoxA (N : Nat) (cb Ab Rb : QBox) : QBox :=
  boxSub (ITotalBox N cb Ab) (JcosAffineTotalBox N cb Ab Rb)

lemma PvalBoxA_sound {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hRle : Rbar s ≤ 5 / 2) (hQge : ∀ j < N,
      ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), 1 ≤ Qreal c (Abar s) θ) :
    Sound (PvalBoxA N cb Ab Rb) (Pval c s) := by
  have hI : Sound (ITotalBox N cb Ab) (Is c s) := Is_bounds hN hc hA hAlt hcneg hQge
  have hJ : Sound (JcosAffineTotalBox N cb Ab Rb) (Js c s) :=
    Js_affine_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo hRle
  unfold PvalBoxA Pval
  exact boxSub_sound hI hJ

lemma PvalBoxA_sound_of_box {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hRle : Rbar s ≤ 5 / 2) (hca : 1 ≤ qval cb.1 - qval Ab.2) :
    Sound (PvalBoxA N cb Ab Rb) (Pval c s) :=
  PvalBoxA_sound hN hc hA hR hAlt hcneg hRtwo hRle
    (fun j hj θ _hθ => Qreal_ge_one hc hA hcneg hca θ)

lemma nperiod_pos_of_NBoxA {N : Nat} {cb Ab Rb : QBox} {c s : ℝ}
    (h : Sound (NBoxA N cb Ab Rb) (Nperiod c s))
    (hpos : 0 < (NBoxA N cb Ab Rb).1) : 0 < Nperiod c s := by
  have hq : 0 < qval (NBoxA N cb Ab Rb).1 := by
    unfold qval; exact div_pos (by exact_mod_cast hpos) RSCALE_pos
  exact hq.trans_le h.1

lemma nperiod_neg_of_NBoxA {N : Nat} {cb Ab Rb : QBox} {c s : ℝ}
    (h : Sound (NBoxA N cb Ab Rb) (Nperiod c s))
    (hneg : (NBoxA N cb Ab Rb).2 < 0) : Nperiod c s < 0 := by
  have hq : qval (NBoxA N cb Ab Rb).2 < 0 := by
    unfold qval; exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) RSCALE_pos
  exact h.2.trans_lt hq

lemma pval_pos_of_PvalBoxA {N : Nat} {cb Ab Rb : QBox} {c s : ℝ}
    (h : Sound (PvalBoxA N cb Ab Rb) (Pval c s))
    (hpos : 0 < (PvalBoxA N cb Ab Rb).1) : 0 < Pval c s := by
  have hq : 0 < qval (PvalBoxA N cb Ab Rb).1 := by
    unfold qval; exact div_pos (by exact_mod_cast hpos) RSCALE_pos
  exact hq.trans_le h.1

lemma pval_neg_of_PvalBoxA {N : Nat} {cb Ab Rb : QBox} {c s : ℝ}
    (h : Sound (PvalBoxA N cb Ab Rb) (Pval c s))
    (hneg : (PvalBoxA N cb Ab Rb).2 < 0) : Pval c s < 0 := by
  have hq : qval (PvalBoxA N cb Ab Rb).2 < 0 := by
    unfold qval; exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) RSCALE_pos
  exact h.2.trans_lt hq

end CD005Crossing
