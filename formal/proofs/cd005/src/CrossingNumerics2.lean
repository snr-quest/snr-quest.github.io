import CrossingNumerics
import IntervalRoot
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

def NdBoxA (N : Nat) (cb Ab Rb : QBox) : QBox :=
  NdBoxFrom (ITotalBox N cb Ab) (JcosAffineTotalBox N cb Ab Rb)
    (IdAffineTotalBox N cb Ab) (JdAffineTotalBox N cb Ab Rb)
    (I2TotalBox N cb Ab) (J2TotalBox N cb Ab Rb)

lemma NdBoxA_sound {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hRle : Rbar s ≤ 5 / 2) (hQge : ∀ j < N,
      ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), 1 ≤ Qreal c (Abar s) θ) :
    Sound (NdBoxA N cb Ab Rb) (Nderiv c s) := by
  have hI : Sound (ITotalBox N cb Ab) (Is c s) := Is_bounds hN hc hA hAlt hcneg hQge
  have hJ : Sound (JcosAffineTotalBox N cb Ab Rb) (Js c s) :=
    Js_affine_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo hRle
  have hId : Sound (IdAffineTotalBox N cb Ab) (IsDeriv c s) :=
    IsDeriv_affine_bounds hN hc hA hQge
  have hJd : Sound (JdAffineTotalBox N cb Ab Rb) (JsDeriv c s) :=
    JsDeriv_affine_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo
  have hI2 : Sound (I2TotalBox N cb Ab) (IsDeriv2 c s) := IsDeriv2_bounds hN hc hA hQge
  have hJ2 : Sound (J2TotalBox N cb Ab Rb) (JsDeriv2 c s) :=
    JsDeriv2_bounds_of_domain hN hc hA hR hAlt hcneg hRtwo
  unfold NdBoxA Nderiv
  convert NdBoxFrom_sound hI hJ hId hJd hI2 hJ2 using 1 <;> ring

lemma NdBoxA_sound_of_box {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hRle : Rbar s ≤ 5 / 2) (hca : 1 ≤ qval cb.1 - qval Ab.2) :
    Sound (NdBoxA N cb Ab Rb) (Nderiv c s) :=
  NdBoxA_sound hN hc hA hR hAlt hcneg hRtwo hRle
    (fun j hj θ _hθ => Qreal_ge_one hc hA hcneg hca θ)

end CD005Crossing
