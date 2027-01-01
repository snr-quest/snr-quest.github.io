import EndpointDefs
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

lemma N_sHi_val :
    (NBoxA 128 cbRef AHiTightBox RHiTightBox).1 = -188530983316 ∧
      (NBoxA 128 cbRef AHiTightBox RHiTightBox).2 = -49660320831 := by
  decide +kernel

lemma I512_sHi_val :
    (ITotalBox 512 cbRef AHiTightBox).1 = 5088218282276909 ∧
      (ITotalBox 512 cbRef AHiTightBox).2 = 5088413153226560 := by
  decide +kernel

lemma J128_sHi_val :
    (JcosAffineTotalBox 128 cbRef AHiTightBox RHiTightBox).1 = 1713312981141343 ∧
      (JcosAffineTotalBox 128 cbRef AHiTightBox RHiTightBox).2 = 1713331185948331 := by
  decide +kernel

lemma P_Hi_L_val :
    (PvalBoxA 192 cbC0HiL AHiTightBox RHiTightBox).1 = 23567929015 ∧
      (PvalBoxA 192 cbC0HiL AHiTightBox RHiTightBox).2 = 33434726061 := by
  decide +kernel

lemma P_Hi_U_val :
    (PvalBoxA 192 cbC0HiU AHiTightBox RHiTightBox).1 = -15641533778 ∧
      (PvalBoxA 192 cbC0HiU AHiTightBox RHiTightBox).2 = -5776573985 := by
  decide +kernel

lemma I0_Hi_L_val :
    (ITotalBox 128 cbC0HiL AHiTightBox).1 = 576995997117607 ∧
      (ITotalBox 128 cbC0HiL AHiTightBox).2 = 577010961623381 := by
  decide +kernel

lemma I0_Hi_U_val :
    (ITotalBox 128 cbC0HiU AHiTightBox).1 = 576935045861758 ∧
      (ITotalBox 128 cbC0HiU AHiTightBox).2 = 576950006351830 := by
  decide +kernel

end CD005Crossing
