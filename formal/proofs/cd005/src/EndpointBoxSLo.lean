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

lemma N_sLo_val :
    (NBoxA 128 cbRef ATightBox RTightBox).1 = -271932250080 ∧
      (NBoxA 128 cbRef ATightBox RTightBox).2 = -133274792240 := by
  decide +kernel

lemma I512_sLo_val :
    (ITotalBox 512 cbRef ATightBox).1 = 5086760739033528 ∧
      (ITotalBox 512 cbRef ATightBox).2 = 5086955477116502 := by
  decide +kernel

lemma J128_sLo_val :
    (JcosAffineTotalBox 128 cbRef ATightBox RTightBox).1 = 1713411212138128 ∧
      (JcosAffineTotalBox 128 cbRef ATightBox RTightBox).2 = 1713429433799230 := by
  decide +kernel

lemma Nd_sLo_val :
    (NdAffineBox 128 cbFull ATightBox RTightBox).1 = -4581099692634 ∧
      (NdAffineBox 128 cbFull ATightBox RTightBox).2 = -2491255965585 := by
  decide +kernel

lemma P_Lo_L_val :
    (PvalBoxA 192 cbC0LoL ATightBox RTightBox).1 = 1982453070 ∧
      (PvalBoxA 192 cbC0LoL ATightBox RTightBox).2 = 11857104778 := by
  decide +kernel

lemma P_Lo_U_val :
    (PvalBoxA 192 cbC0LoU ATightBox RTightBox).1 = -13695468757 ∧
      (PvalBoxA 192 cbC0LoU ATightBox RTightBox).2 = -3821552139 := by
  decide +kernel

lemma I0_Lo_L_val :
    (ITotalBox 128 cbC0LoL ATightBox).1 = 577090657402655 ∧
      (ITotalBox 128 cbC0LoL ATightBox).2 = 577105632061209 := by
  decide +kernel

lemma I0_Lo_U_val :
    (ITotalBox 128 cbC0LoU ATightBox).1 = 577066283649625 ∧
      (ITotalBox 128 cbC0LoU ATightBox).2 = 577081256701369 := by
  decide +kernel

end CD005Crossing
