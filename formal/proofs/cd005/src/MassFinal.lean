import CondenserIdentity
import MassResidue
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

/-- The complete off-cut Cauchy-transform identity for the two-plate condenser. -/
lemma cauchyTransformIdentity_final {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    CauchyTransformIdentity A c := by
  refine ⟨hAc, hc1, ?_, ?_⟩
  · intro z hz
    exact cauchyTransform_eq_gt hAc hc1 hz
  · intro z hzc hz1
    exact cauchyTransform_eq_gap hAc hc1 hzc hz1

/-- The two-plate condenser density has total mass one, unconditionally. -/
lemma condenserMass_eq_one {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    condenserMass A c = 1 :=
  condenserMass_eq_one_of_identity (cauchyTransformIdentity_final hAc hc1)

#print axioms CD005Cauchy.cauchyTransformIdentity_final
#print axioms CD005Cauchy.condenserMass_eq_one

end CD005Cauchy
