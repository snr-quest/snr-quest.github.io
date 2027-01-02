import CondenserIdentity
import LogPotential
import CondenserMass
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- The completed off-cut Cauchy-transform identity, using the contour proof. -/
theorem cauchyTransformIdentity {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    CauchyTransformIdentity A c := by
  refine ⟨hAc, hc1, ?_, ?_⟩
  · intro z hz
    exact CD005Cauchy.cauchyTransform_eq_gt hAc hc1 hz
  · intro z hzc hz1
    exact CD005Cauchy.cauchyTransform_eq_gap hAc hc1 hzc hz1

theorem totalMass_eq_one {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    totalMass A c = 1 :=
  totalMass_eq_one_of_cauchyTransformIdentity (cauchyTransformIdentity hAc hc1)

theorem hasDerivAt_logPotential_slope_exterior_right_unconditional {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hz : 1 < z) :
    HasDerivAt (logPotential A c) (slope A c z) z :=
  hasDerivAt_logPotential_slope_exterior_right (cauchyTransformIdentity hAc hc1) hz

theorem hasDerivAt_logPotential_slope_gap_unconditional {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hzc : c < z) (hz1 : z < -1) :
    HasDerivAt (logPotential A c) (-slope A c z) z :=
  hasDerivAt_logPotential_slope_gap (cauchyTransformIdentity hAc hc1) hzc hz1

end CD005Condenser

#print axioms CD005Condenser.cauchyTransformIdentity
#print axioms CD005Condenser.totalMass_eq_one
#print axioms CD005Condenser.hasDerivAt_logPotential_slope_exterior_right_unconditional
