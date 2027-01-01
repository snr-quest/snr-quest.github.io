import QuantileNodeModel
import ComplexPlate
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Nodal

open CD005Condenser

/-- Unconditional PotentialSpec for the genuine logarithmic condenser
potential, from plate constancy. -/
theorem potentialSpec_globalLogPotential_unconditional {A c R : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    PotentialSpec A c R (globalLogPotential A c) :=
  potentialSpec_globalLogPotential hAc hc1 hR1 (plateConstancy hAc hc1)

/-- Unconditional quantile `PotentialNodeModel`. -/
noncomputable def quantilePotentialNodeModel_unconditional {A c R : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    PotentialNodeModel A c R :=
  quantilePotentialNodeModel hAc hc1 hR1 (plateConstancy hAc hc1)

/-- Unconditional literal model-pole lower bound with exact condenser rates. -/
theorem eventual_modelPole_lower_bound_unconditional {A c R δ : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R)
    (hδ : 0 < δ) (hδI : δ < Iint A c - Jint A R c) :
    ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m R A c P ε M →
        Real.exp (-(m : ℝ) * (Jint A R c + δ)) < ε ∨
          Real.exp ((m : ℝ) * ((Iint A c - Jint A R c) - δ)) < M :=
  eventual_modelPole_lower_bound_quantile hAc hc1 hR1 (plateConstancy hAc hc1) hδ hδI

/-- Margin form: every high-degree approximation of the model pole is either
exponentially wrong on `[-1,1]` or grows beyond `1` on the left plate. -/
theorem eventual_modelPole_exclusion_unconditional {A c R β : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R)
    (hβ : Jint A R c < β) (hγ : 0 < Iint A c - Jint A R c) :
    ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m R A c P ε M →
        Real.exp (-(m : ℝ) * β) < ε ∨ 1 < M :=
  eventual_modelPole_exclusion_of_margin (I := Iint A c) (J := Jint A R c)
    rfl rfl hβ hγ (quantilePotentialNodeModel_unconditional hAc hc1 hR1)

#print axioms CD005Nodal.potentialSpec_globalLogPotential_unconditional
#print axioms CD005Nodal.quantilePotentialNodeModel_unconditional
#print axioms CD005Nodal.eventual_modelPole_lower_bound_unconditional
#print axioms CD005Nodal.eventual_modelPole_exclusion_unconditional

end CD005Nodal
