import UniformNSignsFinish
import WindowInterfaceAudit
set_option linter.all false

/-!
Round-5 m3 (d7): concrete window assembly from the two remaining scalar
obligations.  `uniformNSigns` (proved in `UniformNSignsFinish`) is folded in,
so only `ObligationCrossing` and `ObligationRatio` remain as explicit
hypotheses.  Everything is checked in the official Lean 4.36 closure.
-/

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005WindowAudit
open CD005Scalar

/-- The two scalar obligations left after `uniformNSigns`. -/
def ConcreteScalarObligations : Prop :=
  ObligationCrossing branchStar c0Fun ∧ ObligationRatio branchStar c0Fun

/-- The full concrete `WindowData` certificate follows from the two scalar
obligations, with `uniformNSigns` discharged inside. -/
theorem windowData_of_cross_ratio
    (hcross : ObligationCrossing branchStar c0Fun)
    (hratio : ObligationRatio branchStar c0Fun) :
    WindowData Is Js branchStar branchMin c0Fun := by
  rw [concreteWindow_components]
  exact ⟨obligationBranches_branchStar,
    obligationMonotonicity_of_uniformNSigns uniformNSigns,
    hcross, hratio, obligationContinuity_branchStar⟩

/-- `ConcreteWindow` from the two scalar obligations. -/
theorem concreteWindow_of_cross_ratio
    (hcross : ObligationCrossing branchStar c0Fun)
    (hratio : ObligationRatio branchStar c0Fun) :
    ConcreteWindow :=
  ⟨branchStar, branchMin, c0Fun, windowData_of_cross_ratio hcross hratio⟩

/-- The two-obligation version of `concrete_window_main`. -/
theorem concrete_window_main_of_cross_ratio
    (hcross : ObligationCrossing branchStar c0Fun)
    (hratio : ObligationRatio branchStar c0Fun) :
    ∃ s0 : ℝ, sLo < s0 ∧ s0 < sHi ∧
      (∃ cstar cmin c0 : ℝ → ℝ,
        WindowData Is Js cstar cmin c0 ∧
        HOf Is Js cstar c0 s0 = 0 ∧
        (∀ s ∈ Set.Icc sLo sHi, 0 < HOf Is Js cstar c0 s →
          ∀ c ∈ Set.Icc (Abar s) (c0 s), c ≠ cstar s →
            Phis c s < Phis (cstar s) s) ∧
        (∀ s ∈ Set.Icc sLo sHi, HOf Is Js cstar c0 s < 0 →
          ∀ c ∈ Set.Icc (Abar s) (c0 s), c ≠ c0 s →
            Phis c s < Phis (c0 s) s) ∧
        0 < branchX (Is (cstar s0) s0) ∧ 0 < branchX (Is (c0 s0) s0) ∧
        ((29 : ℝ) / 10 < branchX (Is (c0 s0) s0) / branchX (Is (cstar s0) s0) ∧
          branchX (Is (c0 s0) s0) / branchX (Is (cstar s0) s0) < (31 : ℝ) / 10)) :=
  concrete_window_main (concreteWindow_of_cross_ratio hcross hratio)

/-- Complete candidate bundle: crossing root `s0`, validity of `candOf s0`,
branch `branchX` identities, and the branch positivity/order data needed by
the analytic assembly. -/
theorem exists_candidate_data_of_cross_ratio
    (hcross : ObligationCrossing branchStar c0Fun)
    (hratio : ObligationRatio branchStar c0Fun) :
    ∃ s0 : ℝ, sLo < s0 ∧ s0 < sHi ∧
      HOf Is Js branchStar c0Fun s0 = 0 ∧
      RT5.valid (candOf s0) ∧
      branchX (Is (branchStar s0) s0) = (candOf s0).a ∧
      branchX (Is (c0Fun s0) s0) = (candOf s0).b ∧
      0 < Is (branchStar s0) s0 ∧
      0 < Js (branchStar s0) s0 ∧
      Js (branchStar s0) s0 ≤ Is (branchStar s0) s0 ∧
      0 < Is (c0Fun s0) s0 ∧
      0 < Js (c0Fun s0) s0 ∧
      Js (c0Fun s0) s0 = Is (c0Fun s0) s0 :=
  exists_candidate_data_of_windowData (windowData_of_cross_ratio hcross hratio)

/-- Bundled form of the same result. -/
theorem exists_candidate_data_of_obligations
    (h : ConcreteScalarObligations) :
    ∃ s0 : ℝ, sLo < s0 ∧ s0 < sHi ∧
      HOf Is Js branchStar c0Fun s0 = 0 ∧
      RT5.valid (candOf s0) ∧
      branchX (Is (branchStar s0) s0) = (candOf s0).a ∧
      branchX (Is (c0Fun s0) s0) = (candOf s0).b ∧
      0 < Is (branchStar s0) s0 ∧
      0 < Js (branchStar s0) s0 ∧
      Js (branchStar s0) s0 ≤ Is (branchStar s0) s0 ∧
      0 < Is (c0Fun s0) s0 ∧
      0 < Js (c0Fun s0) s0 ∧
      Js (c0Fun s0) s0 = Is (c0Fun s0) s0 :=
  exists_candidate_data_of_cross_ratio h.1 h.2

end CD005WindowAudit

#print axioms CD005WindowAudit.windowData_of_cross_ratio
#print axioms CD005WindowAudit.concreteWindow_of_cross_ratio
#print axioms CD005WindowAudit.concrete_window_main_of_cross_ratio
#print axioms CD005WindowAudit.exists_candidate_data_of_cross_ratio
#print axioms CD005WindowAudit.exists_candidate_data_of_obligations
