import ConcreteWindowAssembly
import WindowFacts
import RatioBoxes
set_option linter.all false

/-!
Round-5 m3 (d7) final scalar window wiring.

`RatioBoxes.obligationRatio_branchStar_c0Fun` (d5, m2) supplies
`ObligationRatio branchStar c0Fun`; `UniformNSignsFinish` (rebuilt here from
the fixed source) supplies `uniformNSigns`.  Therefore `ConcreteWindow`,
`concrete_window_main`, and the full candidate bundle follow from
`ObligationCrossing branchStar c0Fun` alone.  No `ObligationRatio` hypothesis
is left in the interface.
-/

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005WindowAudit
open CD005Scalar

/-- Full `WindowData` certificate conditional only on `ObligationCrossing`. -/
theorem windowData_of_crossing
    (hcross : ObligationCrossing branchStar c0Fun) :
    WindowData Is Js branchStar branchMin c0Fun :=
  windowData_of_cross_ratio hcross obligationRatio_branchStar_c0Fun

/-- `ConcreteWindow` conditional only on `ObligationCrossing`. -/
theorem concreteWindow_of_crossing
    (hcross : ObligationCrossing branchStar c0Fun) :
    ConcreteWindow :=
  concreteWindow_of_cross_ratio hcross obligationRatio_branchStar_c0Fun

/-- The target `concrete_window_main` conditional only on
`ObligationCrossing`. -/
theorem concrete_window_main_of_crossing
    (hcross : ObligationCrossing branchStar c0Fun) :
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
  concrete_window_main_of_cross_ratio hcross obligationRatio_branchStar_c0Fun

/-- Complete candidate bundle conditional only on `ObligationCrossing`. -/
theorem exists_candidate_data_of_crossing
    (hcross : ObligationCrossing branchStar c0Fun) :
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
  exists_candidate_data_of_cross_ratio hcross obligationRatio_branchStar_c0Fun

end CD005WindowAudit

#print axioms CD005Scalar.obligationRatio_branchStar_c0Fun
#print axioms CD005WindowAudit.windowData_of_crossing
#print axioms CD005WindowAudit.concreteWindow_of_crossing
#print axioms CD005WindowAudit.concrete_window_main_of_crossing
#print axioms CD005WindowAudit.exists_candidate_data_of_crossing
