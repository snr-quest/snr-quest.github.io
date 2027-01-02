import WindowConcreteFinal
import WindowDataLeaf
import BudgetInlineSource
set_option linter.all false

/-!
Round-5 m3 (d7): complete module-level reduction of CD-005-S to the single
scalar obligation `ObligationCrossing branchStar c0Fun`.

`WindowConcreteFinal.windowData_of_crossing` (this directory) turns
`ObligationCrossing` into the concrete `WindowData` certificate, and d2/m4's
`CD005Concrete.branchWindowData_switch_localize` (`WindowDataLeaf.lean`) turns
that certificate into a valid candidate satisfying `Switch`.  Both halves were
checked with standard axioms only.

Build note: this file must be elaborated with the m4 closure root before this
directory's `src` in `LEAN_PATH` (so that `ScalarLocalization_m8` resolves to
m4's version importing `CD005AnalyticInterfaceMinimal`, avoiding the duplicate
`CD005Scalar.branchX` declaration); see `check_soncrossing.sh`.
-/

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5

namespace CD005WindowAudit

theorem cd005_S_of_crossing
    (hcross : CD005Scalar.ObligationCrossing CD005Scalar.branchStar CD005Scalar.c0Fun) :
    ∃ t : RT5.Candidate, RT5.valid t ∧ RT5.Switch t := by
  have hW : CD005Scalar.WindowData CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.branchMin CD005Scalar.c0Fun :=
    CD005WindowAudit.windowData_of_crossing hcross
  obtain ⟨t, ht, hS, _hL⟩ := CD005Concrete.branchWindowData_switch_localize hW
  exact ⟨t, ht, hS⟩


/-- CD-005-X (localization) from `ObligationCrossing` alone, via the same
`WindowDataLeaf` theorem (which returns both `Switch` and `Localize`). -/
theorem cd005_X_of_crossing
    (hcross : CD005Scalar.ObligationCrossing CD005Scalar.branchStar CD005Scalar.c0Fun) :
    ∃ t : RT5.Candidate, RT5.valid t ∧ RT5.Localize t := by
  have hW : CD005Scalar.WindowData CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.branchMin CD005Scalar.c0Fun :=
    CD005WindowAudit.windowData_of_crossing hcross
  obtain ⟨t, ht, _hS, hL⟩ := CD005Concrete.branchWindowData_switch_localize hW
  exact ⟨t, ht, hL⟩


/-- CD-005-JOINT from `ObligationCrossing` alone.  `Budget` for every valid
candidate is the re-verified `CD005BudgetInline.budget_all_inline` theorem
(BudgetInlineSource.lean, official closure, standard axioms). -/
theorem cd005_Joint_of_crossing
    (hcross : CD005Scalar.ObligationCrossing CD005Scalar.branchStar CD005Scalar.c0Fun) :
    RT5.Joint := by
  have hW : CD005Scalar.WindowData CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.branchMin CD005Scalar.c0Fun :=
    CD005WindowAudit.windowData_of_crossing hcross
  obtain ⟨t, ht, hS, hL⟩ := CD005Concrete.branchWindowData_switch_localize hW
  have hB : RT5.Budget t := CD005BudgetInline.budget_all_inline t ht
  exact ⟨t, ht, hS, hL, hB⟩

/-- CD-005 root conjecture from `ObligationCrossing` alone, via the verified
`RootJoin` transport in the minimal analytic interface. -/
theorem cd005_root_of_crossing
    (hcross : CD005Scalar.ObligationCrossing CD005Scalar.branchStar CD005Scalar.c0Fun) :
    LCD005_SamplingPhaseTransition.Conjecture :=
  CD005Gap.rootJoin_transport (cd005_Joint_of_crossing hcross)

end CD005WindowAudit

#print axioms CD005WindowAudit.cd005_S_of_crossing
#print axioms CD005WindowAudit.cd005_X_of_crossing
#print axioms CD005WindowAudit.cd005_Joint_of_crossing
#print axioms CD005WindowAudit.cd005_root_of_crossing
