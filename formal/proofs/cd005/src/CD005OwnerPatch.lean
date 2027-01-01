import SOfCrossing
import HOfStrictAnti
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5

namespace CD005OwnerPatch

theorem S_closed : ∃ t : RT5.Candidate, RT5.valid t ∧ RT5.Switch t :=
  CD005WindowAudit.cd005_S_of_crossing CD005Crossing.obligationCrossing_branchStar

theorem X_closed : ∃ t : RT5.Candidate, RT5.valid t ∧ RT5.Localize t :=
  CD005WindowAudit.cd005_X_of_crossing CD005Crossing.obligationCrossing_branchStar

theorem Joint_closed : RT5.Joint :=
  CD005WindowAudit.cd005_Joint_of_crossing CD005Crossing.obligationCrossing_branchStar

theorem Conjecture_closed : LCD005_SamplingPhaseTransition.Conjecture :=
  CD005WindowAudit.cd005_root_of_crossing CD005Crossing.obligationCrossing_branchStar

theorem all_closed :
    (∃ t : RT5.Candidate, RT5.valid t ∧ RT5.Switch t) ∧
    (∃ t : RT5.Candidate, RT5.valid t ∧ RT5.Localize t) ∧
    RT5.Joint ∧ LCD005_SamplingPhaseTransition.Conjecture :=
  ⟨S_closed, X_closed, Joint_closed, Conjecture_closed⟩

end CD005OwnerPatch
