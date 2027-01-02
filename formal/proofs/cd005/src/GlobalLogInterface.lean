import CD005AnalyticInterfaceMinimal
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5

namespace CD005Scalar

/-- The competitor half of m6's `GlobalLogModel`, with exactly the same `near`
quantifier order and `η * sqrt C` error. -/
def GlobalUpperModel (t : RT5.Candidate) (left : Bool) (I J : ℝ) : Prop :=
  RT5.near t left (fun η s C =>
    ∃ v : Plan, allowed C v ∧ 0 < radius s v ∧
      Real.log (radius s v) ≤
        -Real.sqrt C * (branchPeak I J - η) + η * Real.sqrt C)

/-- The optimal-plan lower-bound half of m6's `GlobalLogModel`.  This is the
exact residual interface for model-pole and actual-target transport. -/
def GlobalLowerModel (t : RT5.Candidate) (left : Bool) (I J : ℝ) : Prop :=
  RT5.near t left (fun η s C =>
    ∀ p : Plan, optimal s C p → 0 < radius s p ∧
      -Real.sqrt C * branchE I J (RT5.x C p) - η * Real.sqrt C ≤
        Real.log (radius s p))

/-- The two independently proved `near` estimates assemble into m6's original
`GlobalLogModel`; the parameter cutoff is the minimum and the budget cutoff is
the maximum. -/
theorem globalLogModel_of_globalUpperModel_globalLowerModel
    {t : RT5.Candidate} {left : Bool} {I J : ℝ}
    (hU : GlobalUpperModel t left I J) (hL : GlobalLowerModel t left I J) :
    GlobalLogModel t left I J := by
  intro η hη
  obtain ⟨δU, hδU, hU'⟩ := hU η hη
  obtain ⟨δL, hδL, hL'⟩ := hL η hη
  refine ⟨min δU δL, lt_min hδU hδL, ?_⟩
  intro s hs0 hs8 hside hdist
  have hdistU : |s - t.s₀| < δU :=
    lt_of_lt_of_le hdist (min_le_left _ _)
  have hdistL : |s - t.s₀| < δL :=
    lt_of_lt_of_le hdist (min_le_right _ _)
  obtain ⟨CU, hCU, hUC⟩ := hU' s hs0 hs8 hside hdistU
  obtain ⟨CL, hCL, hLC⟩ := hL' s hs0 hs8 hside hdistL
  refine ⟨max CU CL, by positivity, ?_⟩
  intro C hC
  exact ⟨hUC C (le_trans (le_max_left _ _) hC),
    hLC C (le_trans (le_max_right _ _) hC)⟩

/-- The converse projection to the lower half uses the same cutoffs, so no
uniformity is lost when extracting the model-pole obligation. -/
theorem globalLowerModel_of_globalLogModel {t : RT5.Candidate} {left : Bool}
    {I J : ℝ} (hM : GlobalLogModel t left I J) : GlobalLowerModel t left I J := by
  intro η hη
  obtain ⟨δ, hδ, hM'⟩ := hM η hη
  refine ⟨δ, hδ, ?_⟩
  intro s hs0 hs8 hside hdist
  obtain ⟨C0, hC0, hMC⟩ := hM' s hs0 hs8 hside hdist
  exact ⟨C0, hC0, fun C hC => (hMC C hC).2⟩

/-- The converse projection to the upper competitor half. -/
theorem globalUpperModel_of_globalLogModel {t : RT5.Candidate} {left : Bool}
    {I J : ℝ} (hM : GlobalLogModel t left I J) : GlobalUpperModel t left I J := by
  intro η hη
  obtain ⟨δ, hδ, hM'⟩ := hM η hη
  refine ⟨δ, hδ, ?_⟩
  intro s hs0 hs8 hside hdist
  obtain ⟨C0, hC0, hMC⟩ := hM' s hs0 hs8 hside hdist
  exact ⟨C0, hC0, fun C hC => (hMC C hC).1⟩

/-- Reusing m6's checked tent separation and two-sided transport: the split
upper/lower models are sufficient for Switch and Localize, with no utilization
hypothesis. -/
theorem switch_localize_of_globalUpperLowerModels {t : RT5.Candidate}
    {Ia Ja Ib Jb : ℝ} (ht : RT5.valid t)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hγa : 0 ≤ Ia - Ja)
    (hIb : 0 < Ib) (hJb : 0 < Jb) (hγb : 0 ≤ Ib - Jb)
    (hXa : branchX Ia = t.a) (hXb : branchX Ib = t.b)
    (hUa : GlobalUpperModel t true Ia Ja) (hLa : GlobalLowerModel t true Ia Ja)
    (hUb : GlobalUpperModel t false Ib Jb) (hLb : GlobalLowerModel t false Ib Jb) :
    RT5.Switch t ∧ RT5.Localize t := by
  apply switch_localize_of_globalLogModels ht hIa hJa hγa hIb hJb hγb hXa hXb
  · exact globalLogModel_of_globalUpperModel_globalLowerModel hUa hLa
  · exact globalLogModel_of_globalUpperModel_globalLowerModel hUb hLb

end CD005Scalar

#print axioms CD005Scalar.globalLogModel_of_globalUpperModel_globalLowerModel
#print axioms CD005Scalar.globalLowerModel_of_globalLogModel
#print axioms CD005Scalar.globalUpperModel_of_globalLogModel
#print axioms CD005Scalar.switch_localize_of_globalUpperLowerModels
