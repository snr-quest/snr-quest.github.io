import BudgetBounds
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope CD005Condenser

namespace CD005Envelope

/-- The quantization envelope in the exact near/radius form used by the
lower-model assembly. -/
theorem near_optimal_radius_ge_quant (t : RT5.Candidate) (left : Bool) :
    RT5.near t left (fun η s C => ∀ p : Plan, optimal s C p →
      0 < radius s p ∧
        -Real.sqrt C * (Real.log 2 / x C p) - η * Real.sqrt C ≤
          Real.log (radius s p)) := by
  intro η hη
  refine ⟨1, by norm_num, ?_⟩
  intro s hs0 hs8 _ _ 
  obtain ⟨C₀, hC₀, h⟩ := exists_budget_log_analyticE_ge_quant hs0 hs8 hη
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC p hp
  have hB : 1 ≤ p.bits := by have := hp.1.1; omega
  have hAn : 0 < analyticE s p.n p.bits := analyticEPositive hs0 hs8 hB
  have hplan : Plan.mk p.n p.bits = p := by cases p; rfl
  have hge : analyticE s p.n p.bits ≤ radius s p := by
    have hge := analyticE_le_radius hs0 hs8 p.n p.bits hB
    rwa [hplan] at hge
  have hrad : 0 < radius s p := hAn.trans_le hge
  have hlog : Real.log (analyticE s p.n p.bits) ≤ Real.log (radius s p) :=
    Real.log_le_log hAn hge
  exact ⟨hrad, (h C hC p hp.1).trans hlog⟩

end CD005Envelope

#print axioms CD005Envelope.near_optimal_radius_ge_quant
