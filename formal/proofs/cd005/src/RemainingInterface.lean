import Probe15
import GlobalLogInterface
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope CD005Condenser CD005Scalar

namespace CD005Envelope

/-- Exact remaining `analyticE`/radius bridge: the minimax radius dominates the
dual-objective infimum `analyticE s n B = sInf (range (dualE s B ·))`. -/
def AnalyticEToRadius : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 8 → ∀ (n B : ℕ), 1 ≤ B →
    analyticE s n B ≤ radius s (Plan.mk n B)

/-- The radius bridge is exactly the minimal-lower-bound direction (`CD-005-SL2`)
instantiated at `analyticE = analyticRadius`; proved in `Probe14`. -/
theorem analyticEToRadius : AnalyticEToRadius := by
  intro s hs0 hs8 n B hB
  exact analyticE_le_radius hs0 hs8 n B hB

/-- Pointwise lower-model obligation for the dual infimum, in the exact `near`
quantifier order of `GlobalLowerModel`. -/
def BranchLowerFromAnalyticE (t : RT5.Candidate) (left : Bool) (I J : ℝ) : Prop :=
  RT5.near t left (fun η s C =>
    ∀ p : Plan, optimal s C p →
      -Real.sqrt C * branchE I J (RT5.x C p) - η * Real.sqrt C ≤
        Real.log (analyticE s p.n p.bits))

/-- Exact remaining positivity of the dual infimum for each plan. -/
def AnalyticEPositive : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 8 → ∀ (n B : ℕ), 1 ≤ B → 0 < analyticE s n B

/-- Strict positivity of the dual infimum, proved directly in `Probe15` from
the elementary lower bound `approxE c >= sqrt(2s)/2` for small coefficient
mass. -/
theorem analyticEPositive_holds : AnalyticEPositive := by
  intro s hs0 hs8 n B hB
  exact analyticEPositive hs0 hs8 hB

/-- Assembly into `GlobalLowerModel` from the two exact remaining bridges. -/
theorem globalLowerModel_of_analyticE
    {t : RT5.Candidate} {left : Bool} {I J : ℝ}
    (hE : BranchLowerFromAnalyticE t left I J)
    (hbr : AnalyticEToRadius)
    (hpos : AnalyticEPositive) :
    GlobalLowerModel t left I J := by
  intro η hη
  obtain ⟨δ, hδ, hE'⟩ := hE η hη
  refine ⟨δ, hδ, ?_⟩
  intro s hs0 hs8 hside hdist
  obtain ⟨C0, hC0, hC0'⟩ := hE' s hs0 hs8 hside hdist
  refine ⟨C0, hC0, ?_⟩
  intro C hC p hp
  have hbits : 1 ≤ p.bits := by
    have h0 : 0 < p.bits := hp.1.1
    omega
  have hAn : 0 < analyticE s p.n p.bits := hpos s hs0 hs8 p.n p.bits hbits
  have hplan : Plan.mk p.n p.bits = p := by cases p; rfl
  have hrad_ge : analyticE s p.n p.bits ≤ radius s p := by
    have h := hbr s hs0 hs8 p.n p.bits hbits
    rwa [hplan] at h
  have hrad : 0 < radius s p := lt_of_lt_of_le hAn hrad_ge
  have hlog : Real.log (analyticE s p.n p.bits) ≤ Real.log (radius s p) :=
    Real.log_le_log hAn hrad_ge
  have hl := hC0' C hC p hp
  exact ⟨hrad, by linarith⟩

end CD005Envelope
