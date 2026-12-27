import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
L-CD-004-RF-Chain-Gap. The target below is a proposition definition only.
A fixed list of arbitrary complex beams represents its span. The approximating
coefficients can change with the direction. Squared distance to that span is
the relative matched-reception loss for a unit steering vector in white noise.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LCD004_RFChainGap

/-- One period is 4m DFT bins. The two closed intervals have width m each. -/
def covered (m g : ℕ) (t : ℝ) : Prop :=
  t ∈ Set.Icc (-(1:ℝ)/2) ((m:ℝ) - 1/2) ∨
  t ∈ Set.Icc ((m:ℝ) + g - 1/2) (2*(m:ℝ) + g - 1/2)

def steering (m : ℕ) (t : ℝ) (j : Fin (4*m)) : ℂ :=
  Complex.exp (((2 * π * j.val * t / (4 * (m:ℝ)) : ℝ) : ℂ) * Complex.I) /
    (Real.sqrt (4 * (m:ℝ)) : ℂ)

/-- The front end must be selected before the direction is known. -/
def feasible (m g k : ℕ) : Prop :=
  ∃ beams : Fin k → Fin (4*m) → ℂ,
    ∀ t : ℝ, covered m g t →
      ∃ c : Fin k → ℂ,
        (∑ j : Fin (4*m), ‖steering m t j - ∑ i, c i * beams i j‖ ^ 2)
          ≤ 1 / (2 * (m:ℝ))

def minimal (m g k : ℕ) : Prop :=
  feasible m g k ∧ ∀ l : ℕ, feasible m g l → k ≤ l

/-- Open. Only the excess above M = 2m is normalized. Logs are natural. -/
def Conjecture : Prop :=
  ∀ (g : ℕ → ℕ) (ν : ℝ), ν ∈ Set.Icc (0:ℝ) 1 →
    (∀ m : ℕ, g m ≤ m) →
    Tendsto (fun m : ℕ => Real.log (1 + (g m : ℝ)) / Real.log (2 * (m:ℝ)))
      atTop (𝓝 ν) →
    ∃ K : ℕ → ℕ, (∀ m : ℕ, 1 ≤ m → minimal m (g m) (K m)) ∧
      Tendsto (fun m : ℕ => ((K m : ℝ) - 2 * (m:ℝ)) / Real.log (2 * (m:ℝ)) ^ 2)
        atTop (𝓝 ((1 + 2 * ν - ν ^ 2) / (2 * π ^ 2)))

end LCD004_RFChainGap
#check LCD004_RFChainGap.Conjecture
#print axioms LCD004_RFChainGap.Conjecture
