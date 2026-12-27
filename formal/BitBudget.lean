import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
L-CD-005-Sampling-Phase-Transition. Definitions and an open proposition, without a proof.
Use the positive-frequency half of a real spectrum. The negative half is
its conjugate reflection, hence real parts and dω/π below. Only samples of
the centered residual are digitized. There is no side channel to the decoder.
-/

noncomputable section
open Real MeasureTheory

namespace LCD005_SamplingPhaseTransition

def band (s : ℝ) : Set ℝ := Set.Icc ((1/8-s)*π) ((1/8+s)*π)

def admissible (s : ℝ) (F : ℝ → ℂ) : Prop :=
  IntegrableOn F (band s) ∧ IntegrableOn (fun w => ‖F w‖ ^ 2) (band s) ∧
  (∫ w in band s, ‖F w‖ ^ 2) / π ≤ 1

def center (s : ℝ) (F : ℝ → ℂ) : ℝ :=
  (∫ w in band s, (F w).re) / π

/-- Sample spacing 1 and a centered averaging cell of length 1/16. -/
def q (w : ℝ) : ℝ := 1 - Real.sin (w/32) / (w/32)

def gainNorm (s : ℝ) : ℝ :=
  Real.sqrt ((∫ w in band s, q w ^ 2) / π)

def residual (s : ℝ) (F : ℝ → ℂ) (j : ℤ) : ℝ :=
  (∫ w in band s, q w * (F w * Complex.exp ((((j:ℝ)*w : ℝ) : ℂ) * Complex.I)).re)
    / (π * gainNorm s)

/-- B is positive for every feasible plan. Internal ties go to the upper bin.
    The final bin contains +1. One of the 2^B codewords is unused. -/
def binIndex (B : ℕ) (r : ℝ) : ℕ :=
  let L : ℕ := 2^B - 1
  min (L - 1) ⌊(r + 1) * (L:ℝ) / 2⌋₊

structure Plan where
  n : ℕ
  bits : ℕ

def samples (p : Plan) : ℕ := 2*p.n + 1

def allowed (C : ℕ) (p : Plan) : Prop := 0 < p.bits ∧ samples p * p.bits ≤ C

def record (s : ℝ) (p : Plan) (F : ℝ → ℂ) : Fin (samples p) → ℕ :=
  fun i => binIndex p.bits (residual s F ((i.val : ℤ) - (p.n : ℤ)))

/-- Infimum over uniform error bounds of arbitrary deterministic decoders. -/
def radius (s : ℝ) (p : Plan) : ℝ :=
  sInf {e : ℝ | 0 ≤ e ∧ ∃ D : (Fin (samples p) → ℕ) → ℝ,
    ∀ F : ℝ → ℂ, admissible s F → |center s F - D (record s p F)| ≤ e}

def optimal (s : ℝ) (C : ℕ) (p : Plan) : Prop :=
  allowed C p ∧ ∀ v : Plan, allowed C v → radius s p ≤ radius s v

/-- First let C grow at fixed s, then approach the threshold from one side.
    C₀ can depend on s. All ties must enter the same ε-neighborhood. -/
def sideLimit (s₀ a : ℝ) (side : ℝ → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ s : ℝ, 0 < s → s < 1/8 → side s s₀ → |s - s₀| < δ →
      ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
        (∃ p, optimal s C p) ∧
        ∀ p, optimal s C p →
          |(samples p : ℝ) / Real.sqrt C - a| < ε ∧
          |(p.bits : ℝ) / Real.sqrt C - 1/a| < ε

/-- Open. The numerical windows make "near" and "about threefold" testable.
    This concerns a jump of the allocation, not of the optimal error. -/
def Conjecture : Prop :=
  ∃ s₀ a b : ℝ, 2650/100000 < s₀ ∧ s₀ < 2651/100000 ∧ 0 < a ∧ 0 < b ∧
    sideLimit s₀ a (· < ·) ∧ sideLimit s₀ b (· > ·) ∧
    29/10 < b/a ∧ b/a < 31/10

end LCD005_SamplingPhaseTransition
#check LCD005_SamplingPhaseTransition.Conjecture
#print axioms LCD005_SamplingPhaseTransition.Conjecture
