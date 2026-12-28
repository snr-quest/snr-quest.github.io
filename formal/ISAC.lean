import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- CD-009. Open statement only. Each block has one independent phase
   in turns, one delay–Doppler pair, one data vector and one noise vector. -/
set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LCD009_ISACReferenceBits

abbrev Wave (n : ℕ) := Fin n → ℂ
abbrev Grid (n : ℕ) := Fin n × Fin n
abbrev Message (b : ℕ) := Fin (2 ^ b)
abbrev Sample (n : ℕ) := Wave n × Wave n × ℝ × Grid n

noncomputable section

/-- Independent real and imaginary parts, each with variance 1/2. -/
def complexLaw : Measure ℂ :=
  let half := gaussianReal 0 (1 / 2 : ℝ≥0)
  (half.prod half).map (fun w => (w.1 : ℂ) + Complex.I * (w.2 : ℂ))

def waveLaw (n : ℕ) : Measure (Wave n) :=
  Measure.pi (fun _ : Fin n => complexLaw)

def gridLaw (n : ℕ) : Measure (Grid n) :=
  ENNReal.ofReal (((n : ℝ) ^ 2)⁻¹) • (Measure.count : Measure (Grid n))

def law (n : ℕ) : Measure (Sample n) :=
  (waveLaw n).prod ((waveLaw n).prod
    ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (gridLaw n)))

/-- The shift uses modular subtraction on Fin n. No independent replicas. -/
def shift {n : ℕ} (d : Grid n) (x : Wave n) : Wave n :=
  fun t => Complex.exp (Complex.I *
    ((2 * Real.pi * (d.2.val : ℝ) * (t.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) * x (t - d.1)

def echo {n : ℕ} (γ : ℝ) (ω : Sample n) : Wave n :=
  fun t => (Real.sqrt γ : ℂ) * Complex.exp (Complex.I *
    ((2 * Real.pi * ω.2.2.1 : ℝ) : ℂ)) * shift ω.2.2.2 ω.1 t + ω.2.1 t

/-- Only a fixed-length index is sent. Neither map observes the target or phase. -/
structure Scheme (n b : ℕ) where
  encode : Wave n → Message b
  decode : Message b × Wave n → Grid n
  enc_meas : Measurable encode
  dec_meas : Measurable decode

def success {n b : ℕ} (γ : ℝ) (s : Scheme n b) : ℝ :=
  (law n).real {ω | s.decode (s.encode ω.1, echo γ ω) = ω.2.2.2}

def Feasible (n : ℕ) (γ ε : ℝ) (b : ℕ) : Prop :=
  ∃ s : Scheme n b, 1 - ε ≤ success γ s

/-- No spurious zero minimum when the achievable set is empty. -/
def Minimum (n : ℕ) (γ ε : ℝ) (b : ℕ) : Prop :=
  Feasible n γ ε b ∧ ∀ k : ℕ, k < b → ¬ Feasible n γ ε k

def phi (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Iic x)

def Quantile (ε q : ℝ) : Prop :=
  phi q = 1 - ε ∧ ∀ x : ℝ, phi x = 1 - ε → x = q

def gridBits (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) ^ 2) / Real.log 2

def center (γ q : ℝ) (n : ℕ) : ℝ :=
  (1 + γ) / γ * gridBits n +
    Real.sqrt (2 * (1 + γ) * gridBits n) / (γ * Real.sqrt (Real.log 2)) * q

/-- Fixed per-sample SNR and error. Eventual finite optimum and a two-sided
    little-o remainder on the square-root log scale, along all block lengths. -/
def Conjecture : Prop :=
  ∀ γ ε : ℝ, 0 < γ → 0 < ε → ε < 1 / 2 →
    ∃ q : ℝ, Quantile ε q ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∃ b : ℕ, Minimum n γ ε b ∧
        |(b : ℝ) - center γ q n| ≤ δ * Real.sqrt (gridBits n)

end
end LCD009_ISACReferenceBits

#check LCD009_ISACReferenceBits.Conjecture
#print axioms LCD009_ISACReferenceBits.Conjecture
