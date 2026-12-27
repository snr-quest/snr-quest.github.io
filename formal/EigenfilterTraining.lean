import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-!
L-CD-007-Eigenfilter-Training-Law · A fifth-power training law for empirical eigenfilters.
One record of a proper complex stationary Gaussian process, with known mean zero.
The conjecture concerns relative excess output-power loss. Both limit claims
are open. No random-matrix approximation or rate estimate is assumed.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology ContDiff ComplexConjugate

namespace LCD007_EigenfilterTrainingLaw

abbrev Record := ℕ → ℂ
abbrev Lag := ℤ → ℂ

/-- Angular frequency is measured in radians per sample. -/
def curvature (f : ℝ → ℝ) (w : ℝ) : ℝ :=
  -deriv (deriv f) w / 2

/-- A fixed smooth positive spectrum with one quadratic peak per period. -/
def spectrum (f : ℝ → ℝ) (w : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * π) ∧ (∀ v, 0 < f v) ∧
  w ∈ Set.Ico (-π) π ∧ (∀ v ∈ Set.Ico (-π) π, v ≠ w → f v < f w) ∧
  0 < curvature f w

def covariance (f : ℝ → ℝ) (k : ℤ) : ℂ :=
  (∫ v in Set.Ioc (-π) π, (f v : ℂ) * Complex.exp (((k : ℝ) * v : ℝ) * Complex.I)) /
    ((2 * π : ℝ) : ℂ)

/-- The coordinates have jointly Gaussian real and imaginary parts.
    Zero pseudo-covariance fixes properness. The covariance depends only on lag. -/
def process (μ : Measure Record) (f : ℝ → ℝ) : Prop :=
  IsGaussianProcess (fun (t : ℕ) (x : Record) => x t) μ ∧
  (∀ t, (∫ x, x t ∂μ) = 0) ∧
  (∀ t s, (∫ x, x t * x s ∂μ) = 0) ∧
  ∀ t s : ℕ, (∫ x, x t * conj (x s) ∂μ) = covariance f ((t : ℤ) - s)

/-- The biased autocovariance uses the same denominator T at every lag.
    Each sum uses just the first T consecutive samples, indexed from zero. -/
def sampleLag (x : Record) (T k : ℕ) : ℂ :=
  (∑ t ∈ Finset.range (T - k), x (t + k) * conj (x t)) / (T : ℂ)

def empirical (x : Record) (T : ℕ) (k : ℤ) : ℂ :=
  if k < 0 then conj (sampleLag x T k.natAbs) else sampleLag x T k.natAbs

def unit {N : ℕ} (u : Fin N → ℂ) : Prop :=
  (∑ i, ‖u i‖ ^ 2) = 1

/-- Real part of u* R u for the Hermitian Toeplitz matrix R[i,j] = r(i-j). -/
def power {N : ℕ} (r : Lag) (u : Fin N → ℂ) : ℝ :=
  (∑ i, ∑ j, conj (u i) * r ((i.val : ℤ) - j.val) * u j).re

def top (N : ℕ) (r : Lag) : ℝ :=
  sSup {p : ℝ | ∃ u : Fin N → ℂ, unit u ∧ power r u = p}

/-- A fixed choice of a unit maximizer using only the empirical matrix.
    The conjecture uses positive filter lengths throughout. -/
def principal (N : ℕ) (r : Lag) : Fin N → ℂ :=
  Classical.epsilon fun u : Fin N → ℂ => unit u ∧ power r u = top N r

/-- Population output power evaluates the filter fitted to the training record. -/
def loss (f : ℝ → ℝ) (w : ℝ) (N T : ℕ) (x : Record) : ℝ :=
  let r := covariance f
  let u := principal N (empirical x T)
  (top N r - power r u) / (f w - top N r)

/-- Both sequences use N = n + 1 to avoid a zero-length filter. -/
def losses (f : ℝ → ℝ) (w : ℝ) (T : ℕ → ℕ) (n : ℕ) : Record → ℝ :=
  loss f w (n + 1) (T (n + 1))

def scale (f : ℝ → ℝ) (w : ℝ) (T : ℕ → ℕ) (n : ℕ) : ℝ :=
  let N := n + 1
  curvature f w ^ 2 * (T N : ℝ) / (f w ^ 2 * (N : ℝ) ^ 5)

def nondegenerate (ν : ProbabilityMeasure ℝ) : Prop :=
  ∀ z : ℝ, (ν : Measure ℝ) ≠ Measure.dirac z

/-- Open. One family of non-point-mass laws is chosen BEFORE the spectrum,
    process and record lengths. The critical law may depend only on c. -/
def Conjecture : Prop :=
  ∃ law : ℝ → ProbabilityMeasure ℝ, (∀ c : ℝ, 0 < c → nondegenerate (law c)) ∧
    ∀ (f : ℝ → ℝ) (w : ℝ), spectrum f w →
    ∀ (μ : Measure Record) [IsProbabilityMeasure μ], process μ f →
    ∀ T : ℕ → ℕ, (∀ N, N ≤ T N) →
      (Tendsto (scale f w T) atTop atTop →
        TendstoInMeasure μ (losses f w T) atTop (fun _ => 0)) ∧
      (∀ c : ℝ, 0 < c → Tendsto (scale f w T) atTop (𝓝 c) →
        TendstoInDistribution (Ω := fun _ : ℕ => Record)
          (losses f w T) atTop (id : ℝ → ℝ) (fun _ => μ) (law c : Measure ℝ))

end LCD007_EigenfilterTrainingLaw
#check LCD007_EigenfilterTrainingLaw.Conjecture
#print axioms LCD007_EigenfilterTrainingLaw.Conjecture
