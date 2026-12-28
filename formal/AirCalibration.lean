import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! CD-010 · Two weak paths in AIR-LLM. Open statement only.
The channel family is a research proposal. The objective uses the per-tone
GEMV calibration of Eq. (12), with the transpose already absorbed into G. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate Matrix

namespace LCD010_AirCalibration

abbrev Square (a : ℕ) := Matrix (Fin a) (Fin a) ℂ
abbrev Response (a K : ℕ) := Fin K → Square a
abbrev Ray := (ℝ × ℝ) × (ℝ × ℝ)
abbrev Scene (a : ℕ) := (Fin a → Ray × ℝ) × (Ray × Ray) × ℝ
abbrev Design (a K c : ℕ) := (Fin c → Square a) × (Fin c → Fin K → ℂ)

/-- A ray stores (arrival, departure) and (real gain, imaginary gain). -/
def gain (r : Ray) : ℂ :=
  (r.2.1 : ℂ) + Complex.I * (r.2.2 : ℂ)

def steering (a : ℕ) (u : ℝ) (j : Fin a) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi * (j.val : ℝ) * u : ℝ) : ℂ)) /
    (Real.sqrt (a : ℝ) : ℂ)

def spatial (a : ℕ) (r : Ray) : Square a :=
  Matrix.of fun i j => steering a r.1.1 i * conj (steering a r.1.2 j)

def array {a : ℕ} (s : Scene a) (side : ℝ × ℝ → ℝ) : Square a :=
  Matrix.of fun i j => steering a (side (s.1 j).1.1) i

def rayOK (r : Ray) : Prop :=
  r.1.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ r.1.2 ∈ Set.Ioo (-1 : ℝ) 1 ∧ gain r ≠ 0

/-- (lo,hi) is any admissible delay interval inside the cyclic prefix. -/
def Setup (a K : ℕ) (B lo hi : ℝ) : Prop :=
  3 ≤ a ∧ a ^ 2 ≤ K ∧ 0 < B ∧ lo < hi ∧ hi - lo < (K : ℝ) / B

def Admissible {a : ℕ} (lo hi : ℝ) (s : Scene a) : Prop :=
  (∀ j, rayOK (s.1 j).1 ∧ (s.1 j).2 ∈ Set.Ioo lo hi) ∧
  rayOK s.2.1.1 ∧ rayOK s.2.1.2 ∧ s.2.2 ∈ Set.Ioo lo hi ∧
  (array s Prod.fst).det ≠ 0 ∧ (array s Prod.snd).det ≠ 0

def tone {K : ℕ} (B : ℝ) (k : Fin K) : ℝ :=
  (k.val : ℝ) * B / (K : ℝ)

def phase (f τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((-2 * Real.pi * f * τ : ℝ) : ℂ))

def mainPart {a K : ℕ} (s : Scene a) (B : ℝ) : Response a K :=
  fun k => ∑ j, (gain (s.1 j).1 * phase (tone B k) (s.1 j).2) • spatial a (s.1 j).1

/-- The second weak delay is τ₀ + d/B. η scales amplitude, not power. -/
def channel {a K : ℕ} (s : Scene a) (B η d : ℝ) : Response a K :=
  fun k => mainPart s B k +
    ((η : ℂ) * phase (tone B k) s.2.2) •
      (gain s.2.1.1 • spatial a s.2.1.1 +
       (gain s.2.1.2 * phase (tone B k) (d / B)) • spatial a s.2.1.2)

def weight {a K c : ℕ} (w : Design a K c) : Response a K :=
  fun k => ∑ j, w.2 j k • w.1 j

def energy {a : ℕ} (M : Square a) : ℝ :=
  ∑ i, ∑ j, ‖M i j‖ ^ 2

def loss {a K c : ℕ} (G : Response a K) (w : Design a K c) : ℝ :=
  (∑ k, energy (weight w k * G k - 1)) / ((a : ℝ) * (K : ℝ))

/-- The full infimum. There is no specified algorithm or attainment hypothesis. -/
def optimum {a K : ℕ} (G : Response a K) (c : ℕ) : ℝ :=
  sInf (Set.range (fun w : Design a K c => loss G w))

def threshold (a : ℕ) : ℕ :=
  a * (a + 1) / 2

def belowScale (η _d : ℝ) : ℝ :=
  η ^ 2

def atScale (η d : ℝ) : ℝ :=
  η ^ 2 * (η ^ 2 + d ^ 2)

/-- Include d = 0. One rectangle must work for every relative rate.
The upper delay constraint keeps the shifted ray inside the chosen interval. -/
def Near (B hi τ : ℝ) (P : ℝ → ℝ → Prop) : Prop :=
  ∃ r t : ℝ, 0 < r ∧ 0 < t ∧ τ + t / B < hi ∧
    ∀ η d : ℝ, 0 < η → η < r → 0 ≤ d → d < t → P η d

def Comparable (B hi τ : ℝ) (F S : ℝ → ℝ → ℝ) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ Near B hi τ
    (fun η d => l * S η d ≤ F η d ∧ F η d ≤ u * S η d)

def budgetError {a : ℕ} (K : ℕ) (B : ℝ) (s : Scene a) (c : ℕ) (η d : ℝ) : ℝ :=
  optimum (channel (K := K) s B η d) c

/-- Ambient volume is product Lebesgue measure in all free real coordinates.
Fix the scene before choosing either pair of constants and either rectangle. -/
def Conjecture : Prop :=
  ∀ (a K : ℕ) (B lo hi : ℝ), Setup a K B lo hi →
    ∀ᵐ s ∂(volume : Measure (Scene a)), Admissible lo hi s →
      Comparable B hi s.2.2 (budgetError K B s (threshold a - 1)) belowScale ∧
      Comparable B hi s.2.2 (budgetError K B s (threshold a)) atScale

end LCD010_AirCalibration
end

#check LCD010_AirCalibration.Conjecture
#print axioms LCD010_AirCalibration.Conjecture
