import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
L-CD-006-Async-Timing-Correction · Error correction for asynchronous multilateration.
Time is expressed in distance units. Rows label receivers and columns
label events. All entries are observed. Only the true joint geometry is
subject to an almost-everywhere qualifier. This file states an open problem.
-/

noncomputable section
open MeasureTheory
open scoped Classical

namespace LCD006_AsyncTimingCorrection

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Layout (k d : ℕ) := Fin k → Point d
abbrev Table (m n : ℕ) := Fin m → Fin n → ℝ

variable {d m n : ℕ}

/-- Euclidean distance, independent of the norm instance on a function type. -/
def rangeDist (p q : Point d) : ℝ :=
  Real.sqrt (∑ k, (p k - q k) ^ 2)

/-- One receiver clock offset shared across events and one offset per emission. -/
def observed (a : Layout m d) (x : Layout n d)
    (b : Fin m → ℝ) (t : Fin n → ℝ) (E : Table m n) : Table m n :=
  fun i j => rangeDist (a i) (x j) + b i + t j + E i j

/-- A single budget over raw entries, without restrictions on sign or magnitude. -/
def changes (E : Table m n) : ℕ :=
  (Finset.univ.filter fun ij : Fin m × Fin n => E ij.1 ij.2 ≠ 0).card

/-- An alternative explanation keeps the same known receiver positions.
    Its clock offsets, emission times and corruption support are free to change. -/
def uniquePositions (a : Layout m d) (x : Layout n d) (e : ℕ) : Prop :=
  ∀ (b : Fin m → ℝ) (t : Fin n → ℝ) (E : Table m n), changes E ≤ e →
    ∀ (y : Layout n d) (b' : Fin m → ℝ) (t' : Fin n → ℝ) (E' : Table m n),
      changes E' ≤ e → observed a x b t E = observed a y b' t' E' → y = x

/-- Integer arithmetic keeps both redundancy margins signed. -/
def redundancy (d m n : ℕ) : ℤ :=
  min ((m : ℤ) - d - 1) (((m : ℤ) - 1) * ((n : ℤ) - 1) - (d : ℤ) * n)

/-- Open sufficient condition. Joint volume is product Lebesgue measure
    on all coordinates of the receivers and true labelled events. -/
def Conjecture : Prop :=
  ∀ d m n e : ℕ, (d = 2 ∨ d = 3) → 0 < m → 2 ≤ n →
    2 * (e : ℤ) < redundancy d m n →
    ∀ᵐ g : Layout m d × Layout n d ∂volume, uniquePositions g.1 g.2 e

end LCD006_AsyncTimingCorrection
#check LCD006_AsyncTimingCorrection.Conjecture
#print axioms LCD006_AsyncTimingCorrection.Conjecture
