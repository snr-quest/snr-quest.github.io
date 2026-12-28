import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
CD-008 · Three-dimensional rigidity for dual-stream MiLACs.
Open statement only. Single frequency, normalized reference admittance.
The graph and port ordering are fixed before the random frame is drawn.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical Matrix

namespace LCD008_MiLACRigidity

abbrev Port (n : ℕ) := Fin 2 ⊕ Fin n
abbrev Graph (n : ℕ) := SimpleGraph (Port n)
abbrev Layout (n : ℕ) := Equiv.Perm (Port n)
abbrev Network (n : ℕ) := Matrix (Port n) (Port n) ℝ
abbrev Frame (n : ℕ) := Matrix (Fin n) (Fin 2) ℂ
abbrev Waves (n : ℕ) := Matrix (Port n) (Fin 2) ℂ
abbrev Placement (n : ℕ) := Port n → Fin 3 → ℝ
abbrev Unitaries (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)

/-- Normalized Haar law on U(n), with its Borel measurable space. -/
def Haar {n : ℕ} (μ : Measure (Unitaries n)) : Prop :=
  IsProbabilityMeasure μ ∧ Measure.IsMulLeftInvariant μ

/-- The first two ordered columns. No choice of right unitary is allowed. -/
def draw {n : ℕ} (hn : 4 ≤ n) (U : Unitaries n) : Frame n :=
  U.val.submatrix id (Fin.castLE (Nat.le_trans (Nat.le_add_right 2 2) hn))

def Typical {n : ℕ} (hn : 4 ≤ n) (μ : Measure (Unitaries n)) (Q : Frame n → Prop) : Prop :=
  ∀ᵐ U ∂μ, Q (draw hn U)

def IsFrame {n : ℕ} (F : Frame n) : Prop :=
  Fᴴ * F = 1

/-- σ maps logical positions (two RF ports followed by n antennas) to graph vertices. -/
def incident {n : ℕ} (σ : Layout n) : Waves n :=
  Matrix.of fun v k => if v = σ (Sum.inl k) then 1 else 0

def outgoing {n : ℕ} (σ : Layout n) (F : Frame n) : Waves n :=
  Matrix.of fun v k => Sum.elim (fun _ => 0) (fun a => F a k) (σ.symm v)

/-- Independent finite real shunts leave every diagonal free. Edge values may vanish. -/
def Allowed {n : ℕ} (G : Graph n) (B : Network n) : Prop :=
  Bᵀ = B ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → B u v = 0

def imaginary {n : ℕ} (B : Network n) : Matrix (Port n) (Port n) ℂ :=
  Complex.I • B.map Complex.ofReal

def denominator {n : ℕ} (B : Network n) : Matrix (Port n) (Port n) ℂ :=
  1 + imaginary B

def scattering {n : ℕ} (B : Network n) : Matrix (Port n) (Port n) ℂ :=
  (denominator B)⁻¹ * (1 - imaginary B)

/-- Require the genuine inverse, zero RF reflection and the prescribed complex outputs. -/
def Exact {n : ℕ} (σ : Layout n) (F : Frame n) (B : Network n) : Prop :=
  IsUnit (denominator B).det ∧ scattering B * incident σ = outgoing σ F

def Realizable {n : ℕ} (G : Graph n) (σ : Layout n) (F : Frame n) : Prop :=
  ∃ B : Network n, Allowed G B ∧ Exact σ F B

/-- Ordinary unpinned 3D rigidity matrix. Each undirected edge has two equal rows.
Nonedges contribute zero rows. All n+2 vertices, including the RF ports, are free. -/
def rigidity {n : ℕ} (G : Graph n) (p : Placement n) :
    Matrix (Port n × Port n) (Port n × Fin 3) ℝ :=
  Matrix.of fun e c =>
    if G.Adj e.1 e.2 then
      (if c.1 = e.1 then p e.1 c.2 - p e.2 c.2 else 0) +
      (if c.1 = e.2 then p e.2 c.2 - p e.1 c.2 else 0)
    else 0

/-- Generic rank is the maximum over real placements. 3(n+2) − 6 = 3n. -/
def Rigid {n : ℕ} (G : Graph n) : Prop :=
  (∃ p : Placement n, (rigidity G p).rank = 3 * n) ∧
  ∀ p : Placement n, (rigidity G p).rank ≤ 3 * n

def Conjecture : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (G : Graph n) (σ : Layout n) (μ : Measure (Unitaries n)),
    Haar μ → (Typical hn μ (Realizable G σ) ↔ Rigid G)

end LCD008_MiLACRigidity

#check LCD008_MiLACRigidity.Conjecture
#print axioms LCD008_MiLACRigidity.Conjecture
