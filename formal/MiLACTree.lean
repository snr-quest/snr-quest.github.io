import MiLAC
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
CD-008 · proposed research obligations. All goals, including every assembly,
are propositions only. The independent root lives in MiLAC.lean.
All spans and dimensions below are over the reals, even for complex matrices.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Matrix Classical

namespace RT8
open LCD008_MiLACRigidity

/-- A. Circuit equations for a single fixed setting, with no limit in B. -/
def drive {n : ℕ} (σ : Layout n) (F : Frame n) : Waves n :=
  incident σ + outgoing σ F

def demand {n : ℕ} (σ : Layout n) (F : Frame n) : Waves n :=
  (-Complex.I) • (incident σ - outgoing σ F)

def act {n : ℕ} (B : Network n) (Z : Waves n) : Waves n :=
  B.map Complex.ofReal * Z

def Fits {n : ℕ} (σ : Layout n) (F : Frame n) (B : Network n) : Prop :=
  act B (drive σ F) = demand σ F

def Feasible {n : ℕ} (G : Graph n) (σ : Layout n) (F : Frame n) : Prop :=
  ∃ B : Network n, Allowed G B ∧ Fits σ F B

def Circuit : Prop :=
  ∀ (n : ℕ) (σ : Layout n) (F : Frame n) (B : Network n),
    Bᵀ = B → (Exact σ F B ↔ Fits σ F B)

def Invertible : Prop :=
  ∀ (n : ℕ) (B : Network n), Bᵀ = B → IsUnit (denominator B).det

def Balance : Prop :=
  ∀ (n : ℕ) (σ : Layout n) (F : Frame n) (B : Network n),
    (1 - imaginary B) * incident σ = denominator B * outgoing σ F ↔ Fits σ F B

def CircuitJoin : Prop :=
  Invertible → Balance → Circuit

/-- B. The response space includes all independent shunts and allowed couplings. -/
def responseRank {n : ℕ} (G : Graph n) (Z : Waves n) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {Y : Waves n | ∃ B : Network n, Allowed G B ∧ act B Z = Y})

def Full {n : ℕ} (G : Graph n) (Z : Waves n) : Prop :=
  4 * n + 2 ≤ responseRank G Z

def Peak {n : ℕ} (G : Graph n) : Prop :=
  ∃ Z : Waves n, Full G Z

/-- Each row represents the four real coordinates (1, x, y, z). -/
def chart {n : ℕ} (p : Placement n) : Waves n :=
  Matrix.of fun v k => if k = 0 then 1 + Complex.I * (p v 0 : ℂ)
    else (p v 1 : ℂ) + Complex.I * (p v 2 : ℂ)

def RigidityTest : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ G : Graph n, Peak G ↔ Rigid G

def ChartRank : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G : Graph n) (p : Placement n),
    responseRank G (chart p) = (n + 2) + (rigidity G p).rank

def ChartWitness : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ G : Graph n, Peak G → ∃ p : Placement n, Full G (chart p)

def RankCap : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G : Graph n) (p : Placement n), (rigidity G p).rank ≤ 3 * n

def RigidityJoin : Prop :=
  ChartRank → ChartWitness → RankCap → RigidityTest

/-- C. The unrestricted rank witness and the prescribed RF rows are different domains. -/
def Compatible {n : ℕ} (Z Y : Waves n) : Prop :=
  (Zᴴ * Y)ᴴ = Zᴴ * Y ∧ (Zᵀ * Y)ᵀ = Zᵀ * Y

def realColumns {n : ℕ} (Z : Waves n) : Matrix (Port n) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.of fun v => Sum.elim (fun k => (Z v k).re) (fun k => (Z v k).im)

def Sufficiency : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (G : Graph n) (σ : Layout n) (μ : Measure (Unitaries n)),
    Haar μ → Peak G → Typical hn μ (Feasible G σ)

def FrameWitness : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G : Graph n) (σ : Layout n), Peak G →
    ∃ F : Frame n, IsFrame F ∧ Full G (drive σ F)

def TypicalRank : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (G : Graph n) (σ : Layout n) (μ : Measure (Unitaries n)),
    Haar μ → (∃ F : Frame n, IsFrame F ∧ Full G (drive σ F)) →
    Typical hn μ (fun F => IsFrame F ∧ Full G (drive σ F))

def FullSynthesis : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G : Graph n) (σ : Layout n) (F : Frame n),
    IsFrame F → Full G (drive σ F) → Feasible G σ F

def Compatibility : Prop :=
  ∀ (n : ℕ) (σ : Layout n) (F : Frame n), IsFrame F →
    Compatible (drive σ F) (demand σ F)

def Independence : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G : Graph n) (Z : Waves n),
    Full G Z → (realColumns Z).rank = 4

def SymmetricExtension : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ Z Y : Waves n, (realColumns Z).rank = 4 → Compatible Z Y →
    ∃ B : Network n, Bᵀ = B ∧ act B Z = Y

def Sparsification : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G : Graph n) (Z : Waves n), Full G Z →
    ∀ B : Network n, Bᵀ = B → ∃ A : Network n, Allowed G A ∧ act A Z = act B Z

def SynthesisJoin : Prop :=
  Compatibility → Independence → SymmetricExtension → Sparsification → FullSynthesis

def SufficiencyJoin : Prop :=
  FrameWitness → TypicalRank → FullSynthesis → Sufficiency

/-- D. Separate changes of the desired frame from the reflected two-port block. -/
def Tangent {n : ℕ} (F T : Frame n) : Prop :=
  Fᴴ * T + Tᴴ * F = 0

def variation {n : ℕ} (σ : Layout n) (B : Network n) (T : Frame n) : Waves n :=
  Complex.I • (denominator B * outgoing σ T)

def Lifts {n : ℕ} (G : Graph n) (σ : Layout n) (F : Frame n) (B : Network n) : Prop :=
  ∀ T : Frame n, Tangent F T →
    ∃ H : Network n, Allowed G H ∧ act H (drive σ F) = variation σ B T

def reflection {n : ℕ} (Z M : Waves n) : Matrix (Fin 2) (Fin 2) ℂ :=
  Zᵀ * M

def Rich {n : ℕ} (Z : Waves n) : Prop :=
  6 ≤ Module.finrank ℝ (Submodule.span ℝ
    (Set.range fun r : Port n → ℝ => reflection Z (act (Matrix.diagonal r) Z)))

def Necessity : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (G : Graph n) (σ : Layout n) (μ : Measure (Unitaries n)),
    Haar μ → Typical hn μ (Feasible G σ) → Peak G

def ReflectionRank : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (σ : Layout n) (μ : Measure (Unitaries n)),
    Haar μ → Typical hn μ (fun F => Rich (drive σ F))

def RegularLift : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (G : Graph n) (σ : Layout n) (μ : Measure (Unitaries n)),
    Haar μ → Typical hn μ (Feasible G σ) →
    Typical hn μ (fun F => IsFrame F ∧
      ∃ B : Network n, Allowed G B ∧ Fits σ F B ∧ Lifts G σ F B)

def DimensionBudget : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G : Graph n) (σ : Layout n) (F : Frame n) (B : Network n),
    IsFrame F → Allowed G B → Fits σ F B → Rich (drive σ F) →
    Lifts G σ F B → Full G (drive σ F)

def TangentDimension : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ F : Frame n, IsFrame F →
    Module.finrank ℝ (Submodule.span ℝ {T : Frame n | Tangent F T}) + 4 = 4 * n

def ReflectionKernel : Prop :=
  ∀ (n : ℕ) (σ : Layout n) (F : Frame n) (B : Network n),
    Bᵀ = B → Fits σ F B → ∀ T : Frame n, reflection (drive σ F) (variation σ B T) = 0

def InjectiveResponse : Prop :=
  ∀ (n : ℕ) (σ : Layout n) (B : Network n),
    Bᵀ = B → Function.Injective (variation σ B)

def DimensionJoin : Prop :=
  TangentDimension → ReflectionKernel → InjectiveResponse → DimensionBudget

def NecessityJoin : Prop :=
  ReflectionRank → RegularLift → DimensionBudget → Necessity

def RootJoin : Prop :=
  Circuit → RigidityTest → Sufficiency → Necessity → LCD008_MiLACRigidity.Conjecture

end RT8

-- Check the isolated submission environment, without assuming any goal.
section
open LCD008_MiLACRigidity
variable (n : ℕ)
#synth BorelSpace (Unitaries n)
#synth FiniteDimensional ℝ (Waves n)
#synth FiniteDimensional ℝ (Frame n)
end

#check RT8.Circuit
#print axioms RT8.Circuit
#check RT8.Invertible
#print axioms RT8.Invertible
#check RT8.Balance
#print axioms RT8.Balance
#check RT8.RigidityTest
#print axioms RT8.RigidityTest
#check RT8.ChartRank
#print axioms RT8.ChartRank
#check RT8.ChartWitness
#print axioms RT8.ChartWitness
#check RT8.RankCap
#print axioms RT8.RankCap
#check RT8.Sufficiency
#print axioms RT8.Sufficiency
#check RT8.FrameWitness
#print axioms RT8.FrameWitness
#check RT8.TypicalRank
#print axioms RT8.TypicalRank
#check RT8.FullSynthesis
#print axioms RT8.FullSynthesis
#check RT8.Compatibility
#print axioms RT8.Compatibility
#check RT8.Independence
#print axioms RT8.Independence
#check RT8.SymmetricExtension
#print axioms RT8.SymmetricExtension
#check RT8.Sparsification
#print axioms RT8.Sparsification
#check RT8.Necessity
#print axioms RT8.Necessity
#check RT8.ReflectionRank
#print axioms RT8.ReflectionRank
#check RT8.RegularLift
#print axioms RT8.RegularLift
#check RT8.DimensionBudget
#print axioms RT8.DimensionBudget
#check RT8.TangentDimension
#print axioms RT8.TangentDimension
#check RT8.ReflectionKernel
#print axioms RT8.ReflectionKernel
#check RT8.InjectiveResponse
#print axioms RT8.InjectiveResponse
#check RT8.RootJoin
#print axioms RT8.RootJoin
#check RT8.CircuitJoin
#print axioms RT8.CircuitJoin
#check RT8.RigidityJoin
#print axioms RT8.RigidityJoin
#check RT8.SufficiencyJoin
#print axioms RT8.SufficiencyJoin
#check RT8.SynthesisJoin
#print axioms RT8.SynthesisJoin
#check RT8.NecessityJoin
#print axioms RT8.NecessityJoin
#check RT8.DimensionJoin
#print axioms RT8.DimensionJoin
