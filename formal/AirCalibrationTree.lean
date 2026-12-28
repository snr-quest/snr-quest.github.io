import AirCalibration
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde

/-! CD-010 · independent open obligations. The proposed inverse expansion,
rank tests and assembly implications do not enter the original definition. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate Matrix Topology

namespace RT10
open LCD010_AirCalibration

abbrev Row (a : ℕ) := Fin a × Fin a
abbrev Stack (a K : ℕ) := Matrix (Row a) (Fin K) ℂ
abbrev Family (a K : ℕ) := ℝ → ℝ → Stack a K
abbrev StackVec (a : ℕ) := Row a → ℂ
abbrev ToneVec (K : ℕ) := Fin K → ℂ

def stack {a K : ℕ} (G : Response a K) : Stack a K :=
  Matrix.of fun ij k => G k ij.1 ij.2

def inverseStack {a K : ℕ} (G : Response a K) : Stack a K :=
  stack (fun k => (G k)⁻¹)

def cost {a K : ℕ} (X : Stack a K) : ℝ :=
  ∑ ij, ∑ k, ‖X ij k‖ ^ 2

def width {a K : ℕ} (X : Stack a K) (c : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ Y : Stack a K, Y.rank ≤ c ∧ v = cost (X - Y)}

def model {a : ℕ} (K : ℕ) (B : ℝ) (s : Scene a) : Family a K :=
  fun η d => inverseStack (channel s B η d)

/-- A. Is a uniform comparison possible for each fixed scene? -/
def RankCap : Prop :=
  ∀ (a K c : ℕ) (w : Design a K c), (stack (weight w)).rank ≤ c

def RankRealization : Prop :=
  ∀ (a K c : ℕ) (X : Stack a K), X.rank ≤ c →
    ∃ w : Design a K c, stack (weight w) = X

def BudgetEquivalence : Prop :=
  ∀ (a K c : ℕ) (X : Stack a K),
    (∃ w : Design a K c, stack (weight w) = X) ↔ X.rank ≤ c

def Conditioned {a K : ℕ} (G : Response a K) (l u : ℝ) : Prop :=
  ∀ k, (G k).det ≠ 0 ∧ ∀ Z : Square a,
    l * energy Z ≤ energy (Z * G k) ∧ energy (Z * G k) ≤ u * energy Z

def MainNonsingular : Prop :=
  ∀ (a K : ℕ) (B lo hi : ℝ), Setup a K B lo hi →
    ∀ s : Scene a, Admissible lo hi s → ∀ k : Fin K, (mainPart s B k).det ≠ 0

def ContinuousEcho : Prop :=
  ∀ (a K : ℕ) (B : ℝ) (s : Scene a),
    (∀ (k : Fin K) i j, Continuous (fun x : ℝ × ℝ => channel s B x.1 x.2 k i j)) ∧
    (∀ d : ℝ, channel (K := K) s B 0 d = mainPart s B)

def LocalConditioning : Prop :=
  ∀ (a K : ℕ) (B hi τ : ℝ) (G : ℝ → ℝ → Response a K),
    0 < B → τ < hi → (∀ k, (G 0 0 k).det ≠ 0) →
    (∀ k i j, ContinuousAt (fun x : ℝ × ℝ => G x.1 x.2 k i j) (0, 0)) →
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ Near B hi τ (fun η d => Conditioned (G η d) l u)

def Stable : Prop :=
  MainNonsingular ∧ ∀ (a K : ℕ) (B lo hi : ℝ), Setup a K B lo hi →
    ∀ s : Scene a, Admissible lo hi s →
      ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ Near B hi s.2.2
        (fun η d => Conditioned (channel (K := K) s B η d) l u)

def FixedComparison : Prop :=
  BudgetEquivalence → ∀ (a K : ℕ) (G : Response a K) (c : ℕ) (l u : ℝ),
    0 < a → 0 < K → 0 < l → 0 < u → Conditioned G l u →
    l * width (inverseStack G) c ≤ ((a : ℝ) * (K : ℝ)) * optimum G c ∧
    ((a : ℝ) * (K : ℝ)) * optimum G c ≤ u * width (inverseStack G) c

def Hardware : Prop :=
  MainNonsingular ∧ ∀ (a K : ℕ) (B lo hi : ℝ), Setup a K B lo hi →
    ∀ s : Scene a, Admissible lo hi s →
      ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ Near B hi s.2.2 (fun η d => ∀ c : ℕ,
        l * width (model K B s η d) c ≤ budgetError K B s c η d ∧
        budgetError K B s c η d ≤ u * width (model K B s η d) c)

/-- B. Coefficients use real derivatives of complex entries at the origin.
The mixed term is the delay derivative of the amplitude derivative. -/
def slope (f : ℝ → ℝ → ℂ) (d : ℝ) : ℂ :=
  deriv (fun η : ℝ => f η d) 0

def curve (f : ℝ → ℝ → ℂ) : ℂ :=
  (deriv (fun t : ℝ => deriv (fun η : ℝ => f η 0) t) 0) / 2

def mixed (f : ℝ → ℝ → ℂ) : ℂ :=
  deriv (slope f) 0

def entry {a K : ℕ} (F : Family a K) (ij : Row a) (k : Fin K) (η d : ℝ) : ℂ :=
  F η d ij k

def first {a K : ℕ} (F : Family a K) : Stack a K :=
  Matrix.of fun ij k => slope (entry F ij k) 0

def second {a K : ℕ} (F : Family a K) : Stack a K :=
  Matrix.of fun ij k => curve (entry F ij k)

def crossTerm {a K : ℕ} (F : Family a K) : Stack a K :=
  Matrix.of fun ij k => mixed (entry F ij k)

def residual (f : ℝ → ℝ → ℂ) (η d : ℝ) : ℂ :=
  f η d - (f 0 0 + (η : ℂ) * slope f 0 + (η : ℂ) ^ 2 * curve f +
    (η : ℂ) * (d : ℂ) * mixed f)

def remainder {a K : ℕ} (F : Family a K) (η d : ℝ) : Stack a K :=
  Matrix.of fun ij k => residual (entry F ij k) η d

def tailScale (η d : ℝ) : ℝ :=
  η ^ 2 * (η ^ 2 + d ^ 2) ^ 2

def Smooth (f : ℝ → ℝ → ℂ) : Prop :=
  ContDiffAt ℝ 3 (fun x : ℝ × ℝ => f x.1 x.2) (0, 0)

def ScalarControl (B hi τ : ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ Near B hi τ
    (fun η d => ‖residual f η d‖ ^ 2 ≤ M * tailScale η d)

def ExpansionBound {a K : ℕ} (B hi τ : ℝ) (F : Family a K) : Prop :=
  ∃ M : ℝ, 0 < M ∧ Near B hi τ
    (fun η d => cost (remainder F η d) ≤ M * tailScale η d)

def SmoothChannel : Prop :=
  ∀ (a K : ℕ) (B : ℝ) (s : Scene a) (k : Fin K) i j,
    Smooth (fun η d => channel s B η d k i j)

def SmoothInverse : Prop :=
  ∀ (a : ℕ) (G : ℝ → ℝ → Square a), (G 0 0).det ≠ 0 →
    (∀ i j, Smooth (fun η d => G η d i j)) →
      ∀ i j, Smooth (fun η d => (G η d)⁻¹ i j)

def SmoothModel : Prop :=
  MainNonsingular → ∀ (a K : ℕ) (B lo hi : ℝ), Setup a K B lo hi →
    ∀ s : Scene a, Admissible lo hi s →
      ∀ ij k, Smooth (entry (model K B s) ij k)

def ZeroSlice : Prop :=
  ∀ (a K : ℕ) (B : ℝ) (s : Scene a) (d : ℝ), model K B s 0 d = model K B s 0 0

def ScalarTaylor : Prop :=
  ∀ (B hi τ : ℝ) (f : ℝ → ℝ → ℂ), 0 < B → τ < hi →
    Smooth f → (∀ d, f 0 d = f 0 0) → ScalarControl B hi τ f

def FiniteAggregation : Prop :=
  ∀ (a K : ℕ) (B hi τ : ℝ) (F : Family a K), 0 < B → τ < hi →
    (∀ ij k, ScalarControl B hi τ (entry F ij k)) → ExpansionBound B hi τ F

def Expansion : Prop :=
  MainNonsingular → ∀ (a K : ℕ) (B lo hi : ℝ), Setup a K B lo hi →
    ∀ s : Scene a, Admissible lo hi s → ExpansionBound B hi s.2.2 (model K B s)

/-- C. Generic rank questions. All probes are complex-linear, without conjugation. -/
def temporal {a : ℕ} (K : ℕ) (B : ℝ) (τ : Fin a → ℝ) : Matrix (Fin a) (Fin K) ℂ :=
  Matrix.of fun j k => phase (tone B k) (-τ j)

def atoms {a : ℕ} (U V : Square a) (g : Fin a → ℂ) : Matrix (Row a) (Fin a) ℂ :=
  Matrix.of fun ij j => (Vᴴ)⁻¹ ij.1 j * (g j)⁻¹ * U⁻¹ j ij.2

def DelayRank : Prop :=
  ∀ (a K : ℕ) (B lo hi : ℝ) (τ : Fin a → ℝ), Setup a K B lo hi →
    Function.Injective τ → (∀ j, τ j ∈ Set.Ioo lo hi) → (temporal K B τ).rank = a

def AtomRank : Prop :=
  ∀ (a : ℕ) (U V : Square a) (g : Fin a → ℂ), U.det ≠ 0 → V.det ≠ 0 →
    (∀ j, g j ≠ 0) → (atoms U V g).rank = a

def BaselineProduct : Prop :=
  ∀ (a K : ℕ) (B lo hi : ℝ), Setup a K B lo hi →
    ∀ s : Scene a, Admissible lo hi s →
      model K B s 0 0 =
        atoms (array s Prod.fst) (array s Prod.snd) (fun j => gain (s.1 j).1) *
          temporal K B (fun j => (s.1 j).2)

def DistinctDelays : Prop :=
  ∀ a : ℕ, ∀ᵐ s ∂(volume : Measure (Scene a)), Function.Injective (fun j => (s.1 j).2)

def Generic (P : ∀ a K : ℕ, Family a K → Prop) : Prop :=
  ∀ (a K : ℕ) (B lo hi : ℝ), Setup a K B lo hi →
    ∀ᵐ s ∂(volume : Measure (Scene a)), Admissible lo hi s → P a K (model K B s)

def BaseRank : Prop :=
  Generic (fun a _ F => (F 0 0).rank = a)

def pairColumns {a K : ℕ} (X Y : Stack a K) : Matrix (Row a) (Fin K ⊕ Fin K) ℂ :=
  Matrix.of fun ij => Sum.elim (X ij) (Y ij)

def ColumnCap {a K : ℕ} (F : Family a K) : Prop :=
  (pairColumns (F 0 0) (first F)).rank ≤ threshold a

def BlockGrowth {a K : ℕ} (F : Family a K) : Prop :=
  (Matrix.fromBlocks (F 0 0) (first F) 0 (F 0 0)).rank ≥ a + threshold a

abbrev Probe (a K : ℕ) := StackVec a × ToneVec K

def Eligible {a K : ℕ} (F : Family a K) (p : Probe a K) : Prop :=
  Matrix.vecMul p.1 (F 0 0) = 0 ∧ Matrix.vecMul p.1 (first F) = 0 ∧
  (F 0 0).mulVec p.2 = 0 ∧ ∃ w : ToneVec K, (first F).mulVec p.2 = (F 0 0).mulVec w

def readout {a K : ℕ} (p : Probe a K) (X : Stack a K) : ℂ :=
  ∑ ij, p.1 ij * (X.mulVec p.2) ij

def Visible {a K : ℕ} (F : Family a K) : Prop :=
  ∃ p q : Probe a K, Eligible F p ∧ Eligible F q ∧
    readout p (second F) * readout q (crossTerm F) -
      readout q (second F) * readout p (crossTerm F) ≠ 0

def SharedColumns : Prop :=
  Generic (fun _ _ F => ColumnCap F)

def FirstGrowth : Prop :=
  Generic (fun _ _ F => BlockGrowth F)

def TwoDirections : Prop :=
  Generic (fun _ _ F => Visible F)

def Shape {a K : ℕ} (F : Family a K) : Prop :=
  (F 0 0).rank = a ∧ ColumnCap F ∧ BlockGrowth F ∧ Visible F

def Geometry : Prop :=
  Generic (fun _ _ F => Shape F)

/-- D. Deterministic approximation problems on abstract matrix families.
There is no channel law in this branch. -/
def distanceAt {a K : ℕ} (F : Family a K) (c : ℕ) (η d : ℝ) : ℝ :=
  width (F η d) c

def Upper (B hi τ : ℝ) (F S : ℝ → ℝ → ℝ) : Prop :=
  ∃ u : ℝ, 0 < u ∧ Near B hi τ (fun η d => F η d ≤ u * S η d)

def Lower (B hi τ : ℝ) (F S : ℝ → ℝ → ℝ) : Prop :=
  ∃ l : ℝ, 0 < l ∧ Near B hi τ (fun η d => l * S η d ≤ F η d)

def BothUpper : Prop :=
  ∀ (a K : ℕ) (B hi τ : ℝ) (F : Family a K),
    3 ≤ a → a ^ 2 ≤ K → 0 < B → τ < hi → ExpansionBound B hi τ F →
    (F 0 0).rank = a → ColumnCap F →
    Upper B hi τ (distanceAt F (threshold a - 1)) belowScale ∧
    Upper B hi τ (distanceAt F (threshold a)) atScale

def BelowLower : Prop :=
  ∀ (a K : ℕ) (B hi τ : ℝ) (F : Family a K),
    3 ≤ a → a ^ 2 ≤ K → 0 < B → τ < hi → ExpansionBound B hi τ F →
    (F 0 0).rank = a → BlockGrowth F →
    Lower B hi τ (distanceAt F (threshold a - 1)) belowScale

def responsePair {a K : ℕ} (F : Family a K) (p : Probe a K) (x y : ℝ) : ℂ :=
  (x : ℂ) * readout p (second F) + (y : ℂ) * readout p (crossTerm F)

def Separated {a K : ℕ} (F : Family a K) : Prop :=
  ∃ p q : Probe a K, Eligible F p ∧ Eligible F q ∧
    ∃ l : ℝ, 0 < l ∧ ∀ x y : ℝ, l * (x ^ 2 + y ^ 2) ≤
      ‖responsePair F p x y‖ ^ 2 + ‖responsePair F q x y‖ ^ 2

def ProbeBound : Prop :=
  ∀ (a K : ℕ) (F : Family a K), Visible F → Separated F

def AtLower : Prop :=
  ∀ (a K : ℕ) (B hi τ : ℝ) (F : Family a K),
    3 ≤ a → a ^ 2 ≤ K → 0 < B → τ < hi → ExpansionBound B hi τ F →
    (F 0 0).rank = a → ColumnCap F → BlockGrowth F → Separated F →
    Lower B hi τ (distanceAt F (threshold a)) atScale

def Approximation : Prop :=
  ∀ (a K : ℕ) (B hi τ : ℝ) (F : Family a K),
    3 ≤ a → a ^ 2 ≤ K → 0 < B → τ < hi → ExpansionBound B hi τ F → Shape F →
    Comparable B hi τ (distanceAt F (threshold a - 1)) belowScale ∧
    Comparable B hi τ (distanceAt F (threshold a)) atScale

/-- Conditional targets are separate from the nodes they connect. -/
def BudgetJoin : Prop :=
  RankCap → RankRealization → BudgetEquivalence

def StabilityJoin : Prop :=
  MainNonsingular → ContinuousEcho → LocalConditioning → Stable

def HardwareJoin : Prop :=
  BudgetEquivalence → Stable → FixedComparison → Hardware

def SmoothJoin : Prop :=
  SmoothChannel → SmoothInverse → SmoothModel

def ExpansionJoin : Prop :=
  SmoothModel → ZeroSlice → ScalarTaylor → FiniteAggregation → Expansion

def BaseJoin : Prop :=
  DelayRank → AtomRank → BaselineProduct → DistinctDelays → BaseRank

def GeometryJoin : Prop :=
  BaseRank → SharedColumns → FirstGrowth → TwoDirections → Geometry

def ApproximationJoin : Prop :=
  BothUpper → BelowLower → ProbeBound → AtLower → Approximation

def RootJoin : Prop :=
  Hardware → Expansion → Geometry → Approximation → LCD010_AirCalibration.Conjecture

end RT10
end

#check RT10.RankCap
#print axioms RT10.RankCap
#check RT10.RankRealization
#print axioms RT10.RankRealization
#check RT10.BudgetEquivalence
#print axioms RT10.BudgetEquivalence
#check RT10.MainNonsingular
#print axioms RT10.MainNonsingular
#check RT10.ContinuousEcho
#print axioms RT10.ContinuousEcho
#check RT10.LocalConditioning
#print axioms RT10.LocalConditioning
#check RT10.Stable
#print axioms RT10.Stable
#check RT10.FixedComparison
#print axioms RT10.FixedComparison
#check RT10.Hardware
#print axioms RT10.Hardware
#check RT10.SmoothChannel
#print axioms RT10.SmoothChannel
#check RT10.SmoothInverse
#print axioms RT10.SmoothInverse
#check RT10.SmoothModel
#print axioms RT10.SmoothModel
#check RT10.ZeroSlice
#print axioms RT10.ZeroSlice
#check RT10.ScalarTaylor
#print axioms RT10.ScalarTaylor
#check RT10.FiniteAggregation
#print axioms RT10.FiniteAggregation
#check RT10.Expansion
#print axioms RT10.Expansion
#check RT10.DelayRank
#print axioms RT10.DelayRank
#check RT10.AtomRank
#print axioms RT10.AtomRank
#check RT10.BaselineProduct
#print axioms RT10.BaselineProduct
#check RT10.DistinctDelays
#print axioms RT10.DistinctDelays
#check RT10.BaseRank
#print axioms RT10.BaseRank
#check RT10.SharedColumns
#print axioms RT10.SharedColumns
#check RT10.FirstGrowth
#print axioms RT10.FirstGrowth
#check RT10.TwoDirections
#print axioms RT10.TwoDirections
#check RT10.Geometry
#print axioms RT10.Geometry
#check RT10.BothUpper
#print axioms RT10.BothUpper
#check RT10.BelowLower
#print axioms RT10.BelowLower
#check RT10.ProbeBound
#print axioms RT10.ProbeBound
#check RT10.AtLower
#print axioms RT10.AtLower
#check RT10.Approximation
#print axioms RT10.Approximation
#check RT10.BudgetJoin
#print axioms RT10.BudgetJoin
#check RT10.StabilityJoin
#print axioms RT10.StabilityJoin
#check RT10.HardwareJoin
#print axioms RT10.HardwareJoin
#check RT10.SmoothJoin
#print axioms RT10.SmoothJoin
#check RT10.ExpansionJoin
#print axioms RT10.ExpansionJoin
#check RT10.BaseJoin
#print axioms RT10.BaseJoin
#check RT10.GeometryJoin
#print axioms RT10.GeometryJoin
#check RT10.ApproximationJoin
#print axioms RT10.ApproximationJoin
#check RT10.RootJoin
#print axioms RT10.RootJoin
