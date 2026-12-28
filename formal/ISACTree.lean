import ISAC
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! CD-009. These are open research targets, including the conditional joins.
The random bank and the scalar comparison are proposed routes only.
Neither is an assumption in ISAC.lean. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ComplexConjugate Topology

namespace RT9
open LCD009_ISACReferenceBits

/-- A. Calibrate the target reliability without assuming an inverse CDF. -/
def CdfContinuity : Prop :=
  Continuous phi

def CdfOrder : Prop :=
  StrictMono phi

def CdfLimits : Prop :=
  Tendsto phi atBot (𝓝 0) ∧ Tendsto phi atTop (𝓝 1)

def Calibration : Prop :=
  Continuous phi ∧ StrictMono phi ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q : ℝ, Quantile ε q

/-- B. A proposed achievability route. A bank is fixed before seeing the block. -/
abbrev Bank (n b : ℕ) := Message b → Wave n
abbrev Encoder (n b : ℕ) := Bank n b × Wave n → Message b
abbrev Decoder (n b : ℕ) := Bank n b × Message b × Wave n → Grid n

def bankLaw (n b : ℕ) : Measure (Bank n b) :=
  Measure.pi (fun _ : Message b => waveLaw n)

def score {n : ℕ} (h x : Wave n) : ℝ :=
  ‖∑ t, conj (h t) * x t‖ / Real.sqrt (∑ t, ‖h t‖ ^ 2)

def Selects {n b : ℕ} (f : Encoder n b) : Prop :=
  Measurable f ∧ ∀ (h : Bank n b) (x : Wave n) (i : Message b),
    score (h i) x ≤ score (h (f (h, x))) x

def Searches {n b : ℕ} (g : Decoder n b) : Prop :=
  Measurable g ∧ ∀ (h : Bank n b) (i : Message b) (y : Wave n) (d : Grid n),
    score (shift d (h i)) y ≤ score (shift (g (h, i, y)) (h i)) y

def FiniteSelector : Prop :=
  ∀ (α ι : Type) [MeasurableSpace α] [MeasurableSpace ι] [Finite ι] [Nonempty ι]
    (v : ι → α → ℝ), (∀ i, Measurable (v i)) →
      ∃ f : α → ι, Measurable f ∧ ∀ a i, v i a ≤ v (f a) a

def MeasurableScores : Prop :=
  ∀ (n b : ℕ), 2 ≤ n →
    (∀ i : Message b, Measurable (fun p : Bank n b × Wave n => score (p.1 i) p.2)) ∧
    (∀ d : Grid n, Measurable (fun p : Bank n b × Message b × Wave n =>
      score (shift d (p.1 p.2.1)) p.2.2))

def Rules : Prop :=
  ∀ (n b : ℕ), 2 ≤ n →
    (∃ f : Encoder n b, Selects f) ∧ (∃ g : Decoder n b, Searches g)

def bitsUp (γ q δ : ℝ) (n : ℕ) : ℕ :=
  ⌈center γ q n + δ / 2 * Real.sqrt (gridBits n)⌉₊

def slack (n : ℕ) : ℝ :=
  (Real.sqrt (Real.sqrt (gridBits n)))⁻¹

def alignment (b n : ℕ) : ℝ :=
  Real.sqrt ((b : ℝ) * Real.log 2) - slack n

def threshold (γ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((1 + γ) * Real.log ((n : ℝ) ^ 2)) + slack n

def scale (γ : ℝ) : ℝ :=
  γ * Real.sqrt (Real.log 2) / Real.sqrt (2 * (1 + γ))

def miss (n b : ℕ) (u : ℝ) : ℝ :=
  ((bankLaw n b).prod (waveLaw n)).real
    {p | ∀ i : Message b, score (p.1 i) p.2 < u}

def response {n b : ℕ} (γ : ℝ) (f : Encoder n b) (h : Bank n b) (ω : Sample n)
    (d : Grid n) : ℝ :=
  score (shift d (h (f (h, ω.1)))) (echo γ ω)

def hit {n b : ℕ} (γ t : ℝ) (f : Encoder n b) : ℝ :=
  ((bankLaw n b).prod (law n)).real
    {p | t < response γ f p.1 p.2 p.2.2.2.2}

def falseAlarm {n b : ℕ} (γ t : ℝ) (f : Encoder n b) : ℝ :=
  ((bankLaw n b).prod (law n)).real
    {p | ∃ d : Grid n, d ≠ p.2.2.2.2 ∧ t ≤ response γ f p.1 p.2 d}

def BankCoverage : Prop :=
  ∀ γ q δ : ℝ, 0 < γ → 0 < δ →
    Tendsto (fun n : ℕ => miss n (bitsUp γ q δ n) (alignment (bitsUp γ q δ n) n))
      atTop (𝓝 0)

def ThresholdMargin : Prop :=
  ∀ γ q δ : ℝ, 0 < γ → 0 < δ →
    ∀ᶠ n : ℕ in atTop, 0 < alignment (bitsUp γ q δ n) n ∧
      q + δ * scale γ / 4 ≤ Real.sqrt 2 *
        (Real.sqrt γ * alignment (bitsUp γ q δ n) n - threshold γ n)

def NoiseProjection : Prop :=
  ∀ (n b : ℕ) (γ t u : ℝ) (f : Encoder n b), 2 ≤ n → 0 < γ → 0 < u → Selects f →
    (1 - miss n b u) * phi (Real.sqrt 2 * (Real.sqrt γ * u - t)) ≤ hit γ t f

def TruePeak : Prop :=
  Calibration → ∀ γ ε q δ : ℝ, 0 < γ → 0 < ε → ε < 1 / 2 → Quantile ε q → 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ f : Encoder n (bitsUp γ q δ n), Selects f →
        1 - ε + c ≤ hit γ (threshold γ n) f

def WrongPeaks : Prop :=
  ∀ γ q δ a : ℝ, 0 < γ → 0 < δ → 0 < a →
    ∀ᶠ n : ℕ in atTop, ∀ f : Encoder n (bitsUp γ q δ n), Selects f →
      falseAlarm γ (threshold γ n) f < a

def FixedBank : Prop :=
  ∀ (n b : ℕ) (γ ε t : ℝ) (f : Encoder n b) (g : Decoder n b),
    2 ≤ n → 0 < γ → 0 < ε → ε < 1 / 2 → Selects f → Searches g →
    1 - ε < hit γ t f - falseAlarm γ t f →
      ∃ (h : Bank n b) (s : Scheme n b),
        (∀ x, s.encode x = f (h, x)) ∧ (∀ i y, s.decode (i, y) = g (h, i, y)) ∧
        1 - ε ≤ success γ s

def Achievability : Prop :=
  Calibration → ∀ γ ε q δ : ℝ, 0 < γ → 0 < ε → ε < 1 / 2 → Quantile ε q → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, Feasible n γ ε b ∧
      (b : ℝ) ≤ center γ q n + δ * Real.sqrt (gridBits n)

/-- C. A proposed scalar relaxation for arbitrary measurable schemes.
    Uniformized coordinates include empty and full cells without infinite quantiles. -/
def correlation (γ : ℝ) : ℝ :=
  Real.sqrt (γ / (1 + γ))

def profile (ρ p r : ℝ) : ℝ :=
  let normal := gaussianReal 0 1
  (normal.prod normal).real
    {w | phi w.1 ≤ p ∧ phi (ρ * w.1 + Real.sqrt (1 - ρ ^ 2) * w.2) ≤ r}

def encMass {n b : ℕ} (s : Scheme n b) (i : Message b) : ℝ :=
  (waveLaw n).real {x | s.encode x = i}

def decMass {n b : ℕ} (γ : ℝ) (s : Scheme n b) (i : Message b) (d : Grid n) : ℝ :=
  (waveLaw n).real
    {z | s.decode (i, fun t => (Real.sqrt (1 + γ) : ℂ) * z t) = d}

def jointMass {n b : ℕ} (γ : ℝ) (s : Scheme n b) (i : Message b) (d : Grid n) : ℝ :=
  (law n).real
    {ω | s.encode ω.1 = i ∧ ω.2.2.2 = d ∧ s.decode (i, echo γ ω) = d}

def CellComparison : Prop :=
  ∀ (n b : ℕ) (γ : ℝ) (s : Scheme n b) (i : Message b) (d : Grid n),
    2 ≤ n → 0 < γ → jointMass γ s i d ≤
      ((n : ℝ) ^ 2)⁻¹ * profile (correlation γ) (encMass s i) (decMass γ s i d)

def AverageProfile : Prop :=
  ∀ (m k : ℕ) (ρ : ℝ) (p : Fin m → ℝ) (r : Fin m → Fin k → ℝ),
    0 < m → 0 < k → 0 < ρ → ρ < 1 → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∀ i j, 0 ≤ r i j) → (∀ i, (∑ j, r i j) = 1) →
      (∑ i, ∑ j, profile ρ (p i) (r i j)) ≤
        (m : ℝ) * k * profile ρ (m : ℝ)⁻¹ (k : ℝ)⁻¹

def CellAccounting : Prop :=
  ∀ (n b : ℕ) (γ : ℝ) (s : Scheme n b), 2 ≤ n → 0 < γ →
    (∑ i, encMass s i) = 1 ∧ (∀ i, (∑ d, decMass γ s i d) = 1) ∧
      (∑ i, ∑ d, jointMass γ s i d) = success γ s

def envelope (γ : ℝ) (n b : ℕ) : ℝ :=
  (2 : ℝ) ^ b * profile (correlation γ) ((2 : ℝ) ^ b)⁻¹ ((n : ℝ) ^ 2)⁻¹

def FiniteBound : Prop :=
  ∀ (n b : ℕ) (γ : ℝ) (s : Scheme n b), 2 ≤ n → 0 < γ → success γ s ≤ envelope γ n b

def bitsDown (γ q δ : ℝ) (n : ℕ) : ℕ :=
  ⌊center γ q n - δ * Real.sqrt (gridBits n)⌋₊

def MoreBits : Prop :=
  ∀ (γ : ℝ) (n : ℕ), 0 < γ → 2 ≤ n → Monotone (envelope γ n)

def RareQuantiles : Prop :=
  Calibration → ∀ γ q δ : ℝ, 0 < γ → 0 < δ →
    ∃ x y : ℕ → ℝ, Tendsto x atTop atBot ∧
      (∀ᶠ n : ℕ in atTop, phi (x n) = ((2 : ℝ) ^ bitsDown γ q δ n)⁻¹ ∧
        phi (y n) = ((n : ℝ) ^ 2)⁻¹) ∧
      Tendsto (fun n => (y n - correlation γ * x n) /
        Real.sqrt (1 - (correlation γ) ^ 2)) atTop (𝓝 (q - δ * scale γ))

def GaussianRatio : Prop :=
  ∀ (ρ a : ℝ) (x y : ℕ → ℝ), 0 < ρ → ρ < 1 → Tendsto x atTop atBot →
    Tendsto (fun n => (y n - ρ * x n) / Real.sqrt (1 - ρ ^ 2)) atTop (𝓝 a) →
    Tendsto (fun n => profile ρ (phi (x n)) (phi (y n)) / phi (x n)) atTop (𝓝 (phi a))

def LowBudget : Prop :=
  Calibration → ∀ γ ε q δ : ℝ, 0 < γ → 0 < ε → ε < 1 / 2 → Quantile ε q → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, (b : ℝ) ≤ center γ q n - δ * Real.sqrt (gridBits n) →
      envelope γ n b < 1 - ε

def Converse : Prop :=
  Calibration → ∀ γ ε q δ : ℝ, 0 < γ → 0 < ε → ε < 1 / 2 → Quantile ε q → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, (b : ℝ) ≤ center γ q n - δ * Real.sqrt (gridBits n) →
      ¬ Feasible n γ ε b

/-- Assembly obligations. No implication is assumed to hold. -/
def CalibrationJoin : Prop :=
  CdfContinuity → CdfOrder → CdfLimits → Calibration

def RulesJoin : Prop :=
  FiniteSelector → MeasurableScores → Rules

def TruePeakJoin : Prop :=
  BankCoverage → ThresholdMargin → NoiseProjection → TruePeak

def AchievabilityJoin : Prop :=
  Rules → TruePeak → WrongPeaks → FixedBank → Achievability

def FiniteBoundJoin : Prop :=
  CellComparison → AverageProfile → CellAccounting → FiniteBound

def LowBudgetJoin : Prop :=
  MoreBits → RareQuantiles → GaussianRatio → LowBudget

def ConverseJoin : Prop :=
  FiniteBound → LowBudget → Converse

def RootJoin : Prop :=
  Calibration → Achievability → Converse → LCD009_ISACReferenceBits.Conjecture

end RT9
end

#check RT9.CdfContinuity
#print axioms RT9.CdfContinuity
#check RT9.CdfOrder
#print axioms RT9.CdfOrder
#check RT9.CdfLimits
#print axioms RT9.CdfLimits
#check RT9.Calibration
#print axioms RT9.Calibration
#check RT9.FiniteSelector
#print axioms RT9.FiniteSelector
#check RT9.MeasurableScores
#print axioms RT9.MeasurableScores
#check RT9.Rules
#print axioms RT9.Rules
#check RT9.BankCoverage
#print axioms RT9.BankCoverage
#check RT9.ThresholdMargin
#print axioms RT9.ThresholdMargin
#check RT9.NoiseProjection
#print axioms RT9.NoiseProjection
#check RT9.TruePeak
#print axioms RT9.TruePeak
#check RT9.WrongPeaks
#print axioms RT9.WrongPeaks
#check RT9.FixedBank
#print axioms RT9.FixedBank
#check RT9.Achievability
#print axioms RT9.Achievability
#check RT9.CellComparison
#print axioms RT9.CellComparison
#check RT9.AverageProfile
#print axioms RT9.AverageProfile
#check RT9.CellAccounting
#print axioms RT9.CellAccounting
#check RT9.FiniteBound
#print axioms RT9.FiniteBound
#check RT9.MoreBits
#print axioms RT9.MoreBits
#check RT9.RareQuantiles
#print axioms RT9.RareQuantiles
#check RT9.GaussianRatio
#print axioms RT9.GaussianRatio
#check RT9.LowBudget
#print axioms RT9.LowBudget
#check RT9.Converse
#print axioms RT9.Converse
#check RT9.CalibrationJoin
#print axioms RT9.CalibrationJoin
#check RT9.RulesJoin
#print axioms RT9.RulesJoin
#check RT9.TruePeakJoin
#print axioms RT9.TruePeakJoin
#check RT9.AchievabilityJoin
#print axioms RT9.AchievabilityJoin
#check RT9.FiniteBoundJoin
#print axioms RT9.FiniteBoundJoin
#check RT9.LowBudgetJoin
#print axioms RT9.LowBudgetJoin
#check RT9.ConverseJoin
#print axioms RT9.ConverseJoin
#check RT9.RootJoin
#print axioms RT9.RootJoin
