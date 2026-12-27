import ChainGap
import BitBudget

/-!
Research Tree · proposed obligations only. The joins, too, are open propositions.
The two original targets remain in their own modules. No ED result is assumed.
-/

noncomputable section
open Real Filter
open scoped Topology

namespace RT4
open LCD004_RFChainGap

def scale (m : ℕ) : ℝ := Real.log (2 * (m : ℝ)) ^ 2
def base : ℝ := 1 / (2 * π ^ 2)
def change (ν : ℝ) : ℝ := (2 * ν - ν ^ 2) / (2 * π ^ 2)

def alongGaps (test : ℕ → ℕ → ℝ → ℝ → Prop) : Prop :=
  ∀ (g : ℕ → ℕ) (ν : ℝ), ν ∈ Set.Icc (0 : ℝ) 1 →
    (∀ m, g m ≤ m) →
    Tendsto (fun m : ℕ => Real.log (1 + (g m : ℝ)) / Real.log (2 * (m : ℝ)))
      atTop (𝓝 ν) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, test m (g m) ν ε

/-- CD-004-U. Only an upper budget for a feasible front end. -/
def Upper : Prop :=
  alongGaps fun m g ν ε =>
    ∃ k, feasible m g k ∧ (k : ℝ) - 2 * m ≤ (base + change ν + ε) * scale m

/-- CD-004-L. Only the necessary budget. -/
def Lower : Prop :=
  alongGaps fun m g ν ε =>
    ∀ k, feasible m g k → (base + change ν - ε) * scale m ≤ (k : ℝ) - 2 * m

/-- CD-004-U0. A single band with no internal gap. -/
def BaseUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    ∃ k, feasible m 0 k ∧ (k : ℝ) - 2 * m ≤ (base + ε) * scale m

/-- CD-004-UD. Bound only the cost of opening a gap, at the same tolerance. -/
def OpenGap : Prop :=
  alongGaps fun m g ν ε =>
    ∀ k, feasible m 0 k →
      ∃ l, feasible m g l ∧ (l : ℝ) - k ≤ (change ν + ε) * scale m

/-- CD-004-L0. An obstruction for the contiguous interval alone. -/
def BaseLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    ∀ k, feasible m 0 k → (base - ε) * scale m ≤ (k : ℝ) - 2 * m

/-- CD-004-LD. Necessary extra dimension relative to a feasible no-gap budget. -/
def CloseGap : Prop :=
  alongGaps fun m g ν ε =>
    ∀ l, feasible m g l →
      ∃ k, feasible m 0 k ∧ (change ν - ε) * scale m ≤ (l : ℝ) - k

def UpperJoin : Prop := (BaseUpper ∧ OpenGap) → Upper
def LowerJoin : Prop := (BaseLower ∧ CloseGap) → Lower
/-- This obligation also carries existence and minimality at every positive m. -/
def RootJoin : Prop := (Upper ∧ Lower) → LCD004_RFChainGap.Conjecture

end RT4

namespace RT5
open LCD005_SamplingPhaseTransition

/-- One shared candidate for the entire tree. Finding it is part of the goal. -/
structure Candidate where
  s₀ : ℝ
  a : ℝ
  b : ℝ

def valid (t : Candidate) : Prop :=
  2650/100000 < t.s₀ ∧ t.s₀ < 2651/100000 ∧ 0 < t.a ∧ 0 < t.b ∧
    29/10 < t.b/t.a ∧ t.b/t.a < 31/10

def x (C : ℕ) (p : Plan) : ℝ := (samples p : ℝ) / Real.sqrt C
def utilized (C : ℕ) (p : Plan) : ℝ := (samples p : ℝ) * p.bits / C

/-- The midpoint belongs to the upper basin. -/
def chosen (t : Candidate) (left : Bool) (C : ℕ) (p : Plan) : Prop :=
  if left then x C p < (t.a + t.b) / 2 else (t.a + t.b) / 2 ≤ x C p

def near (t : Candidate) (left : Bool) (test : ℝ → ℝ → ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ s : ℝ, 0 < s → s < 1/8 → (if left then s < t.s₀ else t.s₀ < s) →
      |s - t.s₀| < δ →
      ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C → test ε s C

def defeated (s : ℝ) (C : ℕ) (p : Plan) : Prop :=
  ∃ v, allowed C v ∧ radius s v < radius s p

/-- CD-005-S. Require strict exclusion of the other basin, including ties. -/
def Switch (t : Candidate) : Prop :=
  ∀ left, near t left fun _ s C =>
    (∃ p, optimal s C p) ∧ ∀ p, optimal s C p → chosen t left C p

/-- CD-005-SL. A single admissible competitor against the entire high basin. -/
def LeftWins (t : Candidate) : Prop :=
  near t true fun _ s C =>
    ∃ v, allowed C v ∧ chosen t true C v ∧
      ∀ p, allowed C p → chosen t false C p → radius s v < radius s p

/-- CD-005-SR. The reverse comparison on the other side of the cut. -/
def RightWins (t : Candidate) : Prop :=
  near t false fun _ s C =>
    ∃ v, allowed C v ∧ chosen t false C v ∧
      ∀ p, allowed C p → chosen t true C p → radius s v < radius s p

/-- CD-005-X. Only sample localization, only within the selected basin. -/
def Localize (t : Candidate) : Prop :=
  ∀ left, near t left fun ε s C =>
    ∀ p, optimal s C p → chosen t left C p →
      |x C p - (if left then t.a else t.b)| < ε

/-- CD-005-XL. Eliminate undersampling by a strict competitor. -/
def TooFew (t : Candidate) : Prop :=
  ∀ left, near t left fun ε s C =>
    ∀ p, allowed C p → chosen t left C p →
      x C p ≤ (if left then t.a else t.b) - ε → defeated s C p

/-- CD-005-XH. Eliminate oversampling by a strict competitor. -/
def TooMany (t : Candidate) : Prop :=
  ∀ left, near t left fun ε s C =>
    ∀ p, allowed C p → chosen t left C p →
      (if left then t.a else t.b) + ε ≤ x C p → defeated s C p

/-- CD-005-B. Rule out macroscopic slack only in a fixed neighborhood. -/
def Budget (t : Candidate) : Prop :=
  ∀ left, near t left fun ε s C =>
    ∀ p, allowed C p → chosen t left C p →
      |x C p - (if left then t.a else t.b)| < t.a / 2 →
      utilized C p ≤ 1 - ε → defeated s C p

def SwitchJoin : Prop :=
  ∀ t, valid t → (LeftWins t ∧ RightWins t) → Switch t
def LocalizeJoin : Prop :=
  ∀ t, valid t → (TooFew t ∧ TooMany t) → Localize t
/-- A single existential binder, deliberately outside all three branches. -/
def Joint : Prop := ∃ t, valid t ∧ Switch t ∧ Localize t ∧ Budget t
def RootJoin : Prop := Joint → LCD005_SamplingPhaseTransition.Conjecture

end RT5

#check RT4.Upper
#print axioms RT4.Upper
#check RT4.Lower
#print axioms RT4.Lower
#check RT4.BaseUpper
#print axioms RT4.BaseUpper
#check RT4.OpenGap
#print axioms RT4.OpenGap
#check RT4.BaseLower
#print axioms RT4.BaseLower
#check RT4.CloseGap
#print axioms RT4.CloseGap
#check RT4.UpperJoin
#print axioms RT4.UpperJoin
#check RT4.LowerJoin
#print axioms RT4.LowerJoin
#check RT4.RootJoin
#print axioms RT4.RootJoin
#check RT5.Switch
#print axioms RT5.Switch
#check RT5.LeftWins
#print axioms RT5.LeftWins
#check RT5.RightWins
#print axioms RT5.RightWins
#check RT5.Localize
#print axioms RT5.Localize
#check RT5.TooFew
#print axioms RT5.TooFew
#check RT5.TooMany
#print axioms RT5.TooMany
#check RT5.Budget
#print axioms RT5.Budget
#check RT5.SwitchJoin
#print axioms RT5.SwitchJoin
#check RT5.LocalizeJoin
#print axioms RT5.LocalizeJoin
#check RT5.Joint
#print axioms RT5.Joint
#check RT5.RootJoin
#print axioms RT5.RootJoin
