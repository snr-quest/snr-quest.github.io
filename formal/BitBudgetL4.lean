import ResearchTree

/-!
CD-005 · Level-4 analytical and basin-decomposition goals.
All goals and joins here are proposition definitions only.
The original conjecture remains in BitBudget.lean and Level 1-3 splits remain in ResearchTree.lean.
-/

noncomputable section
set_option autoImplicit false
open Real Filter MeasureTheory
open scoped Topology

namespace RT5L4
open LCD005_SamplingPhaseTransition RT5

def poly {n : ℕ} (c : Fin (n + 1) → ℝ) (w : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), c k * Real.cos ((k.val : ℝ) * w)

def epsB (B : ℕ) : ℝ :=
  1 / ((2 ^ B - 1 : ℕ) : ℝ)

def approxErr (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ :=
  Real.sqrt ((∫ w in band s, (1 - q w * poly c w) ^ 2) / π)

def quantErr (s : ℝ) (B : ℕ) {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ :=
  epsB B * gainNorm s * (∑ k : Fin (n + 1), |c k|)

def dualObj (s : ℝ) (p : Plan) (c : Fin (p.n + 1) → ℝ) : ℝ :=
  approxErr s c + quantErr s p.bits c

def analyticRadius (s : ℝ) (p : Plan) : ℝ :=
  sInf (Set.range (dualObj s p))

/-- CD-005-SL1. Upper bound on minimax radius via explicit linear cosine-polynomial decoders. -/
def MinimaxUpper : Prop :=
  ∀ s : ℝ, 0 < s → s < 1/8 → ∀ p : Plan, 0 < p.bits → radius s p ≤ analyticRadius s p

/-- CD-005-SL2. Lower bound on minimax radius via dual colliding spectra. -/
def MinimaxLower : Prop :=
  ∀ s : ℝ, 0 < s → s < 1/8 → ∀ p : Plan, 0 < p.bits → analyticRadius s p ≤ radius s p

/-- CD-005-SL3. Left side strictly beats bit-starved high-sample plans with 2b ≤ x. -/
def LeftBeatsBitStarved (t : Candidate) : Prop :=
  near t true fun _ s C =>
    ∃ v, allowed C v ∧ chosen t true C v ∧
      ∀ p, allowed C p → 2 * t.b ≤ x C p → analyticRadius s v < analyticRadius s p

/-- CD-005-SL4. Left side beats intermediate high-basin plans with h ≤ x < 2b. -/
def LeftBeatsHighBasin (t : Candidate) : Prop :=
  near t true fun _ s C =>
    ∃ v, allowed C v ∧ chosen t true C v ∧
      ∀ p, allowed C p → chosen t false C p → x C p < 2 * t.b →
        analyticRadius s v < analyticRadius s p

def LeftWinsJoin : Prop :=
  ∀ t, valid t → MinimaxUpper → MinimaxLower →
    LeftBeatsBitStarved t → LeftBeatsHighBasin t → LeftWins t

/-- CD-005-SR1. Right side beats severely undersampled plans with x < a/2. -/
def RightBeatsUndersampled (t : Candidate) : Prop :=
  near t false fun _ s C =>
    ∃ v, allowed C v ∧ chosen t false C v ∧
      ∀ p, allowed C p → x C p < t.a / 2 → radius s v < radius s p

/-- CD-005-SR2. Right side beats moderate low-basin plans with a/2 ≤ x < h. -/
def RightBeatsLowBasin (t : Candidate) : Prop :=
  near t false fun _ s C =>
    ∃ v, allowed C v ∧ chosen t false C v ∧
      ∀ p, allowed C p → t.a / 2 ≤ x C p → chosen t true C p → radius s v < radius s p

def RightWinsJoin : Prop :=
  ∀ t, valid t → RightBeatsUndersampled t → RightBeatsLowBasin t → RightWins t

/-- CD-005-XL1. Eliminate severely undersampled plans (x < a/2) when left basin wins. -/
def TooFewExtremeLeft (t : Candidate) : Prop :=
  near t true fun _ s C =>
    ∀ p, allowed C p → x C p < t.a / 2 → defeated s C p

/-- CD-005-XL2. Eliminate moderately undersampled plans (a/2 ≤ x ≤ a - ε) in left basin. -/
def TooFewNearLeft (t : Candidate) : Prop :=
  near t true fun ε s C =>
    ∀ p, allowed C p → chosen t true C p → t.a / 2 ≤ x C p → x C p ≤ t.a - ε →
      defeated s C p

/-- CD-005-XL3. Eliminate undersampled plans (x ≤ b - ε) in right basin. -/
def TooFewRight (t : Candidate) : Prop :=
  near t false fun ε s C =>
    ∀ p, allowed C p → chosen t false C p → x C p ≤ t.b - ε → defeated s C p

def TooFewJoin : Prop :=
  ∀ t, valid t → TooFewExtremeLeft t → TooFewNearLeft t → TooFewRight t → TooFew t

/-- CD-005-XH1. Eliminate oversampled plans (a + ε ≤ x) in left basin. -/
def TooManyLeft (t : Candidate) : Prop :=
  near t true fun ε s C =>
    ∀ p, allowed C p → chosen t true C p → t.a + ε ≤ x C p → defeated s C p

/-- CD-005-XH2. Eliminate moderately oversampled plans (b + ε ≤ x < 2b) in right basin. -/
def TooManyNearRight (t : Candidate) : Prop :=
  near t false fun ε s C =>
    ∀ p, allowed C p → chosen t false C p → t.b + ε ≤ x C p → x C p < 2 * t.b →
      defeated s C p

/-- CD-005-XH3. Eliminate bit-starved high-sample plans (2b ≤ x) on right side. -/
def TooManyExtremeRight (t : Candidate) : Prop :=
  near t false fun _ s C =>
    ∀ p, allowed C p → 2 * t.b ≤ x C p → defeated s C p

def TooManyJoin : Prop :=
  ∀ t, valid t → TooManyLeft t → TooManyNearRight t → TooManyExtremeRight t → TooMany t

end RT5L4

#check RT5L4.MinimaxUpper
#print axioms RT5L4.MinimaxUpper
#check RT5L4.MinimaxLower
#print axioms RT5L4.MinimaxLower
#check RT5L4.LeftBeatsBitStarved
#print axioms RT5L4.LeftBeatsBitStarved
#check RT5L4.LeftBeatsHighBasin
#print axioms RT5L4.LeftBeatsHighBasin
#check RT5L4.LeftWinsJoin
#print axioms RT5L4.LeftWinsJoin
#check RT5L4.RightBeatsUndersampled
#print axioms RT5L4.RightBeatsUndersampled
#check RT5L4.RightBeatsLowBasin
#print axioms RT5L4.RightBeatsLowBasin
#check RT5L4.RightWinsJoin
#print axioms RT5L4.RightWinsJoin
#check RT5L4.TooFewExtremeLeft
#print axioms RT5L4.TooFewExtremeLeft
#check RT5L4.TooFewNearLeft
#print axioms RT5L4.TooFewNearLeft
#check RT5L4.TooFewRight
#print axioms RT5L4.TooFewRight
#check RT5L4.TooFewJoin
#print axioms RT5L4.TooFewJoin
#check RT5L4.TooManyLeft
#print axioms RT5L4.TooManyLeft
#check RT5L4.TooManyNearRight
#print axioms RT5L4.TooManyNearRight
#check RT5L4.TooManyExtremeRight
#print axioms RT5L4.TooManyExtremeRight
#check RT5L4.TooManyJoin
#print axioms RT5L4.TooManyJoin
