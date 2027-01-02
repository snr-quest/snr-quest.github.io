import ResearchTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5

namespace CD005NearUniformity

/-- The allocation times `sqrt C` is exactly the sample count. -/
lemma x_mul_sqrt {C : ℕ} (hC : 0 < C) (p : Plan) :
    x C p * Real.sqrt C = (samples p : ℝ) := by
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hs : 0 < Real.sqrt (C : ℝ) := Real.sqrt_pos.mpr hCpos
  dsimp [x]
  field_simp [hs.ne']

/-- A fixed positive lower bound on `x C p` forces the degree to exceed any
prescribed `N` once `C` is large.  The cutoff is explicit: if `K` is a natural
upper bound for `(2N+1)/x₀`, then `C₀ = K²` works. -/
lemma exists_cutoff_of_x_lower (x₀ : ℝ) (hx₀ : 0 < x₀) (N : ℕ) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∀ p : Plan, x₀ ≤ x C p → N ≤ p.n := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((2 * (N : ℝ) + 1) / x₀)
  have hKpos : 0 < K := by
    by_contra h
    have hK0 : K = 0 := by omega
    subst K
    norm_num at hK
    have hpos : 0 < (2 * (N : ℝ) + 1) / x₀ := div_pos (by positivity) hx₀
    linarith
  refine ⟨K ^ 2, pow_pos hKpos 2, ?_⟩
  intro C hC p hx
  have hCposNat : 0 < C := (pow_pos hKpos 2).trans_le hC
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hCposNat
  have hsqrt : 0 < Real.sqrt (C : ℝ) := Real.sqrt_pos.mpr hCpos
  have hKC : (K : ℝ) ≤ Real.sqrt C := by
    have hsquare : (K : ℝ) ^ 2 ≤ (C : ℝ) := by exact_mod_cast hC
    have h := Real.sqrt_le_sqrt hsquare
    rwa [Real.sqrt_sq (Nat.cast_nonneg K)] at h
  have hKx : 2 * (N : ℝ) + 1 ≤ x₀ * K := by
    have h := (div_le_iff₀ hx₀).mp hK
    nlinarith
  have hxx : x₀ * Real.sqrt C ≤ x C p * Real.sqrt C :=
    mul_le_mul_of_nonneg_right hx hsqrt.le
  have hsamples : 2 * (N : ℝ) + 1 ≤ (samples p : ℝ) := by
    calc
      2 * (N : ℝ) + 1 ≤ x₀ * K := hKx
      _ ≤ x₀ * Real.sqrt C := mul_le_mul_of_nonneg_left hKC hx₀.le
      _ ≤ x C p * Real.sqrt C := hxx
      _ = (samples p : ℝ) := x_mul_sqrt hCposNat p
  have hsamplesNat : 2 * N + 1 ≤ samples p := by exact_mod_cast hsamples
  dsimp [samples] at hsamplesNat
  omega

/-- For every real `R₀`, eventually `R₀ < sqrt C` in the natural budget.
The proof uses the explicit cutoff `K² + 1` for a natural `K ≥ R₀`. -/
lemma exists_sqrt_gt (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C → R₀ < Real.sqrt C := by
  obtain ⟨K, hK⟩ := exists_nat_ge R₀
  have hKpos : 0 < K := by
    by_contra h
    have hK0 : K = 0 := by omega
    subst K
    norm_num at hK
    linarith
  refine ⟨K ^ 2 + 1, by omega, ?_⟩
  intro C hC
  have hKC : K ^ 2 < C := by omega
  have hsquare : (K : ℝ) ^ 2 < (C : ℝ) := by exact_mod_cast hKC
  have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ (K : ℝ) ^ 2 by positivity) hsquare
  rw [Real.sqrt_sq (Nat.cast_nonneg K)] at h
  exact hK.trans_lt h

/-- Convert an eventual-in-degree estimate, uniform in every positive bit
length, into an estimate at every sufficiently large budget for plans whose
allocation is bounded below by `x₀`. -/
lemma eventuallyDegree_to_budget
    {Q : ℕ → ℕ → Prop} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hQ : ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → Q n B) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∀ p : Plan, allowed C p → x₀ ≤ x C p → Q p.n p.bits := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hQ
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_of_x_lower x₀ hx₀ N
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC p hp hx
  exact hN p.n (hcut C hC p hx) p.bits hp.1

/-- Optimal-plan specialization of `eventuallyDegree_to_budget`. -/
lemma eventuallyDegree_to_budget_optimal
    {s : ℝ} {Q : ℕ → ℕ → Prop} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hQ : ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → Q n B) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∀ p : Plan, optimal s C p → x₀ ≤ x C p → Q p.n p.bits := by
  obtain ⟨C₀, hC₀, h⟩ := eventuallyDegree_to_budget (Q := Q) hx₀ hQ
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC p hp hx
  exact h C hC p hp.1 hx

/-- Strengthen the test of a `near` statement pointwise without changing any
cutoff. -/
lemma near_mono {t : RT5.Candidate} {left : Bool}
    {test₁ test₂ : ℝ → ℝ → ℕ → Prop}
    (h : RT5.near t left test₁)
    (H : ∀ η s C, test₁ η s C → test₂ η s C) : RT5.near t left test₂ := by
  intro η hη
  obtain ⟨δ, hδ, h'⟩ := h η hη
  refine ⟨δ, hδ, ?_⟩
  intro s hs0 hs8 hside hdist
  obtain ⟨C₀, hC₀, hC⟩ := h' s hs0 hs8 hside hdist
  exact ⟨C₀, hC₀, fun C hCC => H η s C (hC C hCC)⟩

/-- Conjunction of two `near` estimates: minimum parameter delta and maximum
budget cutoff, with no uniformity in `s` added. -/
lemma near_and {t : RT5.Candidate} {left : Bool}
    {test₁ test₂ : ℝ → ℝ → ℕ → Prop}
    (h₁ : RT5.near t left test₁) (h₂ : RT5.near t left test₂) :
    RT5.near t left (fun η s C => test₁ η s C ∧ test₂ η s C) := by
  intro η hη
  obtain ⟨δ₁, hδ₁, h₁'⟩ := h₁ η hη
  obtain ⟨δ₂, hδ₂, h₂'⟩ := h₂ η hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro s hs0 hs8 hside hdist
  have hdist₁ : |s - t.s₀| < δ₁ := hdist.trans_le (min_le_left _ _)
  have hdist₂ : |s - t.s₀| < δ₂ := hdist.trans_le (min_le_right _ _)
  obtain ⟨C₁, hC₁, hC₁'⟩ := h₁' s hs0 hs8 hside hdist₁
  obtain ⟨C₂, hC₂, hC₂'⟩ := h₂' s hs0 hs8 hside hdist₂
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro C hC
  exact ⟨hC₁' C ((le_max_left _ _).trans hC),
    hC₂' C ((le_max_right _ _).trans hC)⟩

/-- A pointwise budget statement on a fixed ball gives `near`; importantly the
budget cutoff may still depend on `s`. -/
lemma near_of_pointwise_on_ball {t : RT5.Candidate} {left : Bool}
    {test : ℝ → ℝ → ℕ → Prop} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ∀ η : ℝ, 0 < η → ∀ s : ℝ, 0 < s → s < 1 / 8 →
      (if left then s < t.s₀ else t.s₀ < s) → |s - t.s₀| < δ₀ →
      ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C → test η s C) :
    RT5.near t left test := by
  intro η hη
  exact ⟨δ₀, hδ₀, h η hη⟩

/-- Convert a full-neighborhood eventual statement into `near`.  The one-sided
condition remains an explicit implication, so the same lemma serves both
boolean sides and does not require a punctured-neighborhood API. -/
lemma near_of_eventually_nhds {t : RT5.Candidate} {left : Bool}
    {test : ℝ → ℝ → ℕ → Prop}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ s : ℝ in 𝓝 t.s₀, 0 < s → s < 1 / 8 →
      (if left then s < t.s₀ else t.s₀ < s) →
      ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C → test η s C) :
    RT5.near t left test := by
  intro η hη
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (h η hη)
  refine ⟨δ, hδ, ?_⟩
  intro s hs0 hs8 hside hdist
  have hmem : s ∈ Metric.ball t.s₀ δ := by
    rwa [Metric.mem_ball, Real.dist_eq]
  exact hsub hmem hs0 hs8 hside

/-- Main uniformity interface: a local eventual-in-degree estimate and a local
positive lower allocation bound for optimal plans yield the exact `near`
statement at all sufficiently large budgets. -/
lemma near_optimal_of_eventuallyDegree_nhds
    {t : RT5.Candidate} {left : Bool} {Q : ℝ → ℝ → ℕ → ℕ → Prop} {x₀ : ℝ}
    (hx₀ : 0 < x₀)
    (hQ : ∀ η : ℝ, 0 < η → ∀ᶠ s : ℝ in 𝓝 t.s₀, 0 < s → s < 1 / 8 →
      (if left then s < t.s₀ else t.s₀ < s) →
      ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → Q η s n B)
    (hX : ∀ η : ℝ, 0 < η → ∀ᶠ s : ℝ in 𝓝 t.s₀, 0 < s → s < 1 / 8 →
      (if left then s < t.s₀ else t.s₀ < s) →
      ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
        ∀ p : Plan, optimal s C p → x₀ ≤ x C p) :
    RT5.near t left (fun η s C =>
      ∀ p : Plan, optimal s C p → Q η s p.n p.bits) := by
  apply near_of_eventually_nhds
  intro η hη
  filter_upwards [hQ η hη, hX η hη] with s hQs hXs
  intro hs0 hs8 hside
  have hQ' := hQs hs0 hs8 hside
  obtain ⟨CX, hCX, hX'⟩ := hXs hs0 hs8 hside
  obtain ⟨CQ, hCQ, hQ''⟩ :=
    eventuallyDegree_to_budget_optimal (s := s) (Q := Q η s) hx₀ hQ'
  refine ⟨max CX CQ, hCX.trans_le (le_max_left _ _), ?_⟩
  intro C hC p hp
  apply hQ'' C ((le_max_right _ _).trans hC) p hp
  exact hX' C ((le_max_left _ _).trans hC) p hp

end CD005NearUniformity

#print axioms CD005NearUniformity.exists_cutoff_of_x_lower
#print axioms CD005NearUniformity.exists_sqrt_gt
#print axioms CD005NearUniformity.eventuallyDegree_to_budget
#print axioms CD005NearUniformity.near_and
#print axioms CD005NearUniformity.near_of_eventually_nhds
#print axioms CD005NearUniformity.near_optimal_of_eventuallyDegree_nhds
