import WindowBootstrap
import UniformNSignsFinish
import OneSidedBranchSign
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope
open CD005Concrete

namespace CD005Concrete

/-! ### Elementary scalar and topological helpers -/

lemma radius_pos_of_allowed {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {C : ℕ} {p : Plan} (hp : allowed C p) : 0 < radius s p := by
  have hB : 1 ≤ p.bits := by have := hp.1; omega
  have hplan : Plan.mk p.n p.bits = p := by cases p; rfl
  have hAn : 0 < analyticE s p.n p.bits := analyticEPositive hs0 hs8 hB
  have hle : analyticE s p.n p.bits ≤ radius s p := by
    have h := analyticE_le_radius hs0 hs8 p.n p.bits hB
    rwa [hplan] at h
  exact lt_of_lt_of_le hAn hle

lemma branchPeak_lt_of_phi_lt {I₁ J₁ I₂ J₂ : ℝ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂)
    (h : J₁ / Real.sqrt I₁ < J₂ / Real.sqrt I₂) :
    branchPeak I₁ J₁ < branchPeak I₂ J₂ := by
  rw [branchPeak_eq_const_mul_phi hI₁, branchPeak_eq_const_mul_phi hI₂]
  exact mul_lt_mul_of_pos_left h (Real.sqrt_pos.mpr (by positivity))

lemma continuousOn_branchX_comp {I : ℝ → ℝ} {a b : ℝ}
    (hIcont : ContinuousOn I (Set.Icc a b))
    (hIpos : ∀ c ∈ Set.Icc a b, 0 < I c) :
    ContinuousOn (fun c => branchX (I c)) (Set.Icc a b) := by
  unfold branchX
  apply ContinuousOn.sqrt
  exact continuousOn_const.div hIcont (fun c hc => ne_of_gt (hIpos c hc))

lemma branchX_of_rho_eq {I x : ℝ} (hx : 0 < x) (hI : I = rhoOfX x) :
    branchX I = x := by
  unfold branchX
  rw [hI]
  unfold rhoOfX
  have hxne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hlogne : Real.log 2 ≠ 0 := CD005ScalarEnvelope.log_two_pos.ne'
  have hcancel : 2 * Real.log 2 / (2 * Real.log 2 / x ^ 2) = x ^ 2 := by
    field_simp [hxne, hlogne]
  rw [hcancel, Real.sqrt_sq hx.le]

/-- A continuous function on a closed interval that is strictly below `C` at
its left endpoint is strictly below `C` at some interior point. -/
lemma exists_interior_lt_of_continuousWithinAt_left
    {f : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt f (Set.Icc a b) a) (hlt : f a < C) :
    ∃ c, a < c ∧ c < b ∧ f c < C := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp hcont (C - f a) (by linarith)
  set ε : ℝ := min (δ / 2) ((b - a) / 2)
  have hεpos : 0 < ε := lt_min (by positivity) (by linarith)
  have hεb : ε < b - a := by
    have := min_le_right (δ / 2) ((b - a) / 2)
    dsimp [ε] at this ⊢
    linarith
  have hεδ : ε < δ := by
    have := min_le_left (δ / 2) ((b - a) / 2)
    dsimp [ε] at this ⊢
    linarith
  refine ⟨a + ε, by linarith, by linarith, ?_⟩
  have hmem : a + ε ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hdist : dist (a + ε) a < δ := by
    rw [Real.dist_eq]
    have : a + ε - a = ε := by ring
    rw [this, abs_of_pos hεpos]
    exact hεδ
  have hclose := hδ (x := a + ε) hmem hdist
  rw [Real.dist_eq] at hclose
  have h := (abs_lt.mp hclose).2
  linarith

/-- A continuous function on a closed interval that is strictly below `C` at
its right endpoint is strictly below `C` at some interior point. -/
lemma exists_interior_lt_of_continuousWithinAt_right
    {f : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt f (Set.Icc a b) b) (hlt : f b < C) :
    ∃ c, a < c ∧ c < b ∧ f c < C := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp hcont (C - f b) (by linarith)
  set ε : ℝ := min (δ / 2) ((b - a) / 2)
  have hεpos : 0 < ε := lt_min (by positivity) (by linarith)
  have hεb : ε < b - a := by
    have := min_le_right (δ / 2) ((b - a) / 2)
    dsimp [ε] at this ⊢
    linarith
  have hεδ : ε < δ := by
    have := min_le_left (δ / 2) ((b - a) / 2)
    dsimp [ε] at this ⊢
    linarith
  refine ⟨b - ε, by linarith, by linarith, ?_⟩
  have hmem : b - ε ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hdist : dist (b - ε) b < δ := by
    rw [Real.dist_eq]
    have : b - ε - b = -ε := by ring
    rw [this, abs_neg, abs_of_pos hεpos]
    exact hεδ
  have hclose := hδ (x := b - ε) hmem hdist
  rw [Real.dist_eq] at hclose
  have h := (abs_lt.mp hclose).2
  linarith

/-- A continuous function on a closed interval is within `ε` of its left
endpoint value at some interior point. -/
lemma exists_interior_abs_lt_of_continuousWithinAt_left
    {f : ℝ → ℝ} {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (hcont : ContinuousWithinAt f (Set.Icc a b) a) :
    ∃ c, a < c ∧ c < b ∧ |f c - f a| < ε := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp hcont ε hε
  set η : ℝ := min (δ / 2) ((b - a) / 2)
  have hηpos : 0 < η := lt_min (by positivity) (by linarith)
  have hηb : η < b - a := by
    have := min_le_right (δ / 2) ((b - a) / 2)
    dsimp [η] at this ⊢
    linarith
  have hηδ : η < δ := by
    have := min_le_left (δ / 2) ((b - a) / 2)
    dsimp [η] at this ⊢
    linarith
  refine ⟨a + η, by linarith, by linarith, ?_⟩
  have hmem : a + η ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hdist : dist (a + η) a < δ := by
    rw [Real.dist_eq]
    have : a + η - a = η := by ring
    rw [this, abs_of_pos hηpos]
    exact hηδ
  have hclose := hδ (x := a + η) hmem hdist
  rwa [Real.dist_eq] at hclose

/-- A continuous function on a closed interval is within `ε` of its right
endpoint value at some interior point. -/
lemma exists_interior_abs_lt_of_continuousWithinAt_right
    {f : ℝ → ℝ} {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (hcont : ContinuousWithinAt f (Set.Icc a b) b) :
    ∃ c, a < c ∧ c < b ∧ |f c - f b| < ε := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp hcont ε hε
  set η : ℝ := min (δ / 2) ((b - a) / 2)
  have hηpos : 0 < η := lt_min (by positivity) (by linarith)
  have hηb : η < b - a := by
    have := min_le_right (δ / 2) ((b - a) / 2)
    dsimp [η] at this ⊢
    linarith
  have hηδ : η < δ := by
    have := min_le_left (δ / 2) ((b - a) / 2)
    dsimp [η] at this ⊢
    linarith
  refine ⟨b - η, by linarith, by linarith, ?_⟩
  have hmem : b - η ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hdist : dist (b - η) b < δ := by
    rw [Real.dist_eq]
    have : b - η - b = -η := by ring
    rw [this, abs_neg, abs_of_pos hηpos]
    exact hηδ
  have hclose := hδ (x := b - η) hmem hdist
  rwa [Real.dist_eq] at hclose

end CD005Concrete

#print axioms CD005Concrete.radius_pos_of_allowed
#print axioms CD005Concrete.branchPeak_lt_of_phi_lt
#print axioms CD005Concrete.continuousOn_branchX_comp
#print axioms CD005Concrete.branchX_of_rho_eq
#print axioms CD005Concrete.exists_interior_lt_of_continuousWithinAt_left
#print axioms CD005Concrete.exists_interior_lt_of_continuousWithinAt_right
#print axioms CD005Concrete.exists_interior_abs_lt_of_continuousWithinAt_left
#print axioms CD005Concrete.exists_interior_abs_lt_of_continuousWithinAt_right
