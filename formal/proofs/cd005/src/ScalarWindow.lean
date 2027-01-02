import ScalarArith
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Scalar

/-- Branch rate `Phi = J / sqrt I` for abstract period functions `I J`. -/
def PhiOf (I J : ℝ → ℝ → ℝ) (c s : ℝ) : ℝ := J c s / Real.sqrt (I c s)

/-- Difference of the two candidate branch rates. -/
def HOf (I J : ℝ → ℝ → ℝ) (cstar c0 : ℝ → ℝ) (s : ℝ) : ℝ :=
  PhiOf I J (cstar s) s - PhiOf I J (c0 s) s

/-- Abstract scalar window certificate: the three critical branches
`cstar < cmin < c0` of the `c ↦ Phi c s` profile, strict monotonicity on the
three subintervals, a sign-changing root of the peak difference, the `I`
enclosures at every root, and continuity of the two `I` allocations. -/
structure WindowData (I J : ℝ → ℝ → ℝ) (cstar cmin c0 : ℝ → ℝ) : Prop where
  hdom : ∀ s ∈ Set.Icc sLo sHi, Abar s < cstar s ∧ cstar s < cmin s ∧ cmin s < c0 s
  hup1 : ∀ s ∈ Set.Icc sLo sHi, ∀ a b : ℝ, Abar s ≤ a → a < b → b ≤ cstar s →
    PhiOf I J a s < PhiOf I J b s
  hdown : ∀ s ∈ Set.Icc sLo sHi, ∀ a b : ℝ, cstar s ≤ a → a < b → b ≤ cmin s →
    PhiOf I J b s < PhiOf I J a s
  hup2 : ∀ s ∈ Set.Icc sLo sHi, ∀ a b : ℝ, cmin s ≤ a → a < b → b ≤ c0 s →
    PhiOf I J a s < PhiOf I J b s
  hcross : ∃ s0 : ℝ, sLo < s0 ∧ s0 < sHi ∧ HOf I J cstar c0 s0 = 0 ∧
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t : ℝ, sLo ≤ t → t < s0 → s0 - δ < t → 0 < HOf I J cstar c0 t) ∧
      (∀ t : ℝ, s0 < t → t ≤ sHi → t < s0 + δ → HOf I J cstar c0 t < 0)
  hratio : ∀ s ∈ Set.Icc sLo sHi, HOf I J cstar c0 s = 0 →
    ((44827056174 : ℝ) / 10000000000 ≤ I (cstar s) s ∧
      I (cstar s) s ≤ (45613667381 : ℝ) / 10000000000 ∧
      (5094014022 : ℝ) / 10000000000 ≤ I (c0 s) s ∧
      I (c0 s) s ≤ (5156705660 : ℝ) / 10000000000)
  hcont_star : ContinuousOn (fun s => I (cstar s) s) (Set.Icc sLo sHi)
  hcont_0 : ContinuousOn (fun s => I (c0 s) s) (Set.Icc sLo sHi)

/-- The main scalar window theorem: the certified branch structure gives a
transition point `s0`, strict unique maximization by the correct branch on
each side, and the allocation ratio in `(29/10, 31/10)`. -/
theorem window_main (I J : ℝ → ℝ → ℝ) (cstar cmin c0 : ℝ → ℝ)
    (h : WindowData I J cstar cmin c0) :
    ∃ s0 : ℝ, sLo < s0 ∧ s0 < sHi ∧ HOf I J cstar c0 s0 = 0 ∧
      (∀ s ∈ Set.Icc sLo sHi, 0 < HOf I J cstar c0 s →
        ∀ c ∈ Set.Icc (Abar s) (c0 s), c ≠ cstar s →
          PhiOf I J c s < PhiOf I J (cstar s) s) ∧
      (∀ s ∈ Set.Icc sLo sHi, HOf I J cstar c0 s < 0 →
        ∀ c ∈ Set.Icc (Abar s) (c0 s), c ≠ c0 s →
          PhiOf I J c s < PhiOf I J (c0 s) s) ∧
      0 < branchX (I (cstar s0) s0) ∧ 0 < branchX (I (c0 s0) s0) ∧
      ((29 : ℝ) / 10 < branchX (I (c0 s0) s0) / branchX (I (cstar s0) s0) ∧
        branchX (I (c0 s0) s0) / branchX (I (cstar s0) s0) < (31 : ℝ) / 10) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ s : ℝ, s ∈ Set.Icc sLo sHi → 0 < |s - s0| → |s - s0| < δ →
          ((s < s0 → 0 < HOf I J cstar c0 s ∧
              |branchX (I (cstar s) s) - branchX (I (cstar s0) s0)| < ε) ∧
            (s0 < s → HOf I J cstar c0 s < 0 ∧
              |branchX (I (c0 s) s) - branchX (I (c0 s0) s0)| < ε))) := by
  obtain ⟨s0, hs0lo, hs0hi, hHs0, δ₀, hδ₀pos, hleft, hright⟩ := h.hcross
  have hs0mem : s0 ∈ Set.Icc sLo sHi := ⟨hs0lo.le, hs0hi.le⟩
  -- strict maximization on the right side of the crossing (H < 0: c0 wins)
  have hmax0 : ∀ s ∈ Set.Icc sLo sHi, HOf I J cstar c0 s < 0 →
      ∀ c ∈ Set.Icc (Abar s) (c0 s), c ≠ c0 s →
        PhiOf I J c s < PhiOf I J (c0 s) s := by
    intro s hs hH c hc hne
    unfold HOf at hH
    obtain ⟨hA, hcs, hcm⟩ := h.hdom s hs
    have hlt := lt_trichotomy c (cstar s)
    rcases hlt with hc' | hc' | hc'
    · have h1 : c < cstar s := hc'
      have h2 : PhiOf I J c s < PhiOf I J (cstar s) s := h.hup1 s hs c (cstar s) hc.1 h1 le_rfl
      have h3 : PhiOf I J (cstar s) s < PhiOf I J (c0 s) s := by
        have := hH
        linarith
      exact lt_trans h2 h3
    · rw [hc']; linarith
    · have h1 : cstar s < c := hc'
      by_cases hcle : c ≤ cmin s
      · have h2 : PhiOf I J c s < PhiOf I J (cstar s) s := h.hdown s hs (cstar s) c le_rfl h1 hcle
        have h3 : PhiOf I J (cstar s) s < PhiOf I J (c0 s) s := by linarith
        exact lt_trans h2 h3
      · have hcmin : cmin s < c := lt_of_not_ge hcle
        have h3 : PhiOf I J c s < PhiOf I J (c0 s) s := by
          rcases lt_or_eq_of_le hc.2 with hclt | hceq
          · exact h.hup2 s hs c (c0 s) hcmin.le hclt le_rfl
          · exact absurd hceq hne
        exact h3
  -- strict maximization on the left side of the crossing (H > 0: cstar wins)
  have hmaxs : ∀ s ∈ Set.Icc sLo sHi, 0 < HOf I J cstar c0 s →
      ∀ c ∈ Set.Icc (Abar s) (c0 s), c ≠ cstar s →
        PhiOf I J c s < PhiOf I J (cstar s) s := by
    intro s hs hH c hc hne
    unfold HOf at hH
    obtain ⟨hA, hcs, hcm⟩ := h.hdom s hs
    have hlt := lt_trichotomy c (cstar s)
    rcases hlt with hc' | hc' | hc'
    · exact h.hup1 s hs c (cstar s) hc.1 hc' le_rfl
    · exact absurd hc' hne
    · have h1 : cstar s < c := hc'
      by_cases hcle : c ≤ cmin s
      · exact h.hdown s hs (cstar s) c le_rfl h1 hcle
      · have hcmin : cmin s < c := lt_of_not_ge hcle
        have h2 : PhiOf I J c s ≤ PhiOf I J (c0 s) s := by
          rcases lt_or_eq_of_le hc.2 with hclt | hceq
          · exact (h.hup2 s hs c (c0 s) hcmin.le hclt le_rfl).le
          · exact le_of_eq (by rw [hceq])
        have h3 : PhiOf I J (c0 s) s < PhiOf I J (cstar s) s := by linarith
        linarith
  -- numerical data at the crossing
  have hnum := h.hratio s0 hs0mem hHs0
  obtain ⟨hl1, hu1, hl0, hu0⟩ := hnum
  have hI1pos : 0 < I (cstar s0) s0 := by linarith
  have hI0pos : 0 < I (c0 s0) s0 := by linarith
  have hX1 : 0 < branchX (I (cstar s0) s0) := branchX_pos hI1pos
  have hX0 : 0 < branchX (I (c0 s0) s0) := branchX_pos hI0pos
  have hratioeq : branchX (I (c0 s0) s0) / branchX (I (cstar s0) s0) =
      Real.sqrt (I (cstar s0) s0 / I (c0 s0) s0) := by
    rw [branchX_div_branchX hI0pos hI1pos]
  have hrw := sqrt_ratio_window hl1 hu1 hl0 hu0
  -- one-sided convergence of the allocations via continuity at s0
  have hstarCoe : ContinuousAt (fun s => I (cstar s) s) s0 :=
    h.hcont_star.continuousAt (Icc_mem_nhds hs0lo hs0hi)
  have hzeroCoe : ContinuousAt (fun s => I (c0 s) s) s0 :=
    h.hcont_0.continuousAt (Icc_mem_nhds hs0lo hs0hi)
  have hXstarCoe : ContinuousAt (fun s => branchX (I (cstar s) s)) s0 := by
    have hb : ContinuousAt branchX (I (cstar s0) s0) := by
      unfold branchX
      exact ContinuousAt.sqrt (continuousAt_const.div continuousAt_id hI1pos.ne')
    exact ContinuousAt.comp (f := fun s => I (cstar s) s) (g := branchX) hb hstarCoe
  have hXzeroCoe : ContinuousAt (fun s => branchX (I (c0 s) s)) s0 := by
    have hb : ContinuousAt branchX (I (c0 s0) s0) := by
      unfold branchX
      exact ContinuousAt.sqrt (continuousAt_const.div continuousAt_id hI0pos.ne')
    exact ContinuousAt.comp (f := fun s => I (c0 s) s) (g := branchX) hb hzeroCoe
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, s ∈ Set.Icc sLo sHi → 0 < |s - s0| → |s - s0| < δ →
        ((s < s0 → 0 < HOf I J cstar c0 s ∧
            |branchX (I (cstar s) s) - branchX (I (cstar s0) s0)| < ε) ∧
          (s0 < s → HOf I J cstar c0 s < 0 ∧
            |branchX (I (c0 s) s) - branchX (I (c0 s0) s0)| < ε)) := by
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁prop⟩ := (Metric.continuousAt_iff.mp hXstarCoe) ε hε
    obtain ⟨δ₂, hδ₂, hδ₂prop⟩ := (Metric.continuousAt_iff.mp hXzeroCoe) ε hε
    refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀pos (lt_min hδ₁ hδ₂), ?_⟩
    intro s hs hne hlt
    have hd0 : |s - s0| < δ₀ := lt_of_lt_of_le hlt (min_le_left _ _)
    have hd1 : |s - s0| < δ₁ :=
      lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hd2 : |s - s0| < δ₂ :=
      lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))
    constructor
    · intro hss
      refine ⟨hleft s hs.1 hss (by linarith [abs_sub_lt_iff.mp hd0]), ?_⟩
      have h' : dist (branchX (I (cstar s) s)) (branchX (I (cstar s0) s0)) < ε :=
        hδ₁prop (by rw [Real.dist_eq]; exact hd1)
      rwa [Real.dist_eq] at h'
    · intro hss
      refine ⟨hright s hss hs.2 (by linarith [abs_sub_lt_iff.mp hd0]), ?_⟩
      have h' : dist (branchX (I (c0 s) s)) (branchX (I (c0 s0) s0)) < ε :=
        hδ₂prop (by rw [Real.dist_eq]; exact hd2)
      rwa [Real.dist_eq] at h'
  refine ⟨s0, hs0lo, hs0hi, hHs0, hmaxs, hmax0, hX1, hX0, ?_, hconv⟩
  rw [hratioeq]
  exact hrw

end CD005Scalar
