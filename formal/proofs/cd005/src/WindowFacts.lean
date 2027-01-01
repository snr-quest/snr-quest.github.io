import UniformNSignsFinish
import WindowInterfaceAudit
set_option linter.all false

/-!
Round-5 m3 (d7): unconditional scalar branch facts and ratio-free crossing
extracts.  `branch_data_of_mem` removes the crossing/ratio hypotheses from
`window_root_branch_data`; `strictMax` wrappers expose the uniform-sign
monotonicity facts for any window point.
-/

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005WindowAudit
open CD005Scalar

/-- Branch positivity and order at every `s` in the window, with no crossing
or ratio hypothesis. -/
theorem branch_data_of_mem {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    0 < Is (branchStar s) s ∧
    0 < Js (branchStar s) s ∧
    Js (branchStar s) s ≤ Is (branchStar s) s ∧
    0 < Is (c0Fun s) s ∧
    0 < Js (c0Fun s) s ∧
    Js (c0Fun s) s = Is (c0Fun s) s := by
  have hdom := branch_order hs
  obtain ⟨hAstar, hstarMin, hmin0⟩ := hdom
  have hsopen := window_mem_open hs
  have hR : 1 < Rbar s := one_lt_Rbar hsopen.1 hsopen.2
  have hstar_neg : branchStar s < -1 := by
    have hmem := (branchStar_spec hs).1
    have hub : ratio (-566) 10 = ((-566 : Int) : ℝ) / 10 := rfl
    rw [hub] at hmem
    norm_num at hmem
    linarith [hmem.2]
  have hc0_neg : c0Fun s < -1 := (c0Fun_spec hs).2.1
  have hc0_lo : Abar s < c0Fun s := (c0Fun_spec hs).1
  have hIstar : 0 < Is (branchStar s) s := Is_pos hAstar hstar_neg
  have hJstar : 0 < Js (branchStar s) s := Js_pos hAstar hstar_neg hR
  have hIzero : 0 < Is (c0Fun s) s := Is_pos hc0_lo hc0_neg
  have hJ0 : 0 < Js (c0Fun s) s := Js_pos hc0_lo hc0_neg hR
  have hstarc0 : branchStar s < c0Fun s := lt_trans hstarMin hmin0
  have hP := Pval_strictAnti s hs hAstar hc0_neg hstarc0
  have hPc0 : Pval (c0Fun s) s = 0 := (c0Fun_spec hs).2.2
  have hPstar : 0 < Pval (branchStar s) s := by
    unfold Pval at hP hPc0 ⊢
    linarith
  have hJle : Js (branchStar s) s ≤ Is (branchStar s) s := by
    unfold Pval at hPstar
    linarith
  have hJeq : Js (c0Fun s) s = Is (c0Fun s) s := by
    unfold Pval at hPc0
    linarith
  exact ⟨hIstar, hJstar, hJle, hIzero, hJ0, hJeq⟩

/-- Ratio-free branch-data bundle at a crossing root. -/
theorem branch_data_of_root {s0 : ℝ} (hs0 : s0 ∈ Set.Icc sLo sHi) :
    0 < Is (branchStar s0) s0 ∧
    0 < Js (branchStar s0) s0 ∧
    Js (branchStar s0) s0 ≤ Is (branchStar s0) s0 ∧
    0 < Is (c0Fun s0) s0 ∧
    0 < Js (c0Fun s0) s0 ∧
    Js (c0Fun s0) s0 = Is (c0Fun s0) s0 :=
  branch_data_of_mem hs0

/-- On the `H > 0` side, `branchStar` is the strict maximizer on the whole
admissible interval. -/
theorem strictMax_branchStar_uniform {s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hH : 0 < HOf Is Js branchStar c0Fun s) :
    ∀ c ∈ Set.Icc (Abar s) (c0Fun s), c ≠ branchStar s →
      PhiOf Is Js c s < PhiOf Is Js (branchStar s) s :=
  strictMax_branchStar_of_Hpos uniformNSigns hs hH

/-- On the `H < 0` side, `c0Fun` is the strict maximizer on the whole
admissible interval. -/
theorem strictMax_c0Fun_uniform {s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hH : HOf Is Js branchStar c0Fun s < 0) :
    ∀ c ∈ Set.Icc (Abar s) (c0Fun s), c ≠ c0Fun s →
      PhiOf Is Js c s < PhiOf Is Js (c0Fun s) s :=
  strictMax_c0_of_Hneg uniformNSigns hs hH

/-- Cross-root data extracted from `ObligationCrossing` (with `uniformNSigns`
available for the strict-max side facts). -/
theorem crossing_root_data (hcross : ObligationCrossing branchStar c0Fun) :
    ∃ s0 : ℝ, sLo < s0 ∧ s0 < sHi ∧
      HOf Is Js branchStar c0Fun s0 = 0 ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ t : ℝ, sLo ≤ t → t < s0 → s0 - δ < t →
          0 < HOf Is Js branchStar c0Fun t) ∧
        (∀ t : ℝ, s0 < t → t ≤ sHi → t < s0 + δ →
          HOf Is Js branchStar c0Fun t < 0) := by
  obtain ⟨s0, hlo, hhi, hroot, δ, hδ, hl, hr⟩ := hcross
  exact ⟨s0, hlo, hhi, hroot, δ, hδ, hl, hr⟩


/-- Ratio-free window main theorem for the concrete branches
`branchStar/c0Fun`: from `ObligationCrossing` and `uniformNSigns` alone we get
the crossing root, strict maximization on both sides, positive `branchX`
values at the root, and one-sided convergence of the allocations.  No
`ObligationRatio` input is used. -/
theorem branchStar_c0Fun_main_of_crossing
    (hcross : ObligationCrossing branchStar c0Fun) :
    ∃ s0 : ℝ, sLo < s0 ∧ s0 < sHi ∧
      HOf Is Js branchStar c0Fun s0 = 0 ∧
      (∀ s ∈ Set.Icc sLo sHi, 0 < HOf Is Js branchStar c0Fun s →
        ∀ c ∈ Set.Icc (Abar s) (c0Fun s), c ≠ branchStar s →
          PhiOf Is Js c s < PhiOf Is Js (branchStar s) s) ∧
      (∀ s ∈ Set.Icc sLo sHi, HOf Is Js branchStar c0Fun s < 0 →
        ∀ c ∈ Set.Icc (Abar s) (c0Fun s), c ≠ c0Fun s →
          PhiOf Is Js c s < PhiOf Is Js (c0Fun s) s) ∧
      0 < branchX (Is (branchStar s0) s0) ∧
      0 < branchX (Is (c0Fun s0) s0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ s : ℝ, s ∈ Set.Icc sLo sHi → 0 < |s - s0| → |s - s0| < δ →
          ((s < s0 → 0 < HOf Is Js branchStar c0Fun s ∧
              |branchX (Is (branchStar s) s) -
                branchX (Is (branchStar s0) s0)| < ε) ∧
            (s0 < s → HOf Is Js branchStar c0Fun s < 0 ∧
              |branchX (Is (c0Fun s) s) -
                branchX (Is (c0Fun s0) s0)| < ε))) := by
  obtain ⟨s0, hs0lo, hs0hi, hHs0, δ₀, hδ₀pos, hleft, hright⟩ := hcross
  have hs0mem : s0 ∈ Set.Icc sLo sHi := ⟨hs0lo.le, hs0hi.le⟩
  have hmaxs : ∀ s ∈ Set.Icc sLo sHi, 0 < HOf Is Js branchStar c0Fun s →
      ∀ c ∈ Set.Icc (Abar s) (c0Fun s), c ≠ branchStar s →
        PhiOf Is Js c s < PhiOf Is Js (branchStar s) s :=
    fun s hs hH => strictMax_branchStar_of_Hpos uniformNSigns hs hH
  have hmax0 : ∀ s ∈ Set.Icc sLo sHi, HOf Is Js branchStar c0Fun s < 0 →
      ∀ c ∈ Set.Icc (Abar s) (c0Fun s), c ≠ c0Fun s →
        PhiOf Is Js c s < PhiOf Is Js (c0Fun s) s :=
    fun s hs hH => strictMax_c0_of_Hneg uniformNSigns hs hH
  have hdata := branch_data_of_mem hs0mem
  have hI1pos : 0 < Is (branchStar s0) s0 := hdata.1
  have hI0pos : 0 < Is (c0Fun s0) s0 := hdata.2.2.2.1
  have hX1 : 0 < branchX (Is (branchStar s0) s0) := branchX_pos hI1pos
  have hX0 : 0 < branchX (Is (c0Fun s0) s0) := branchX_pos hI0pos
  obtain ⟨hcont_star, hcont_0⟩ := obligationContinuity_branchStar
  have hstarCoe : ContinuousAt (fun s => Is (branchStar s) s) s0 :=
    hcont_star.continuousAt (Icc_mem_nhds hs0lo hs0hi)
  have hzeroCoe : ContinuousAt (fun s => Is (c0Fun s) s) s0 :=
    hcont_0.continuousAt (Icc_mem_nhds hs0lo hs0hi)
  have hXstarCoe : ContinuousAt (fun s => branchX (Is (branchStar s) s)) s0 := by
    have hb : ContinuousAt branchX (Is (branchStar s0) s0) := by
      unfold branchX
      exact ContinuousAt.sqrt (continuousAt_const.div continuousAt_id hI1pos.ne')
    exact ContinuousAt.comp (f := fun s => Is (branchStar s) s) (g := branchX) hb hstarCoe
  have hXzeroCoe : ContinuousAt (fun s => branchX (Is (c0Fun s) s)) s0 := by
    have hb : ContinuousAt branchX (Is (c0Fun s0) s0) := by
      unfold branchX
      exact ContinuousAt.sqrt (continuousAt_const.div continuousAt_id hI0pos.ne')
    exact ContinuousAt.comp (f := fun s => Is (c0Fun s) s) (g := branchX) hb hzeroCoe
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, s ∈ Set.Icc sLo sHi → 0 < |s - s0| → |s - s0| < δ →
        ((s < s0 → 0 < HOf Is Js branchStar c0Fun s ∧
            |branchX (Is (branchStar s) s) -
              branchX (Is (branchStar s0) s0)| < ε) ∧
          (s0 < s → HOf Is Js branchStar c0Fun s < 0 ∧
            |branchX (Is (c0Fun s) s) -
              branchX (Is (c0Fun s0) s0)| < ε)) := by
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
      have h' : dist (branchX (Is (branchStar s) s))
          (branchX (Is (branchStar s0) s0)) < ε :=
        hδ₁prop (by rw [Real.dist_eq]; exact hd1)
      rwa [Real.dist_eq] at h'
    · intro hss
      refine ⟨hright s hss hs.2 (by linarith [abs_sub_lt_iff.mp hd0]), ?_⟩
      have h' : dist (branchX (Is (c0Fun s) s))
          (branchX (Is (c0Fun s0) s0)) < ε :=
        hδ₂prop (by rw [Real.dist_eq]; exact hd2)
      rwa [Real.dist_eq] at h'
  exact ⟨s0, hs0lo, hs0hi, hHs0, hmaxs, hmax0, hX1, hX0, hconv⟩

end CD005WindowAudit

#print axioms CD005WindowAudit.branch_data_of_mem
#print axioms CD005WindowAudit.branch_data_of_root
#print axioms CD005WindowAudit.strictMax_branchStar_uniform
#print axioms CD005WindowAudit.strictMax_c0Fun_uniform
#print axioms CD005WindowAudit.crossing_root_data
#print axioms CD005WindowAudit.branchStar_c0Fun_main_of_crossing
