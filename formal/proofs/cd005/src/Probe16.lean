import RemainingInterface
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope CD005Condenser

namespace CD005Envelope

/-- Quantitative lower bound on `analyticE` extracted from the unconditional
dichotomy.  For each coefficient vector at least one of the two transported
inequalities holds; the infimum therefore dominates the smaller of the two
explicit lower bounds. -/
theorem analyticE_ge_min_of_dichotomy
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {c : ℝ} (hAc : A s < c) (hc1 : c < -1)
    {δ : ℝ} (hδ : 0 < δ)
    (hδI : δ < Iint (A s) c - Jint (A s) (R s) c) :
    ∃ C1 C2 C3 C4 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (B : ℕ), 1 ≤ B →
        min
          ((Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) -
              C2 * ((n : ℝ) + 2) *
                ((308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
                  (3072 / zScale s) *
                    ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
                      (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))))) /
            (C1 * ((n : ℝ) + 2)))
          ((epsBE B * gainNorm s / C3) *
            (Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
              C3 - C4 * ((n : ℝ) + 1)))
          ≤ analyticE s n B := by
  obtain ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hfam⟩ :=
    analyticE_dichotomy_unconditional hs0 hs8 hAc hc1 hδ hδI
  refine ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, ?_⟩
  filter_upwards [hfam] with n hn B hB
  apply le_analyticE
  intro coef
  have hA := analyticE_le_dualE s n B coef
  have hm_pos : 0 < ((n : ℝ) + 2) := by positivity
  have hC1m_pos : 0 < C1 * ((n : ℝ) + 2) := mul_pos hC1 hm_pos
  set epsr : ℝ := (308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
      (3072 / zScale s) *
        ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
          (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))) with hepsr
  have hlam : 0 < epsBE B * gainNorm s :=
    mul_pos (epsBE_pos hB) (gainNorm_pos hs0 hs8)
  rcases hn B hB with hcase1 | hcase2
  · -- first transported inequality gives analyticE >= (exp1 - C2 m epsr)/(C1 m)
    have hL1 : (Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) -
          C2 * ((n : ℝ) + 2) * epsr) / (C1 * ((n : ℝ) + 2)) ≤ analyticE s n B := by
      rw [div_le_iff₀ hC1m_pos]
      have h := hcase1
      rw [hepsr] at h
      nlinarith [mul_pos hC1m_pos hm_pos]
    have hmin : min
        ((Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) -
            C2 * ((n : ℝ) + 2) *
              ((308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
                (3072 / zScale s) *
                  ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
                    (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))))) /
          (C1 * ((n : ℝ) + 2)))
        ((epsBE B * gainNorm s / C3) *
          (Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
            C3 - C4 * ((n : ℝ) + 1))) ≤ analyticE s n B :=
      le_trans (min_le_left _ _) hL1
    exact le_trans hmin hA
  · -- second transported inequality gives analyticE >= (lam/C3)*(exp2-C3-C4(n+1))
    have hL2 : (epsBE B * gainNorm s / C3) *
        (Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
          C3 - C4 * ((n : ℝ) + 1)) ≤ analyticE s n B := by
      have hmul : C3 * (1 + analyticE s n B / (epsBE B * gainNorm s)) + C4 * ((n : ℝ) + 1) =
          (C3 / (epsBE B * gainNorm s)) * analyticE s n B +
            (C3 + C4 * ((n : ℝ) + 1)) := by
        field_simp [hlam.ne']
        ring
      have hineq : Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
          C3 - C4 * ((n : ℝ) + 1) ≤
          (C3 / (epsBE B * gainNorm s)) * analyticE s n B := by
        rw [hmul] at hcase2
        linarith
      have hnonneg : 0 ≤ epsBE B * gainNorm s / C3 := by positivity
      calc (epsBE B * gainNorm s / C3) *
            (Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
              C3 - C4 * ((n : ℝ) + 1))
          ≤ (epsBE B * gainNorm s / C3) *
              ((C3 / (epsBE B * gainNorm s)) * analyticE s n B) :=
            mul_le_mul_of_nonneg_left hineq hnonneg
        _ = analyticE s n B := by
            field_simp [hlam.ne', hC3.ne']
            rw [mul_div_cancel_left₀ _ hlam.ne']
    have hmin : min
        ((Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) -
            C2 * ((n : ℝ) + 2) *
              ((308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
                (3072 / zScale s) *
                  ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
                    (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))))) /
          (C1 * ((n : ℝ) + 2)))
        ((epsBE B * gainNorm s / C3) *
          (Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
            C3 - C4 * ((n : ℝ) + 1))) ≤ analyticE s n B :=
      le_trans (min_le_right _ _) hL2
    exact le_trans hmin hA

/-- `GlobalLowerModel` follows from the sole remaining analytic scalar
interface `BranchLowerFromAnalyticE`; the bridge `AnalyticEToRadius` and
positivity `AnalyticEPositive` are now unconditional theorems. -/
theorem globalLowerModel_of_branchLower
    {t : RT5.Candidate} {left : Bool} {I J : ℝ}
    (hE : BranchLowerFromAnalyticE t left I J) :
    CD005Scalar.GlobalLowerModel t left I J :=
  globalLowerModel_of_analyticE hE analyticEToRadius analyticEPositive_holds

end CD005Envelope

namespace CD005Scalar

/-- Exact upper-competitor interface in `analyticE` language: for every
`eta > 0`, near the threshold and for all large budgets there is an allowed
plan and a coefficient vector whose transported dual objective is at most
`exp(-sqrt C (branchPeak I J - eta) + eta sqrt C)`. -/
def BranchPeakCompetitor (t : RT5.Candidate) (left : Bool) (I J : ℝ) : Prop :=
  RT5.near t left (fun η s C =>
    ∃ (n B : ℕ) (coef : Fin (n + 1) → ℝ),
      allowed C (Plan.mk n B) ∧ 1 ≤ B ∧
        CD005Envelope.dualE s B coef ≤
          Real.exp (-Real.sqrt C * (branchPeak I J - η) + η * Real.sqrt C))

/-- Converting an `analyticE` competitor bound into the m5 `GlobalUpperModel`
uses the now-proved `radius ≤ analyticE` (minimax upper bridge) and positivity
of `analyticE`. -/
theorem globalUpperModel_of_branchPeakCompetitor
    {t : RT5.Candidate} {left : Bool} {I J : ℝ}
    (hC : BranchPeakCompetitor t left I J) :
    GlobalUpperModel t left I J := by
  intro η hη
  obtain ⟨δ, hδ, hC'⟩ := hC η hη
  refine ⟨δ, hδ, ?_⟩
  intro s hs0 hs8 hside hdist
  obtain ⟨C0, hC0, hCC⟩ := hC' s hs0 hs8 hside hdist
  refine ⟨C0, hC0, ?_⟩
  intro C hC
  obtain ⟨n, B, coef, hallow, hB, hdual⟩ := hCC C hC
  have hB0 : 0 < B := by omega
  have hallow' : 0 < (Plan.mk n B).bits := hB0
  have hAn_pos : 0 < CD005Envelope.analyticE s n B :=
    CD005Envelope.analyticEPositive hs0 hs8 hB
  have hrad_pos : 0 < radius s (Plan.mk n B) := by
    have h := CD005Envelope.analyticE_le_radius hs0 hs8 n B hB
    exact lt_of_lt_of_le hAn_pos h
  have hrad_le : radius s (Plan.mk n B) ≤ CD005Envelope.analyticE s n B := by
    have h := CD005Envelope.radius_le_analyticE hs0 hs8 (n := n) (B := B) hB
    exact h
  have hAn_le_dual : CD005Envelope.analyticE s n B ≤ CD005Envelope.dualE s B coef :=
    CD005Envelope.analyticE_le_dualE s n B coef
  refine ⟨Plan.mk n B, hallow, hrad_pos, ?_⟩
  have hlog_le : Real.log (radius s (Plan.mk n B)) ≤ Real.log (CD005Envelope.dualE s B coef) := by
    apply Real.log_le_log hrad_pos
    exact hrad_le.trans hAn_le_dual
  have hdual_pos : 0 < CD005Envelope.dualE s B coef := lt_of_lt_of_le hAn_pos hAn_le_dual
  have hlog_dual_le : Real.log (CD005Envelope.dualE s B coef) ≤
      -Real.sqrt C * (branchPeak I J - η) + η * Real.sqrt C := by
    have h := Real.log_le_log hdual_pos hdual
    rwa [Real.log_exp] at h
  exact hlog_le.trans hlog_dual_le

/-- Assembly of the two analytic halves from the exact remaining interfaces. -/
theorem globalLogModel_of_branchLower_competitor
    {t : RT5.Candidate} {left : Bool} {I J : ℝ}
    (hL : CD005Envelope.BranchLowerFromAnalyticE t left I J)
    (hU : BranchPeakCompetitor t left I J) :
    GlobalLogModel t left I J :=
  globalLogModel_of_globalUpperModel_globalLowerModel
    (globalUpperModel_of_branchPeakCompetitor hU)
    (CD005Envelope.globalLowerModel_of_branchLower hL)

/-- `Switch`/`Localize` from the two exact analytic interfaces for both
branches. -/
theorem switch_localize_of_branchLower_competitor
    {t : RT5.Candidate} {Ia Ja Ib Jb : ℝ} (ht : RT5.valid t)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hγa : 0 ≤ Ia - Ja)
    (hIb : 0 < Ib) (hJb : 0 < Jb) (hγb : 0 ≤ Ib - Jb)
    (hXa : branchX Ia = t.a) (hXb : branchX Ib = t.b)
    (hUa : BranchPeakCompetitor t true Ia Ja)
    (hLa : CD005Envelope.BranchLowerFromAnalyticE t true Ia Ja)
    (hUb : BranchPeakCompetitor t false Ib Jb)
    (hLb : CD005Envelope.BranchLowerFromAnalyticE t false Ib Jb) :
    RT5.Switch t ∧ RT5.Localize t :=
  switch_localize_of_globalUpperLowerModels ht hIa hJa hγa hIb hJb hγb hXa hXb
    (globalUpperModel_of_branchPeakCompetitor hUa)
    (CD005Envelope.globalLowerModel_of_branchLower hLa)
    (globalUpperModel_of_branchPeakCompetitor hUb)
    (CD005Envelope.globalLowerModel_of_branchLower hLb)

end CD005Scalar
