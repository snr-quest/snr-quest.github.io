import WindowWeakPiece
import UpperPlan
import UpperLogBound
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope
open CD005Concrete

namespace CD005Concrete

/-! ### Small analytic helpers -/

lemma log_analyticE_eq_log_radius {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {C : ℕ} {p : Plan} (hp : allowed C p) :
    Real.log (analyticE s p.n p.bits) = Real.log (radius s p) := by
  have hB : 1 ≤ p.bits := by have := hp.1; omega
  have hplan : Plan.mk p.n p.bits = p := by cases p; rfl
  have hle1 : analyticE s p.n p.bits ≤ radius s p := by
    have h := analyticE_le_radius hs0 hs8 p.n p.bits hB
    rwa [hplan] at h
  have hle2 : radius s p ≤ analyticE s p.n p.bits := by
    have h := radius_le_analyticE hs0 hs8 (n := p.n) (B := p.bits) hB
    rwa [hplan] at h
  rw [le_antisymm hle1 hle2]

/-- Pointwise fixed-condenser upper competitor in radius form. -/
lemma exists_dual_plan_near_peak
    {s c I J ζ : ℝ} (hsW : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi)
    (hAc : CD005Scalar.Abar s < c) (hc1 : c < -1)
    (hI : I = CD005Scalar.Is c s) (hJ : J = CD005Scalar.Js c s)
    (hIJ : CD005Scalar.Js c s ≤ CD005Scalar.Is c s)
    (hIpos : 0 < I) (hJpos : 0 < J) (hJlog : J < Real.log 6)
    (hζ : 0 < ζ) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∃ v : Plan, allowed C v ∧ 0 < radius s v ∧
        Real.log (radius s v) ≤
          -Real.sqrt (C : ℝ) * (branchPeak I J - ζ) + ζ * Real.sqrt (C : ℝ) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [CD005Scalar.sLo]) hsW.1
  have hs8 : s < 1 / 8 := by
    have h := hsW.2; norm_num [CD005Scalar.sHi] at h; linarith
  have hA : CD005Envelope.A s < c := by
    rwa [← CD005Concrete.Abar_eq_A s]
  have hR2 : (2 : ℝ) ≤ CD005Envelope.R s := by
    have h := CD005Scalar.Rbar_window_lower hsW
    rw [CD005Concrete.Rbar_eq_R s] at h
    exact h.le
  have hM : CD005Condenser.condenserMass (CD005Envelope.A s) c = 1 :=
    CD005Cauchy.condenserMass_eq_one hA hc1
  have hIJ' : CD005Condenser.Jint (CD005Envelope.A s) (CD005Envelope.R s) c ≤
      CD005Condenser.Iint (CD005Envelope.A s) c := by
    rw [CD005Concrete.Jint_eq_Js, CD005Concrete.Iint_eq_Is]
    exact hIJ
  have hIeq : I = CD005Condenser.Iint (CD005Envelope.A s) c := by
    rw [CD005Concrete.Iint_eq_Is, ← hI]
  have hJeq : J = CD005Condenser.Jint (CD005Envelope.A s) (CD005Envelope.R s) c := by
    rw [CD005Concrete.Jint_eq_Js, ← hJ]
  obtain ⟨C0, hC0, hC⟩ :=
    CD005Upper.exists_plan_dualE_le_fixed hs0 hs8 hA hc1 hR2 hM hIJ'
      hIeq hJeq hIpos hJpos hJlog ζ hζ
  refine ⟨C0, hC0, ?_⟩
  intro C hCge
  obtain ⟨n, B, coef, hallowed, hB1, hdual⟩ := hC C hCge
  have hB0 : 0 < B := by omega
  have hAnpos : 0 < analyticE s n B := analyticEPositive hs0 hs8 hB1
  have hradpos : 0 < radius s (Plan.mk n B) := by
    have h := analyticE_le_radius hs0 hs8 n B hB1
    exact lt_of_lt_of_le hAnpos h
  have hradle : radius s (Plan.mk n B) ≤ analyticE s n B :=
    radius_le_analyticE hs0 hs8 (n := n) (B := B) hB1
  have hAn_le_dual : analyticE s n B ≤ CD005Envelope.dualE s B coef :=
    analyticE_le_dualE s n B coef
  have hdualpos : 0 < CD005Envelope.dualE s B coef :=
    lt_of_lt_of_le hAnpos hAn_le_dual
  have hlog_le : Real.log (radius s (Plan.mk n B)) ≤
      Real.log (CD005Envelope.dualE s B coef) :=
    Real.log_le_log hradpos (hradle.trans hAn_le_dual)
  have hlog_dual_le : Real.log (CD005Envelope.dualE s B coef) ≤
      -Real.sqrt (C : ℝ) * (branchPeak I J - ζ) + ζ * Real.sqrt (C : ℝ) := by
    have h := Real.log_le_log hdualpos hdual
    rwa [Real.log_exp] at h
  refine ⟨Plan.mk n B, hallowed, hradpos, hlog_le.trans hlog_dual_le⟩

/-- The bootstrap core with an explicit localization output. -/
lemma lower_at_of_weak_rate_local
    {s I J X P : ℝ} {W : ℝ → ℝ} {C : ℕ} {p v : Plan}
    {η ζ d g : ℝ} (hC : 0 < C) (hp : optimal s C p)
    (hζη : ζ ≤ η / 2) (hζg : 3 * ζ < g)
    (hlocal : ∀ x : ℝ, 0 < x → |x - X| < d → W x ≤ branchE I J x + η / 2)
    (hgap : ∀ x : ℝ, 0 < x → d ≤ |x - X| → W x ≤ P - g)
    (hlow : 0 < radius s p ∧
      -Real.sqrt C * W (x C p) - ζ * Real.sqrt C ≤ Real.log (radius s p))
    (hv : allowed C v) (_hvpos : 0 < radius s v)
    (hvlog : Real.log (radius s v) ≤
      -Real.sqrt C * (P - ζ) + ζ * Real.sqrt C) :
    0 < radius s p ∧ |x C p - X| < d ∧
      -Real.sqrt C * branchE I J (x C p) - η * Real.sqrt C ≤
        Real.log (radius s p) := by
  obtain ⟨hpos, hlow'⟩ := hlow
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hsqrt : 0 < Real.sqrt (C : ℝ) := Real.sqrt_pos.mpr hCpos
  have hlogopt : Real.log (radius s p) ≤ Real.log (radius s v) :=
    Real.log_le_log hpos (hp.2 v hv)
  have hchain : -Real.sqrt C * W (x C p) - ζ * Real.sqrt C ≤
      -Real.sqrt C * (P - ζ) + ζ * Real.sqrt C :=
    hlow'.trans (hlogopt.trans hvlog)
  have hchain' : Real.sqrt C * (P - 3 * ζ) ≤ Real.sqrt C * W (x C p) := by
    nlinarith [hchain]
  have hrate : P - 3 * ζ ≤ W (x C p) :=
    (mul_le_mul_iff_of_pos_left hsqrt).mp hchain'
  have hxpos : 0 < x C p := CD005Gap.x_pos hC p
  have hxclose : |x C p - X| < d := by
    by_contra hnot
    have hdist : d ≤ |x C p - X| := le_of_not_gt hnot
    have hweak := hgap (x C p) hxpos hdist
    linarith
  have hWle := hlocal (x C p) hxpos hxclose
  have hmulW := mul_le_mul_of_nonneg_left hWle hsqrt.le
  have hmulζ := mul_le_mul_of_nonneg_left hζη hsqrt.le
  refine ⟨hpos, hxclose, ?_⟩
  have hfinal : -Real.sqrt C * branchE I J (x C p) - η * Real.sqrt C ≤
      -Real.sqrt C * W (x C p) - ζ * Real.sqrt C := by
    nlinarith [hmulW, hmulζ]
  exact hfinal.trans hlow'

end CD005Concrete

#print axioms CD005Concrete.log_analyticE_eq_log_radius
#print axioms CD005Concrete.exists_dual_plan_near_peak
#print axioms CD005Concrete.lower_at_of_weak_rate_local
