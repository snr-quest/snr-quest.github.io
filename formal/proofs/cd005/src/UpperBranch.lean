import UpperPlan
import Probe16
set_option linter.all false

noncomputable section

namespace CD005Upper

open CD005Condenser CD005Envelope CD005Scalar CD005NearUniformity
open LCD005_SamplingPhaseTransition
open Real Filter MeasureTheory
open scoped Topology

/-- Near-threshold competitor from a continuous branch path `c s`: once the
branch parameters `I_s = Iint (A s) (c s)`, `J_s = Jint (A s) (R s) (c s)` are
positive, below `log 6`, and continuous at the candidate threshold, the fixed
`BranchPeakCompetitor` statement with `I0, J0` at `t.s₀` follows by shrinking
`δ` and applying the fixed-`s` construction with `η/4`. -/
theorem branchPeakCompetitor_of_continuous
    {t : RT5.Candidate} {left : Bool} {c : ℝ → ℝ} {I0 J0 : ℝ}
    (hs0lo : sLo < t.s₀) (hs0hi : t.s₀ < sHi)
    (hwin : ∀ s ∈ Set.Icc sLo sHi,
      CD005Envelope.A s < c s ∧ c s < -1 ∧ (2 : ℝ) ≤ CD005Envelope.R s ∧
        Jint (CD005Envelope.A s) (CD005Envelope.R s) (c s) ≤
          Iint (CD005Envelope.A s) (c s))
    (hcontI : ContinuousOn (fun s => Iint (CD005Envelope.A s) (c s))
      (Set.Icc sLo sHi))
    (hcontJ : ContinuousOn (fun s => Jint (CD005Envelope.A s) (CD005Envelope.R s) (c s))
      (Set.Icc sLo sHi))
    (hI0 : I0 = Iint (CD005Envelope.A t.s₀) (c t.s₀))
    (hJ0 : J0 = Jint (CD005Envelope.A t.s₀) (CD005Envelope.R t.s₀) (c t.s₀))
    (hIpos : 0 < I0) (hJlog : J0 < Real.log 6) :
    BranchPeakCompetitor t left I0 J0 := by
  intro η hη
  have hη4 : 0 < η / 4 := by linarith
  set Is : ℝ → ℝ := fun s => Iint (CD005Envelope.A s) (c s) with hIsdef
  set Js : ℝ → ℝ := fun s => Jint (CD005Envelope.A s) (CD005Envelope.R s) (c s) with hJsdef
  have hs0mem : t.s₀ ∈ Set.Icc sLo sHi := ⟨hs0lo.le, hs0hi.le⟩
  have hIat : ContinuousWithinAt Is (Set.Icc sLo sHi) t.s₀ :=
    hcontI.continuousWithinAt hs0mem
  have hJat : ContinuousWithinAt Js (Set.Icc sLo sHi) t.s₀ :=
    hcontJ.continuousWithinAt hs0mem
  have hI0' : Is t.s₀ = I0 := by rw [hIsdef]; exact hI0.symm
  have hJ0' : Js t.s₀ = J0 := by rw [hJsdef]; exact hJ0.symm
  have hbp_at : ContinuousWithinAt (fun s => branchPeak (Is s) (Js s))
      (Set.Icc sLo sHi) t.s₀ := by
    have hsqrt : ContinuousWithinAt (fun s => Real.sqrt (2 * Real.log 2 / Is s))
        (Set.Icc sLo sHi) t.s₀ := by
      apply ContinuousWithinAt.sqrt
      apply ContinuousWithinAt.div continuousWithinAt_const hIat
      rw [hI0']; exact hIpos.ne'
    have hmul : ContinuousWithinAt (fun s => Js s * Real.sqrt (2 * Real.log 2 / Is s))
        (Set.Icc sLo sHi) t.s₀ := hJat.mul hsqrt
    have hdiv := hmul.div_const 2
    simpa [branchPeak, branchX] using hdiv
  have hbp0 : branchPeak (Is t.s₀) (Js t.s₀) = branchPeak I0 J0 := by rw [hI0', hJ0']
  obtain ⟨δb, hδbpos, hδb⟩ := Metric.continuousWithinAt_iff.mp hbp_at (η / 2)
    (by linarith)
  obtain ⟨δj, hδjpos, hδj⟩ := Metric.continuousWithinAt_iff.mp hJat (Real.log 6 - J0)
    (by linarith [hJlog])
  set δwin : ℝ := min (t.s₀ - sLo) (sHi - t.s₀) with hδwindef
  have hδwinpos : 0 < δwin := by
    rw [hδwindef]; exact lt_min (by linarith) (by linarith)
  set δ : ℝ := min δwin (min δb δj) with hδdef
  have hδpos : 0 < δ := lt_min hδwinpos (lt_min hδbpos hδjpos)
  refine ⟨δ, hδpos, ?_⟩
  intro s hs0 hs8 hside hdist
  have hdwin : |s - t.s₀| < δwin :=
    lt_of_lt_of_le hdist (by rw [hδdef]; exact min_le_left _ _)
  have hsIcc : s ∈ Set.Icc sLo sHi := by
    have hdw1 : |s - t.s₀| < t.s₀ - sLo :=
      lt_of_lt_of_le hdwin (by rw [hδwindef]; exact min_le_left _ _)
    have hdw2 : |s - t.s₀| < sHi - t.s₀ :=
      lt_of_lt_of_le hdwin (by rw [hδwindef]; exact min_le_right _ _)
    have h1 := abs_lt.mp hdw1
    have h2 := abs_lt.mp hdw2
    constructor <;> linarith
  have hd_b : |s - t.s₀| < δb :=
    lt_of_lt_of_le hdist
      (by rw [hδdef]; exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hd_j : |s - t.s₀| < δj :=
    lt_of_lt_of_le hdist
      (by rw [hδdef]; exact le_trans (min_le_right _ _) (min_le_right _ _))
  have hbp_abs : |branchPeak (Is s) (Js s) - branchPeak I0 J0| < η / 2 := by
    have h := hδb hsIcc (by simpa [Real.dist_eq] using hd_b)
    rw [Real.dist_eq] at h
    simpa [hbp0] using h
  have hJ_abs : |Js s - J0| < Real.log 6 - J0 := by
    have h := hδj hsIcc (by simpa [Real.dist_eq] using hd_j)
    rw [Real.dist_eq] at h
    simpa [hJ0'] using h
  have hbp_ge : branchPeak I0 J0 - η / 2 < branchPeak (Is s) (Js s) := by
    have h := abs_lt.mp hbp_abs
    linarith [h.1]
  have hJs_log : Js s < Real.log 6 := by
    have h := abs_lt.mp hJ_abs
    linarith [h.2]
  obtain ⟨hAc, hc1, hR2, hIJ⟩ := hwin s hsIcc
  have hM : condenserMass (CD005Envelope.A s) (c s) = 1 :=
    CD005Cauchy.condenserMass_eq_one hAc hc1
  have hR1 : (1 : ℝ) < CD005Envelope.R s := by linarith
  have hIpos_s : 0 < Is s := Iint_pos hAc hc1
  have hJpos_s : 0 < Js s := Jint_pos hAc hc1 hR1
  have hfixed := exists_plan_dualE_le_fixed (s := s) (c := c s) (I := Is s) (J := Js s)
    hs0 hs8 hAc hc1 hR2 hM hIJ rfl rfl hIpos_s hJpos_s hJs_log (η / 4) hη4
  obtain ⟨C0, hC0pos, hC⟩ := hfixed
  refine ⟨C0, hC0pos, ?_⟩
  intro C hCge
  obtain ⟨n, B, coef, hallowed, hB1, hdual⟩ := hC C hCge
  refine ⟨n, B, coef, hallowed, hB1, ?_⟩
  refine hdual.trans ?_
  apply Real.exp_le_exp.mpr
  have hsqrt_nonneg : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hmul : Real.sqrt C * (branchPeak I0 J0 - η / 2) ≤
      Real.sqrt C * branchPeak (Is s) (Js s) :=
    mul_le_mul_of_nonneg_left hbp_ge.le hsqrt_nonneg
  nlinarith [hmul, hsqrt_nonneg, hη]
