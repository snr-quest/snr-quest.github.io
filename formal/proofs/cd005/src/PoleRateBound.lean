import CompactDichotomyLower
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar
open CD005ScalarEnvelope CD005Envelope CD005Condenser

namespace CD005Envelope

/-- Elementary logarithm-antiderivative for `1/sqrt(x^2-1)` on `(1,∞)`. -/
def arcoshLog (x : ℝ) : ℝ := Real.log (x + Real.sqrt (x * x - 1))

lemma continuousOn_arcoshLog {R : ℝ} (_hR : 1 < R) :
    ContinuousOn arcoshLog (Set.Icc 1 R) := by
  unfold arcoshLog
  have harg : ContinuousOn (fun x : ℝ => x + Real.sqrt (x * x - 1)) (Set.Icc 1 R) := by
    apply ContinuousOn.add continuousOn_id
    apply ContinuousOn.sqrt
    exact ((continuousOn_id.mul continuousOn_id).sub continuousOn_const)
  apply harg.log
  intro x hx
  have hx1 : 1 ≤ x := hx.1
  have hsq : 0 ≤ x * x - 1 := by nlinarith
  have hsqrt := Real.sqrt_nonneg (x * x - 1)
  linarith

lemma hasDerivAt_arcoshLog {x : ℝ} (hx : 1 < x) :
    HasDerivAt arcoshLog (1 / Real.sqrt (x * x - 1)) x := by
  have hsqpos : 0 < x * x - 1 := by nlinarith
  have hsqrtpos : 0 < Real.sqrt (x * x - 1) := Real.sqrt_pos.mpr hsqpos
  have hpoly : HasDerivAt (fun y : ℝ => y * y - 1) (2 * x) x := by
    have hmul0 := (hasDerivAt_id x).mul (hasDerivAt_id x)
    have hmul : HasDerivAt (fun y : ℝ => y * y) (2 * x) x := by
      convert hmul0 using 1
      · ext y
        rfl
      · simp [id]
        ring
    simpa using hmul.sub_const 1
  have hsqrt := (Real.hasDerivAt_sqrt (x := x * x - 1) hsqpos.ne').comp x hpoly
  have hsum := (hasDerivAt_id x).add hsqrt
  have hne : x + Real.sqrt (x * x - 1) ≠ 0 := by
    have := Real.sqrt_nonneg (x * x - 1)
    linarith
  have hlog := (Real.hasDerivAt_log hne).comp x hsum
  unfold arcoshLog
  convert hlog using 1
  · ext y
    simp
  · set s : ℝ := Real.sqrt (x * x - 1) with hs
    have hspos : 0 < s := by simpa [hs] using hsqrtpos
    have hsne : s ≠ 0 := hspos.ne'
    have hsumne : x + s ≠ 0 := by simpa [hs] using hne
    have h1 : 1 + 1 / (2 * s) * (2 * x) = (x + s) / s := by
      field_simp [hsne]
      ring
    have hderivcalc : (x + s)⁻¹ * (1 + 1 / (2 * s) * (2 * x)) = 1 / s := by
      calc (x + s)⁻¹ * (1 + 1 / (2 * s) * (2 * x))
          = (x + s)⁻¹ * ((x + s) / s) := by rw [h1]
        _ = 1 / s := by field_simp [hsne, hsumne]
    exact hderivcalc.symm

lemma intervalIntegrable_inv_sqrt_sq_sub_one {R : ℝ} (hR : 1 < R) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (t * t - 1)) volume 1 R := by
  have hcont : ContinuousOn arcoshLog (Set.uIcc 1 R) := by
    rw [Set.uIcc_of_le hR.le]
    exact continuousOn_arcoshLog hR
  have hderiv : ∀ x ∈ Set.Ioo (min 1 R) (max 1 R),
      HasDerivAt arcoshLog (1 / Real.sqrt (x * x - 1)) x := by
    intro x hx
    rw [min_eq_left hR.le, max_eq_right hR.le] at hx
    exact hasDerivAt_arcoshLog hx.1
  have hpos : ∀ x ∈ Set.Ioo (min 1 R) (max 1 R),
      0 ≤ 1 / Real.sqrt (x * x - 1) := by
    intro x hx
    rw [min_eq_left hR.le, max_eq_right hR.le] at hx
    have hsqpos : 0 < x * x - 1 := by nlinarith [hx.1, hx.2]
    positivity
  exact intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont hderiv hpos

lemma integral_inv_sqrt_sq_sub_one {R : ℝ} (hR : 1 < R) :
    (∫ t in (1 : ℝ)..R, 1 / Real.sqrt (t * t - 1)) =
      Real.log (R + Real.sqrt (R * R - 1)) := by
  have hcontIcc : ContinuousOn arcoshLog (Set.Icc 1 R) := continuousOn_arcoshLog hR
  have hderiv : ∀ x ∈ Set.Ioo (1 : ℝ) R,
      HasDerivAt arcoshLog (1 / Real.sqrt (x * x - 1)) x := by
    intro x hx
    exact hasDerivAt_arcoshLog hx.1
  have hint := intervalIntegrable_inv_sqrt_sq_sub_one hR
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
    hcontIcc hderiv hint
  simpa [arcoshLog, Real.sqrt_zero, Real.log_one] using hFTC

lemma log_one_div_poleRz {R : ℝ} (hR : 1 < R) :
    Real.log (1 / poleRz R) = Real.log (R + Real.sqrt (R * R - 1)) := by
  have hmul := poleRz_mul_rho_add_sqrt hR
  have hrpos : 0 < poleRz R := poleRz_pos hR
  have hpossum : 0 < R + Real.sqrt (R * R - 1) := by
    have := Real.sqrt_nonneg (R * R - 1)
    linarith
  have hEq : 1 / poleRz R = R + Real.sqrt (R * R - 1) := by
    field_simp [hrpos.ne']
    linarith [hmul]
  rw [hEq]

lemma arcoshLog_pos {R : ℝ} (hR : 1 < R) :
    0 < Real.log (R + Real.sqrt (R * R - 1)) := by
  apply Real.log_pos
  have := Real.sqrt_nonneg (R * R - 1)
  linarith


/-- Upper comparison integral for `Jint(A,R,c)` with the pole rate
`log (1 / poleRz R)`.  For `c > A`, the factor
`sqrt((R-c)/(R-A)) < 1` is the strict gain over `log (1 / poleRz R)`. -/
lemma Jint_le_mul_log_one_div_poleRz {A R c : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    Jint A R c ≤
      Real.sqrt ((R - c) / (R - A)) * Real.log (1 / poleRz R) := by
  have hdenA : 0 < R - A := by linarith
  have hnumR : 0 < R - c := by linarith
  have hratioR : 0 ≤ (R - c) / (R - A) := div_nonneg hnumR.le hdenA.le
  let q : ℝ := Real.sqrt ((R - c) / (R - A))
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  let gInv : ℝ → ℝ := fun t => 1 / Real.sqrt (t * t - 1)
  have hIntG : IntervalIntegrable gInv volume 1 R :=
    intervalIntegrable_inv_sqrt_sq_sub_one hR1
  have hIntQ : IntervalIntegrable (fun t => q * gInv t) volume 1 R :=
    hIntG.const_mul q
  let fJ : ℝ → ℝ := fun t =>
    Real.sqrt (t - c) / Real.sqrt ((t - A) * (t * t - 1))
  -- continuity / measurability of `fJ` on `(1,R]`
  have hcontJ : ContinuousOn fJ (Set.Ioc 1 R) := by
    have hnumCont : ContinuousOn (fun t : ℝ => Real.sqrt (t - c)) (Set.Ioc 1 R) :=
      (continuousOn_id.sub continuousOn_const).sqrt
    have hdenCont : ContinuousOn
        (fun t : ℝ => Real.sqrt ((t - A) * (t * t - 1))) (Set.Ioc 1 R) := by
      apply ContinuousOn.sqrt
      apply ContinuousOn.mul
      · exact continuousOn_id.sub continuousOn_const
      · exact (continuousOn_id.mul continuousOn_id).sub continuousOn_const
    apply hnumCont.div hdenCont
    intro t ht
    have ht1 : 1 < t := ht.1
    have h1 : 0 < t - A := by linarith
    have h2 : 0 < t * t - 1 := by nlinarith
    exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos h1 h2))
  have hfmeas : AEStronglyMeasurable fJ (volume.restrict (Set.uIoc 1 R)) := by
    rw [Set.uIoc_of_le hR1.le]
    exact hcontJ.aestronglyMeasurable measurableSet_Ioc
  -- pointwise domination on `(1,R]`
  have hleIoc : ∀ t ∈ Set.Ioc 1 R, ‖fJ t‖ ≤ ‖q * gInv t‖ := by
    intro t ht
    have ht1 : 1 < t := ht.1
    have htR : t ≤ R := ht.2
    have h1pos : 0 < t - A := by linarith
    have h2pos : 0 < t * t - 1 := by nlinarith
    have hsqrtposA : 0 < Real.sqrt (t - A) := Real.sqrt_pos.mpr h1pos
    have hsqrtpos2 : 0 < Real.sqrt (t * t - 1) := Real.sqrt_pos.mpr h2pos
    have hf_nonneg : 0 ≤ fJ t := by
      dsimp only [fJ]
      positivity
    have hg_nonneg : 0 ≤ q * gInv t := by
      dsimp only [gInv]
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf_nonneg,
      abs_of_nonneg hg_nonneg]
    have hratio_t : (t - c) / (t - A) ≤ (R - c) / (R - A) := by
      rw [div_le_div_iff₀ h1pos hdenA]
      nlinarith [hAc, ht1, htR]
    have hsqrt_ratio : Real.sqrt ((t - c) / (t - A)) ≤ q := by
      have hqdef : q = Real.sqrt ((R - c) / (R - A)) := rfl
      rw [hqdef]
      exact Real.sqrt_le_sqrt hratio_t
    have hf_eq : fJ t = Real.sqrt ((t - c) / (t - A)) * (1 / Real.sqrt (t * t - 1)) := by
      dsimp only [fJ]
      rw [Real.sqrt_mul h1pos.le (t * t - 1)]
      calc Real.sqrt (t - c) / (Real.sqrt (t - A) * Real.sqrt (t * t - 1))
          = (Real.sqrt (t - c) / Real.sqrt (t - A)) * (1 / Real.sqrt (t * t - 1)) := by
            field_simp [hsqrtposA.ne', hsqrtpos2.ne']
        _ = Real.sqrt ((t - c) / (t - A)) * (1 / Real.sqrt (t * t - 1)) := by
            rw [Real.sqrt_div (by linarith : 0 ≤ t - c) (t - A)]
    have hg_eq : q * gInv t = q * (1 / Real.sqrt (t * t - 1)) := by rfl
    rw [hf_eq, hg_eq]
    exact mul_le_mul_of_nonneg_right hsqrt_ratio (by positivity)
  have hleAE : (fun t => ‖fJ t‖) ≤ᵐ[volume.restrict (Set.uIoc 1 R)]
      fun t => ‖q * gInv t‖ := by
    rw [Set.uIoc_of_le hR1.le]
    exact ae_restrict_of_forall_mem measurableSet_Ioc hleIoc
  have hIntJ : IntervalIntegrable fJ volume 1 R :=
    hIntQ.mono_fun hfmeas hleAE
  -- integral comparison
  have hpointIcc : ∀ t ∈ Set.Icc (1 : ℝ) R, fJ t ≤ q * gInv t := by
    intro t ht
    by_cases ht1 : t = 1
    · subst t
      dsimp only [fJ, gInv]
      simp
    · have htgt : 1 < t := lt_of_le_of_ne ht.1 (Ne.symm ht1)
      have hle := hleIoc t ⟨htgt, ht.2⟩
      have hf_nonneg : 0 ≤ fJ t := by
        dsimp only [fJ]
        have h1pos : 0 < t - A := by linarith
        have h2pos : 0 < t * t - 1 := by nlinarith
        positivity
      have hg_nonneg : 0 ≤ q * gInv t := by
        dsimp only [gInv]
        positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf_nonneg,
        abs_of_nonneg hg_nonneg] at hle
      exact hle
  have hmono := intervalIntegral.integral_mono_on hR1.le hIntJ hIntQ hpointIcc
  have hJint_eq : Jint A R c = ∫ t in (1 : ℝ)..R, fJ t := by
    rfl
  have hIntQ_eq : (∫ t in (1 : ℝ)..R, q * gInv t) =
      q * Real.log (1 / poleRz R) := by
    dsimp only [gInv]
    rw [intervalIntegral.integral_const_mul]
    rw [integral_inv_sqrt_sq_sub_one hR1]
    rw [log_one_div_poleRz hR1]
  rw [hJint_eq, ← hIntQ_eq]
  exact hmono

lemma Jint_lt_log_one_div_poleRz {A R c : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    Jint A R c < Real.log (1 / poleRz R) := by
  have hdenA : 0 < R - A := by linarith
  have hnumR : 0 < R - c := by linarith
  have hratioR : 0 ≤ (R - c) / (R - A) := div_nonneg hnumR.le hdenA.le
  have hratio_lt : (R - c) / (R - A) < 1 := by
    rw [div_lt_one hdenA]
    linarith
  have hq_lt : Real.sqrt ((R - c) / (R - A)) < 1 := by
    have hstep := Real.sqrt_lt_sqrt hratioR hratio_lt
    simpa using hstep
  have hlogpos : 0 < Real.log (1 / poleRz R) := by
    rw [log_one_div_poleRz hR1]
    exact arcoshLog_pos hR1
  have hle := Jint_le_mul_log_one_div_poleRz hAc hc1 hR1
  have hstrict : Real.sqrt ((R - c) / (R - A)) * Real.log (1 / poleRz R) <
      Real.log (1 / poleRz R) := by
    simpa using mul_lt_mul_of_pos_right hq_lt hlogpos
  exact hle.trans_lt hstrict

end CD005Envelope
