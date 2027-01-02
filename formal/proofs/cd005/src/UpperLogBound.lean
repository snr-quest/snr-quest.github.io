import CondenserBasic
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Upper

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

/-- For `c > A`, the `J`-period is bounded by the pure `1/sqrt(t^2-1)`
integral over `[1,R]`. -/
lemma Jint_le_integral_inv_sqrt_sq_sub_one {A R c : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    CD005Condenser.Jint A R c ≤
      ∫ t in (1 : ℝ)..R, 1 / Real.sqrt (t * t - 1) := by
  have hdenA : 0 < R - A := by linarith
  let gInv : ℝ → ℝ := fun t => 1 / Real.sqrt (t * t - 1)
  have hIntG : IntervalIntegrable gInv volume 1 R :=
    intervalIntegrable_inv_sqrt_sq_sub_one hR1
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
  have hleIoc : ∀ t ∈ Set.Ioc 1 R, ‖fJ t‖ ≤ ‖gInv t‖ := by
    intro t ht
    have ht1 : 1 < t := ht.1
    have h1pos : 0 < t - A := by linarith
    have h2pos : 0 < t * t - 1 := by nlinarith
    have hsqrtposA : 0 < Real.sqrt (t - A) := Real.sqrt_pos.mpr h1pos
    have hsqrtpos2 : 0 < Real.sqrt (t * t - 1) := Real.sqrt_pos.mpr h2pos
    have hf_nonneg : 0 ≤ fJ t := by
      dsimp only [fJ]
      positivity
    have hg_nonneg : 0 ≤ gInv t := by
      dsimp only [gInv]
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf_nonneg,
      abs_of_nonneg hg_nonneg]
    have hratio_lt : (t - c) / (t - A) < 1 := by
      rw [div_lt_one h1pos]
      linarith
    have hsqrt_le : Real.sqrt ((t - c) / (t - A)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact hratio_lt.le
    have hf_eq : fJ t = Real.sqrt ((t - c) / (t - A)) * (1 / Real.sqrt (t * t - 1)) := by
      dsimp only [fJ]
      rw [Real.sqrt_mul h1pos.le (t * t - 1)]
      calc Real.sqrt (t - c) / (Real.sqrt (t - A) * Real.sqrt (t * t - 1))
          = (Real.sqrt (t - c) / Real.sqrt (t - A)) * (1 / Real.sqrt (t * t - 1)) := by
            field_simp [hsqrtposA.ne', hsqrtpos2.ne']
        _ = Real.sqrt ((t - c) / (t - A)) * (1 / Real.sqrt (t * t - 1)) := by
            rw [Real.sqrt_div (by linarith : 0 ≤ t - c) (t - A)]
    have hg_eq : gInv t = 1 / Real.sqrt (t * t - 1) := rfl
    rw [hf_eq, hg_eq]
    simpa using mul_le_mul_of_nonneg_right hsqrt_le (by positivity : 0 ≤ 1 / Real.sqrt (t * t - 1))
  have hleAE : (fun t => ‖fJ t‖) ≤ᵐ[volume.restrict (Set.uIoc 1 R)]
      fun t => ‖gInv t‖ := by
    rw [Set.uIoc_of_le hR1.le]
    exact ae_restrict_of_forall_mem measurableSet_Ioc hleIoc
  have hIntJ : IntervalIntegrable fJ volume 1 R :=
    hIntG.mono_fun hfmeas hleAE
  -- integral comparison
  have hpointIcc : ∀ t ∈ Set.Icc (1 : ℝ) R, fJ t ≤ gInv t := by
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
      have hg_nonneg : 0 ≤ gInv t := by
        dsimp only [gInv]
        positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf_nonneg,
        abs_of_nonneg hg_nonneg] at hle
      exact hle
  have hmono := intervalIntegral.integral_mono_on hR1.le hIntJ hIntG hpointIcc
  have hJint_eq : CD005Condenser.Jint A R c = ∫ t in (1 : ℝ)..R, fJ t := by
    unfold CD005Condenser.Jint
    dsimp only [fJ]
  rw [hJint_eq]
  exact hmono

/-- `Jint A R c < log 6` on the whole window `1 < R ≤ 5/2`, `A < c < -1`. -/
lemma Jint_lt_log_six {A R c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) (hR : R ≤ (5 : ℝ) / 2) :
    CD005Condenser.Jint A R c < Real.log 6 := by
  have hle := Jint_le_integral_inv_sqrt_sq_sub_one hAc hc1 hR1
  rw [integral_inv_sqrt_sq_sub_one hR1] at hle
  refine lt_of_le_of_lt hle ?_
  apply Real.log_lt_log ?_ ?_
  · have := Real.sqrt_nonneg (R * R - 1)
    linarith
  · have hRpos : 0 < R := by linarith
    have hR2 : R * R - 1 ≤ (5 : ℝ) / 2 * ((5 : ℝ) / 2) - 1 := by nlinarith
    have hsqrtle : Real.sqrt (R * R - 1) ≤ Real.sqrt ((5 : ℝ) / 2 * ((5 : ℝ) / 2) - 1) :=
      Real.sqrt_le_sqrt hR2
    have hsqrtlt : Real.sqrt ((5 : ℝ) / 2 * ((5 : ℝ) / 2) - 1) < (7 : ℝ) / 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7 / 2)]
      norm_num
    linarith

end CD005Upper
