import CondenserContinuity
import ComplexQuantilePotential
import SqrtBoundary
import NodalBounds
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Nodal

open CD005Quantile CD005Condenser CD005Sqrt

/-- Boundary value of the algebraic kernel has zero real part on both plates. -/
lemma Fupper_re_eq_zero {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hpl : (A < x ∧ x < c) ∨ (-1 < x ∧ x < 1)) :
    (CD005Condenser.Fupper A c x).re = 0 := by
  have hyre : (CD005Condenser.yUpper A c x).re = 0 := by
    rcases hpl with ⟨hAx, hxc⟩ | ⟨h1x, hx1⟩
    · have hsign : ¬ c < x := by linarith
      simp [CD005Condenser.yUpper, hsign, Complex.mul_re]
    · have hsign : c < x := by linarith
      simp [CD005Condenser.yUpper, hsign, Complex.mul_re]
  have hyim : (CD005Condenser.yUpper A c x).im ≠ 0 := by
    rcases hpl with ⟨hAx, hxc⟩ | ⟨h1x, hx1⟩
    · have hQ : Q A c x < 0 := Q_neg_on_left_plate hAc hc1 hAx hxc
      have hs : Real.sqrt (-Q A c x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      have hsign : ¬ c < x := by linarith
      have him : (CD005Condenser.yUpper A c x).im = -Real.sqrt (-Q A c x) := by
        simp [CD005Condenser.yUpper, hsign, Complex.mul_im]
      rw [him]
      exact neg_ne_zero.mpr hs
    · have hQ : Q A c x < 0 := Q_neg_on_right_plate hAc hc1 h1x hx1
      have hs : Real.sqrt (-Q A c x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      have hsign : c < x := by linarith
      have him : (CD005Condenser.yUpper A c x).im = Real.sqrt (-Q A c x) := by
        simp [CD005Condenser.yUpper, hsign, Complex.mul_im]
      rw [him]
      exact hs
  dsimp [CD005Condenser.Fupper]
  rw [Complex.div_re]
  simp [hyre]

/-- The complex domain `Im > 0` or `Re > 1`, on which the algebraic kernel is
holomorphic and the quantile log potential is differentiable. -/
def domU : Set ℂ := {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}

lemma isOpen_domU : IsOpen domU := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {z : ℂ | 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  simpa [domU, Set.union_def] using h1.union h2

lemma domU_mem_quantile_sep {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {z0 : ℂ} (hz0 : z0 ∈ domU) :
    ∃ r > 0, ∃ δ > 0, ∀ z ∈ Metric.ball z0 r,
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        δ ≤ ‖z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)‖ := by
  rw [domU, Set.mem_union] at hz0
  rcases hz0 with him | hre
  · change 0 < z0.im at him
    refine ⟨z0.im / 2, by linarith, z0.im / 2, by linarith, ?_⟩
    intro z hz u hu
    have hzb : dist z z0 < z0.im / 2 := by simpa [Metric.mem_ball] using hz
    have hzim : z0.im / 2 < z.im := by
      have h1 : |z.im - z0.im| ≤ dist z z0 := by
        simpa [Complex.dist_eq] using Complex.abs_im_le_norm (z - z0)
      have h2 : |z.im - z0.im| < z0.im / 2 := lt_of_le_of_lt h1 hzb
      have h3 := (abs_lt.mp h2).1
      linarith
    have hnorm : |(z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)).im| ≤
        ‖z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)‖ := Complex.abs_im_le_norm _
    have him_eq : (z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)).im = z.im := by simp
    rw [him_eq, abs_of_pos (by linarith)] at hnorm
    linarith
  · -- 1 < z0.re and not 0 < z0.im
    change 1 < z0.re at hre
    refine ⟨(z0.re - 1) / 2, by linarith, (z0.re - 1) / 2, by linarith, ?_⟩
    intro z hz u hu
    have hzb : dist z z0 < (z0.re - 1) / 2 := by simpa [Metric.mem_ball] using hz
    have hzre : (z0.re + 1) / 2 < z.re := by
      have h1 : |z.re - z0.re| ≤ dist z z0 := by
        simpa [Complex.dist_eq] using Complex.abs_re_le_norm (z - z0)
      have h2 : |z.re - z0.re| < (z0.re - 1) / 2 := lt_of_le_of_lt h1 hzb
      have h3 := (abs_lt.mp h2).1
      linarith
    have ht := globalQuantile_mem_Icc hAc hc1 hu
    have hre_sub : (z0.re - 1) / 2 ≤ (z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith [ht.2]
    have hnorm : |(z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)).re| ≤
        ‖z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    rw [abs_of_pos (by linarith)] at hnorm
    linarith

lemma quantile_norm_le {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖((globalQuantile hAc hc1 u : ℝ) : ℂ)‖ ≤ max |A| 1 := by
  have ht := globalQuantile_mem_Icc hAc hc1 hu
  have hle : |globalQuantile hAc hc1 u| ≤ max |A| 1 := by
    by_cases h : 0 ≤ globalQuantile hAc hc1 u
    · rw [abs_of_nonneg h]
      exact ht.2.trans (le_max_right |A| 1)
    · rw [abs_of_neg (lt_of_not_ge h)]
      have : -globalQuantile hAc hc1 u ≤ -A := by linarith [ht.1]
      have hA : -A = |A| := (abs_of_neg (by linarith)).symm
      calc -globalQuantile hAc hc1 u ≤ -A := this
        _ = |A| := hA
        _ ≤ max |A| 1 := le_max_left |A| 1
  simpa [Complex.norm_real] using hle

lemma domU_mem_quantile_bound {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {z0 : ℂ} (hz0 : z0 ∈ domU) :
    ∃ r > 0, ∃ B > 0, ∀ z ∈ Metric.ball z0 r,
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)‖ ≤ B := by
  rcases domU_mem_quantile_sep hAc hc1 hz0 with ⟨r, hr, δ, hδ, hsep⟩
  refine ⟨r, hr, ‖z0‖ + r + max |A| 1 + 1, by positivity, ?_⟩
  intro z hz u hu
  have hzb : ‖z‖ < ‖z0‖ + r := by
    have h1 : dist z z0 < r := by simpa [Metric.mem_ball] using hz
    have h2 : ‖z‖ = ‖(z - z0) + z0‖ := by ring_nf
    have h4 : ‖(z - z0) + z0‖ ≤ ‖z - z0‖ + ‖z0‖ := norm_add_le _ _
    have h3 : ‖z - z0‖ < r := by simpa [dist_eq_norm] using h1
    linarith
  calc ‖z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)‖
      ≤ ‖z‖ + ‖((globalQuantile hAc hc1 u : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖z0‖ + r + max |A| 1 := by linarith [quantile_norm_le hAc hc1 hu]
    _ ≤ ‖z0‖ + r + max |A| 1 + 1 := by linarith

/-- A pointwise logarithmic bound from uniform norm separation and boundedness. -/
lemma norm_complex_log_le {w : ℂ} {δ B : ℝ} (hδ : 0 < δ) (_hB : 0 < B)
    (hlo : δ ≤ ‖w‖) (hhi : ‖w‖ ≤ B) :
    ‖Complex.log w‖ ≤ |Real.log δ| + |Real.log B| + π := by
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le hδ hlo
  have hre : (Complex.log w).re = Real.log ‖w‖ := Complex.log_re w
  have him : (Complex.log w).im = Complex.arg w := Complex.log_im w
  have h1 : ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have h2 : |Real.log ‖w‖| ≤ |Real.log δ| + |Real.log B| := by
    have hlo' : Real.log δ ≤ Real.log ‖w‖ := Real.log_le_log hδ hlo
    have hhi' : Real.log ‖w‖ ≤ Real.log B := Real.log_le_log hwpos hhi
    have h1 : -(|Real.log δ| + |Real.log B|) ≤ Real.log ‖w‖ := by
      have h1a : -|Real.log δ| ≤ Real.log δ := neg_abs_le _
      have h1c : 0 ≤ |Real.log B| := abs_nonneg _
      linarith
    have h2 : Real.log ‖w‖ ≤ |Real.log δ| + |Real.log B| := by
      have h2b : Real.log B ≤ |Real.log B| := le_abs_self _
      have h2c : 0 ≤ |Real.log δ| := abs_nonneg _
      linarith
    exact abs_le.mpr ⟨h1, h2⟩
  have h3 : |(Complex.log w).im| ≤ π := by
    rw [him]
    exact Complex.abs_arg_le_pi w
  rw [hre] at h1
  linarith

/-- The complex quantile logarithmic potential. -/
noncomputable def cLogPot (A c : ℝ) (hAc : A < c) (hc1 : c < -1) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, Complex.log (z - ((globalQuantile hAc hc1 u : ℝ) : ℂ))

/-- The quantile Cauchy transform. -/
noncomputable def cCauchy (A c : ℝ) (hAc : A < c) (hc1 : c < -1) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (z - ((globalQuantile hAc hc1 u : ℝ) : ℂ))⁻¹

/-- The algebraic kernel `(z-c)/Y(z)`. -/
noncomputable def algF (A c : ℝ) (z : ℂ) : ℂ :=
  (z - (c : ℂ)) / CD005Sqrt.Y A c z

lemma domU_mem_ball {z0 : ℂ} (hz0 : z0 ∈ domU) :
    ∃ r > 0, Metric.ball z0 r ⊆ domU := by
  rw [domU, Set.mem_union] at hz0
  rcases hz0 with him | hre
  · change 0 < z0.im at him
    refine ⟨z0.im / 2, by linarith, ?_⟩
    intro z hz
    rw [domU, Set.mem_union]
    left
    change 0 < z.im
    have hzb : dist z z0 < z0.im / 2 := by simpa [Metric.mem_ball] using hz
    have h1 : |z.im - z0.im| ≤ dist z z0 := by
      simpa [Complex.dist_eq] using Complex.abs_im_le_norm (z - z0)
    have h2 : |z.im - z0.im| < z0.im / 2 := lt_of_le_of_lt h1 hzb
    have h3 := (abs_lt.mp h2).1
    linarith
  · change 1 < z0.re at hre
    refine ⟨(z0.re - 1) / 2, by linarith, ?_⟩
    intro z hz
    rw [domU, Set.mem_union]
    right
    change 1 < z.re
    have hzb : dist z z0 < (z0.re - 1) / 2 := by simpa [Metric.mem_ball] using hz
    have h1 : |z.re - z0.re| ≤ dist z z0 := by
      simpa [Complex.dist_eq] using Complex.abs_re_le_norm (z - z0)
    have h2 : |z.re - z0.re| < (z0.re - 1) / 2 := lt_of_le_of_lt h1 hzb
    have h3 := (abs_lt.mp h2).1
    linarith

lemma sub_quantile_mem_slitPlane {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {z : ℂ} (hz : z ∈ domU) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    z - ((globalQuantile hAc hc1 u : ℝ) : ℂ) ∈ Complex.slitPlane := by
  rw [domU, Set.mem_union] at hz
  rcases hz with him | hre
  · change 0 < z.im at him
    apply mem_slitPlane_of_im_pos
    simpa using him
  · change 1 < z.re at hre
    rw [Complex.mem_slitPlane_iff]
    left
    have ht := globalQuantile_mem_Icc hAc hc1 hu
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith [ht.2]

lemma aemeasurable_quantile_uIoc {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    AEMeasurable (globalQuantile hAc hc1)
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
  aemeasurable_restrict_of_monotoneOn measurableSet_uIoc
    ((globalQuantileSpec hAc hc1).hmono.mono Set.uIoc_subset_uIcc)

lemma aestronglyMeasurable_log_sub_quantile {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (z : ℂ) :
    AEStronglyMeasurable
      (fun u : ℝ => Complex.log (z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)))
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
  have hsub : AEMeasurable
      (fun u : ℝ => z - ((globalQuantile hAc hc1 u : ℝ) : ℂ))
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    aemeasurable_const.sub
      (Complex.measurable_ofReal.comp_aemeasurable (aemeasurable_quantile_uIoc hAc hc1))
  exact (Complex.measurable_log.comp_aemeasurable hsub).aestronglyMeasurable

lemma aestronglyMeasurable_inv_sub_quantile {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (z : ℂ) :
    AEStronglyMeasurable
      (fun u : ℝ => (z - ((globalQuantile hAc hc1 u : ℝ) : ℂ))⁻¹)
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
  have hsub : AEMeasurable
      (fun u : ℝ => z - ((globalQuantile hAc hc1 u : ℝ) : ℂ))
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    aemeasurable_const.sub
      (Complex.measurable_ofReal.comp_aemeasurable (aemeasurable_quantile_uIoc hAc hc1))
  exact ((measurable_id (α := ℂ)).inv.comp_aemeasurable hsub).aestronglyMeasurable

/-- Derivative of the complex quantile log potential on `domU`. -/
theorem hasDerivAt_cLogPot {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {z0 : ℂ} (hz0 : z0 ∈ domU) :
    HasDerivAt (cLogPot A c hAc hc1) (cCauchy A c hAc hc1 z0) z0 := by
  obtain ⟨r0, hr0, hball0⟩ := domU_mem_ball hz0
  obtain ⟨r1, hr1, δ, hδ, hsep⟩ := domU_mem_quantile_sep hAc hc1 hz0
  obtain ⟨r2, hr2, B, hB, hbound⟩ := domU_mem_quantile_bound hAc hc1 hz0
  let r : ℝ := min r0 (min r1 r2)
  have hr : 0 < r := lt_min hr0 (lt_min hr1 hr2)
  have hr0' : r ≤ r0 := min_le_left _ _
  have hr1' : r ≤ r1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr2' : r ≤ r2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsep' : ∀ z ∈ Metric.ball z0 r, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      δ ≤ ‖z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)‖ :=
    fun z hz u hu => hsep z (Metric.ball_subset_ball hr1' hz) u hu
  have hbound' : ∀ z ∈ Metric.ball z0 r, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)‖ ≤ B :=
    fun z hz u hu => hbound z (Metric.ball_subset_ball hr2' hz) u hu
  have hballU : ∀ z ∈ Metric.ball z0 r, z ∈ domU :=
    fun z hz => hball0 (Metric.ball_subset_ball hr0' hz)
  let t := globalQuantile hAc hc1
  have hz0_mem : z0 ∈ Metric.ball z0 r := Metric.mem_ball_self hr
  have hC_mem : ∀ z ∈ Metric.ball z0 r, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖Complex.log (z - ((t u : ℝ) : ℂ))‖ ≤
        |Real.log δ| + |Real.log B| + π := by
    intro z hz u hu
    have hlo := hsep' z hz u hu
    have hhi := hbound' z hz u hu
    exact norm_complex_log_le hδ hB hlo hhi
  have hF_meas : ∀ᶠ z in 𝓝 z0, AEStronglyMeasurable
      (fun u : ℝ => Complex.log (z - ((t u : ℝ) : ℂ)))
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    Filter.Eventually.of_forall (fun z => aestronglyMeasurable_log_sub_quantile hAc hc1 z)
  have hbound_fun : ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ z ∈ Metric.ball z0 r,
        ‖(z - ((t u : ℝ) : ℂ))⁻¹‖ ≤ (fun _ : ℝ => δ⁻¹) u := by
    filter_upwards [] with u hu z hz
    have hlo := hsep' z hz u (Set.uIoc_subset_uIcc hu)
    rw [norm_inv]
    have hpos : 0 < ‖z - ((t u : ℝ) : ℂ)‖ := lt_of_lt_of_le hδ hlo
    exact (inv_le_inv₀ hpos hδ).mpr hlo
  have hF_int : IntervalIntegrable
      (fun u : ℝ => Complex.log (z0 - ((t u : ℝ) : ℂ))) volume (0 : ℝ) 1 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => |Real.log δ| + |Real.log B| + π)
        volume (0 : ℝ) 1 := intervalIntegrable_const
    refine hconst.mono_fun'
      (aestronglyMeasurable_log_sub_quantile hAc hc1 z0) ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono ?_
    intro u hu
    exact hC_mem z0 hz0_mem u (Set.uIoc_subset_uIcc hu)
  have hF'_meas : AEStronglyMeasurable
      (fun u : ℝ => (z0 - ((t u : ℝ) : ℂ))⁻¹)
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    aestronglyMeasurable_inv_sub_quantile hAc hc1 z0
  have hdiff : ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ z ∈ Metric.ball z0 r,
        HasDerivAt (fun z : ℂ => Complex.log (z - ((t u : ℝ) : ℂ)))
          (z - ((t u : ℝ) : ℂ))⁻¹ z := by
    filter_upwards [] with u hu z hz
    have hmem := sub_quantile_mem_slitPlane hAc hc1 (hballU z hz)
      (Set.uIoc_subset_uIcc hu)
    have hlog := Complex.hasDerivAt_log hmem
    have hsub : HasDerivAt (fun z : ℂ => z - ((t u : ℝ) : ℂ)) 1 z := by
      simpa using (hasDerivAt_id z).sub_const (((t u : ℝ) : ℂ))
    have hcomp := hlog.comp z hsub
    simpa [Function.comp_def, mul_one] using hcomp
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun z : ℂ => fun u : ℝ => Complex.log (z - ((t u : ℝ) : ℂ)))
    (F' := fun z : ℂ => fun u : ℝ => (z - ((t u : ℝ) : ℂ))⁻¹)
    (x₀ := z0) (s := Metric.ball z0 r)
    (bound := fun _ : ℝ => δ⁻¹)
    (Metric.ball_mem_nhds z0 hr) hF_meas hF_int hF'_meas hbound_fun
    intervalIntegrable_const hdiff
  exact hres.2

lemma domU_of_real {x : ℝ} (hx : 1 < x) : (x : ℂ) ∈ domU := by
  rw [domU, Set.mem_union]
  right
  change 1 < (x : ℂ).re
  simpa using hx

lemma isPreconnected_domU : IsPreconnected domU := by
  apply isPreconnected_of_forall (2 : ℂ)
  intro y hy
  rw [domU, Set.mem_union] at hy
  refine ⟨segment ℝ (2 : ℂ) y, ?_, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _,
    (convex_segment (2 : ℂ) y).isPreconnected⟩
  intro z hz
  rw [segment_eq_image₂] at hz
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hz_eq⟩ := hz
  have hzC : a • (2 : ℂ) + b • y = z := hz_eq
  have hz_im : z.im = b * y.im := by
    rw [← hzC]
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    norm_num
  have hz_re : z.re = a * 2 + b * y.re := by
    rw [← hzC]
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    norm_num
  rw [domU, Set.mem_union]
  rcases hy with him | hre
  · change 0 < y.im at him
    by_cases hb0 : b = 0
    · right
      change 1 < z.re
      rw [hz_re, hb0]
      have ha1 : a = 1 := by linarith
      linarith
    · left
      change 0 < z.im
      rw [hz_im]
      exact mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) him
  · change 1 < y.re at hre
    right
    change 1 < z.re
    by_cases hb0 : b = 0
    · rw [hz_re, hb0]
      have ha1 : a = 1 := by linarith
      linarith
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have h : b * y.re > b * 1 := mul_lt_mul_of_pos_left hre hbpos
      nlinarith [hz_re, h, ha, hab]

lemma Y_ofReal_eq_sqrt_Q {A c x : ℝ} (hAc : A < c) (hc1 : c < -1) (hx : 1 < x) :
    CD005Sqrt.Y A c (x : ℂ) = ((Real.sqrt (Q A c x) : ℝ) : ℂ) := by
  have hA : 0 ≤ x - A := by linarith
  have hc : 0 ≤ x - c := by linarith
  have h1 : 0 ≤ x - 1 := by linarith
  have hm1 : 0 ≤ x - (-1 : ℝ) := by linarith
  have eA : (x : ℂ) - (A : ℂ) = ((x - A : ℝ) : ℂ) := by push_cast; ring
  have ec : (x : ℂ) - (c : ℂ) = ((x - c : ℝ) : ℂ) := by push_cast; ring
  have e1 : (x : ℂ) - (1 : ℂ) = ((x - 1 : ℝ) : ℂ) := by push_cast; ring
  have em1 : (x : ℂ) - (-1 : ℂ) = ((x - (-1) : ℝ) : ℂ) := by push_cast; ring
  have hprod : Real.sqrt (Q A c x) =
      Real.sqrt (x - A) * Real.sqrt (x - c) * Real.sqrt (x - 1) * Real.sqrt (x + 1) := by
    have hQ : Q A c x = (x - A) * (x - c) * (x - 1) * (x + 1) := by dsimp [Q]; ring
    rw [hQ, show (x - A) * (x - c) * (x - 1) * (x + 1) =
      ((x - A) * (x - c)) * ((x - 1) * (x + 1)) by ring]
    rw [Real.sqrt_mul' ((x - A) * (x - c)) (by positivity : 0 ≤ (x - 1) * (x + 1))]
    rw [Real.sqrt_mul' (x - A) hc]
    rw [Real.sqrt_mul' (x - 1) (by linarith : 0 ≤ x + 1)]
    ring
  dsimp [CD005Sqrt.Y]
  rw [eA, ec, e1, em1, complex_sqrt_ofReal_nonneg hA,
    complex_sqrt_ofReal_nonneg hc, complex_sqrt_ofReal_nonneg h1,
    complex_sqrt_ofReal_nonneg hm1]
  rw [hprod]
  have hplus : x - (-1 : ℝ) = x + 1 := by ring
  rw [hplus]
  push_cast
  ring

lemma cLogPot_ofReal_eq {A c : ℝ} (hAc : A < c) (hc1 : c < -1) {x : ℝ} (hx : 1 < x) :
    cLogPot A c hAc hc1 (x : ℂ) = (globalLogPotential A c x : ℂ) := by
  have hM := CD005Cauchy.condenserMass_eq_one hAc hc1
  have h1 : cLogPot A c hAc hc1 (x : ℂ) =
      ∫ u in (0 : ℝ)..1, ((Real.log |x - globalQuantile hAc hc1 u| : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u hu
    have huIcc := Set.uIoc_subset_uIcc hu
    have ht := globalQuantile_mem_Icc hAc hc1 huIcc
    have hpos : 0 < x - globalQuantile hAc hc1 u := by linarith [ht.2]
    have hcast : (x : ℂ) - ((globalQuantile hAc hc1 u : ℝ) : ℂ) =
        ((x - globalQuantile hAc hc1 u : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_log hpos.le, abs_of_pos hpos]
  have h3 : (∫ u in (0 : ℝ)..1, Real.log |x - globalQuantile hAc hc1 u|) =
      globalLogPotential A c x :=
    global_quantile_log_integral_of_one_lt_of_mass_one hAc hc1 hM hx
  rw [h1]
  rw [intervalIntegral.integral_ofReal]
  rw [h3]

lemma cCauchy_ofReal_eq_algF {A c : ℝ} (hAc : A < c) (hc1 : c < -1) {x : ℝ} (hx : 1 < x) :
    cCauchy A c hAc hc1 (x : ℂ) = algF A c (x : ℂ) := by
  have hdom := domU_of_real hx
  have hder1 : HasDerivAt (fun y : ℝ => cLogPot A c hAc hc1 (y : ℂ))
      (cCauchy A c hAc hc1 (x : ℂ)) x :=
    (hasDerivAt_cLogPot hAc hc1 hdom).comp_ofReal
  have hev : (fun y : ℝ => cLogPot A c hAc hc1 (y : ℂ)) =ᶠ[𝓝 x]
      (fun y : ℝ => (globalLogPotential A c y : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact cLogPot_ofReal_eq hAc hc1 hy
  have hder2 : HasDerivAt (fun y : ℝ => (globalLogPotential A c y : ℂ))
      (cCauchy A c hAc hc1 (x : ℂ)) x :=
    hder1.congr_of_eventuallyEq hev.symm
  have hlogder : HasDerivAt (globalLogPotential A c) (cauchyTransform A c x) x := by
    have h := hasDerivAt_logPotential_exterior_right hAc hc1 hx
    have hfun : globalLogPotential A c = logPotential A c :=
      funext fun z => (logPotential_eq_globalLogPotential (A := A) (c := c) (z := z)).symm
    rw [hfun]
    exact h
  have hder3 : HasDerivAt (fun y : ℝ => (globalLogPotential A c y : ℂ))
      ((cauchyTransform A c x : ℝ) : ℂ) x := hlogder.ofReal_comp
  have huniq := hder2.unique hder3
  rw [huniq]
  have hct := (cauchyTransformIdentity hAc hc1).2.2.1 x hx
  rw [hct]
  dsimp [algF]
  rw [Y_ofReal_eq_sqrt_Q hAc hc1 hx]
  push_cast
  ring

lemma Y_ne_zero_domU {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {z : ℂ} (hz : z ∈ domU) : CD005Sqrt.Y A c z ≠ 0 := by
  rw [domU, Set.mem_union] at hz
  rcases hz with him | hre
  · change 0 < z.im at him
    exact Y_ne_zero_upper him
  · change 1 < z.re at hre
    have hA : z - (A : ℂ) ≠ 0 := by
      intro h; have hh := congrArg Complex.re h; simp at hh; linarith
    have hc : z - (c : ℂ) ≠ 0 := by
      intro h; have hh := congrArg Complex.re h; simp at hh; linarith
    have h1 : z - (1 : ℂ) ≠ 0 := by
      intro h; have hh := congrArg Complex.re h; simp at hh; linarith
    have hm1 : z - (-1 : ℂ) ≠ 0 := by
      intro h; have hh := congrArg Complex.re h; simp at hh; linarith
    dsimp [CD005Sqrt.Y]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (complex_sqrt_ne_zero hA) (complex_sqrt_ne_zero hc))
      (complex_sqrt_ne_zero h1)) (complex_sqrt_ne_zero hm1)

lemma algF_differentiableAt {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {z : ℂ} (hz : z ∈ domU) : DifferentiableAt ℂ (algF A c) z := by
  rw [domU, Set.mem_union] at hz
  have hY : DifferentiableAt ℂ (CD005Sqrt.Y A c) z := by
    rcases hz with him | hre
    · change 0 < z.im at him
      have h := CD005Sqrt.differentiableAt_Y_upper (A := A) (c := c) him
      change DifferentiableAt ℂ (fun w : ℂ => Complex.sqrt (w - (A : ℂ)) *
        Complex.sqrt (w - (c : ℂ)) * Complex.sqrt (w - (1 : ℂ)) *
        Complex.sqrt (w - (-1 : ℂ))) z
      exact h
    · change 1 < z.re at hre
      exact CD005Cauchy.differentiableAt_Y_right hAc hc1 hre
  have hnum : DifferentiableAt ℂ (fun w : ℂ => w - (c : ℂ)) z :=
    differentiableAt_id.sub_const _
  exact hnum.div hY (Y_ne_zero_domU hAc hc1 (by
    rw [domU, Set.mem_union]; exact hz.elim Or.inl Or.inr))

lemma algF_differentiableOn {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    DifferentiableOn ℂ (algF A c) domU :=
  fun _ hz => (algF_differentiableAt hAc hc1 hz).differentiableWithinAt

lemma cLogPot_differentiableOn {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    DifferentiableOn ℂ (cLogPot A c hAc hc1) domU :=
  fun _ hz => (hasDerivAt_cLogPot hAc hc1 hz).differentiableAt.differentiableWithinAt

lemma deriv_cLogPot_eq_cCauchy {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {z : ℂ} (hz : z ∈ domU) :
    deriv (cLogPot A c hAc hc1) z = cCauchy A c hAc hc1 z :=
  (hasDerivAt_cLogPot hAc hc1 hz).deriv

lemma frequently_deriv_cLogPot_eq_algF {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    ∃ᶠ z : ℂ in 𝓝[≠] (2 : ℂ),
      deriv (cLogPot A c hAc hc1) z = algF A c z := by
  rw [Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhdsWithin_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  have hpos : 0 < ε / 2 := by linarith
  have hxgt : 1 < 2 + ε / 2 := by linarith
  let x : ℝ := 2 + ε / 2
  have hxball : (x : ℂ) ∈ Metric.ball (2 : ℂ) ε := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsub : (x : ℂ) - (2 : ℂ) = ((ε / 2 : ℝ) : ℂ) := by
      simp only [x]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    linarith
  have hxne : (x : ℂ) ≠ (2 : ℂ) := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.ofReal_re] at hh
    dsimp [x] at hh
    linarith
  refine ⟨(x : ℂ), hball ⟨hxball, hxne⟩, ?_⟩
  rw [deriv_cLogPot_eq_cCauchy hAc hc1 (domU_of_real hxgt)]
  exact cCauchy_ofReal_eq_algF hAc hc1 hxgt

/-- Identity theorem on the `domU` domain: the quantile Cauchy transform equals
the algebraic kernel `(z-c)/Y(z)`. -/
theorem cCauchy_eq_algF {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {z : ℂ} (hz : z ∈ domU) :
    cCauchy A c hAc hc1 z = algF A c z := by
  have hQdiff : DifferentiableOn ℂ (deriv (cLogPot A c hAc hc1)) domU :=
    (cLogPot_differentiableOn hAc hc1).deriv isOpen_domU
  have hFdiff : DifferentiableOn ℂ (algF A c) domU := algF_differentiableOn hAc hc1
  have hQan : AnalyticOnNhd ℂ (deriv (cLogPot A c hAc hc1)) domU :=
    hQdiff.analyticOnNhd isOpen_domU
  have hFan : AnalyticOnNhd ℂ (algF A c) domU :=
    hFdiff.analyticOnNhd isOpen_domU
  have h2 : (2 : ℂ) ∈ domU := by
    rw [domU, Set.mem_union]; right; norm_num
  have hEqOn := hQan.eqOn_of_preconnected_of_frequently_eq hFan
    isPreconnected_domU h2 (frequently_deriv_cLogPot_eq_algF hAc hc1)
  have hz' := hEqOn hz
  rw [← deriv_cLogPot_eq_cCauchy hAc hc1 hz]
  exact hz'

lemma one_sub_leftFraction {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    1 - leftFraction A c = rightPlateMass A c / condenserMass A c := by
  have hM : leftPlateMass A c + rightPlateMass A c ≠ 0 := by
    have h := (condenserMass_pos hAc hc1).ne'
    simpa [condenserMass] using h
  dsimp [leftFraction, condenserMass]
  field_simp [hM]
  ring

lemma globalQuantile_leftFraction_mul {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    globalQuantile hAc hc1 (leftFraction A c * v) =
      (normalizedLeftCdfBranch hAc hc1).inverse v := by
  have hp0 : 0 < leftFraction A c := leftFraction_pos hAc hc1
  have hpv_le : leftFraction A c * v ≤ leftFraction A c := by
    nlinarith [hv.2, hp0]
  rw [globalQuantile_of_le hAc hc1 hpv_le]
  let x := (normalizedLeftCdfBranch hAc hc1).inverse v
  have hv' : v ∈ Set.Icc (normalizedLeftCdf A c A) (normalizedLeftCdf A c c) := by
    rw [normalizedLeftCdf_apply_left, normalizedLeftCdf_apply_right hAc hc1]
    exact hv
  have hx := (normalizedLeftCdfBranch hAc hc1).inverse_mem hv'
  have hval := (normalizedLeftCdfBranch hAc hc1).apply_inverse hv'
  have hglc : globalLeftCdf A c x = leftFraction A c * v := by
    have h1 : leftCdf A c x = v * leftPlateMass A c := by
      dsimp [normalizedLeftCdf] at hval
      field_simp [(leftPlateMass_pos hAc hc1).ne'] at hval
      linarith
    dsimp [globalLeftCdf, leftFraction]
    rw [h1]
    field_simp [(condenserMass_pos hAc hc1).ne']
  have hinv := (globalLeftCdfBranch hAc hc1).inverse_apply hx
  rw [hglc] at hinv
  exact hinv

lemma globalQuantile_rightFraction {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    globalQuantile hAc hc1 (leftFraction A c + (1 - leftFraction A c) * v) =
      (normalizedRightCdfBranch hAc hc1).inverse v := by
  have hp1 : leftFraction A c < 1 := leftFraction_lt_one hAc hc1
  have hq : 0 < 1 - leftFraction A c := by linarith
  have hgt : leftFraction A c < leftFraction A c + (1 - leftFraction A c) * v := by
    nlinarith
  rw [globalQuantile_of_not_le hAc hc1 (not_le.mpr hgt)]
  let x := (normalizedRightCdfBranch hAc hc1).inverse v
  have hv' : v ∈ Set.Icc (normalizedRightCdf A c (-1)) (normalizedRightCdf A c 1) := by
    rw [normalizedRightCdf_apply_left, normalizedRightCdf_apply_right hAc hc1]
    exact ⟨hv0.le, hv1⟩
  have hx := (normalizedRightCdfBranch hAc hc1).inverse_mem hv'
  have hval := (normalizedRightCdfBranch hAc hc1).apply_inverse hv'
  have h1 : rightCdf A c x = v * rightPlateMass A c := by
    dsimp [normalizedRightCdf] at hval
    field_simp [(rightPlateMass_pos hAc hc1).ne'] at hval
    linarith
  have hglc : globalRightCdf A c x = leftFraction A c + (1 - leftFraction A c) * v := by
    dsimp [globalRightCdf]
    rw [h1, one_sub_leftFraction hAc hc1]
    dsimp [leftFraction]
    field_simp [(condenserMass_pos hAc hc1).ne']
  have hinv := (globalRightCdfBranch hAc hc1).inverse_apply hx
  rw [hglc] at hinv
  exact hinv

/-- The continuous extension of the real part of the complex quantile log
potential to the whole complex plane, built from the two normalized plate
quantiles. -/
noncomputable def rawPotential (A c : ℝ) (hAc : A < c) (hc1 : c < -1) (z : ℂ) : ℝ :=
  leftFraction A c *
      (∫ u in (0 : ℝ)..1,
        Real.log ‖z - (((normalizedLeftCdfBranch hAc hc1).inverse u : ℝ) : ℂ)‖) +
    (1 - leftFraction A c) *
      (∫ u in (0 : ℝ)..1,
        Real.log ‖z - (((normalizedRightCdfBranch hAc hc1).inverse u : ℝ) : ℂ)‖)

lemma continuous_rawPotential {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Continuous (rawPotential A c hAc hc1) := by
  have hL := CD005Quantile.continuous_raw_potential_plate_complex
    (normalizedLeftQuantileSpec hAc hc1) hAc.le
    (normalizedLeft_inverse_zero hAc hc1) (normalizedLeft_inverse_one hAc hc1)
    (normalizedLeft_onto hAc hc1)
  have hR := CD005Quantile.continuous_raw_potential_plate_complex
    (normalizedRightQuantileSpec hAc hc1) (by norm_num : (-1 : ℝ) ≤ 1)
    (normalizedRight_inverse_zero hAc hc1) (normalizedLeft_inverse_one' hAc hc1)
    (normalizedRight_onto hAc hc1)
  unfold rawPotential
  exact (hL.const_mul _).add (hR.const_mul _)

lemma intervalIntegrable_log_sub_quantile_complex {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {z : ℂ} (hz : z ∈ domU) :
    IntervalIntegrable
      (fun u : ℝ => Complex.log (z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)))
      volume (0 : ℝ) 1 := by
  obtain ⟨r, hr, δ, hδ, hsep⟩ := domU_mem_quantile_sep hAc hc1 hz
  obtain ⟨r2, hr2, B, hB, hbound⟩ := domU_mem_quantile_bound hAc hc1 hz
  have hzmem : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hzmem2 : z ∈ Metric.ball z r2 := Metric.mem_ball_self hr2
  have hC : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖Complex.log (z - ((globalQuantile hAc hc1 u : ℝ) : ℂ))‖ ≤
        |Real.log δ| + |Real.log B| + π := by
    intro u hu
    exact norm_complex_log_le hδ hB (hsep z hzmem u hu) (hbound z hzmem2 u hu)
  have hconst : IntervalIntegrable (fun _ : ℝ => |Real.log δ| + |Real.log B| + π)
      volume (0 : ℝ) 1 := intervalIntegrable_const
  refine hconst.mono_fun' (aestronglyMeasurable_log_sub_quantile hAc hc1 z) ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono ?_
  intro u hu
  exact hC u (Set.uIoc_subset_uIcc hu)

lemma intervalIntegrable_log_norm_sub_quantile {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {z : ℂ} (hz : z ∈ domU) :
    IntervalIntegrable
      (fun u : ℝ => Real.log ‖z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)‖)
      volume (0 : ℝ) 1 := by
  obtain ⟨r, hr, δ, hδ, hsep⟩ := domU_mem_quantile_sep hAc hc1 hz
  obtain ⟨r2, hr2, B, hB, hbound⟩ := domU_mem_quantile_bound hAc hc1 hz
  have hzmem : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hzmem2 : z ∈ Metric.ball z r2 := Metric.mem_ball_self hr2
  have hsub : AEMeasurable
      (fun u : ℝ => z - ((globalQuantile hAc hc1 u : ℝ) : ℂ))
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    aemeasurable_const.sub
      (Complex.measurable_ofReal.comp_aemeasurable (aemeasurable_quantile_uIoc hAc hc1))
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => Real.log ‖z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)‖)
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    (hsub.norm.log).aestronglyMeasurable
  have hC : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖Real.log ‖z - ((globalQuantile hAc hc1 u : ℝ) : ℂ)‖‖ ≤
        |Real.log δ| + |Real.log B| + π := by
    intro u hu
    have h1 := norm_complex_log_le hδ hB (hsep z hzmem u hu) (hbound z hzmem2 u hu)
    have h2 : |(Complex.log (z - ((globalQuantile hAc hc1 u : ℝ) : ℂ))).re| ≤
        ‖Complex.log (z - ((globalQuantile hAc hc1 u : ℝ) : ℂ))‖ :=
      Complex.abs_re_le_norm _
    rw [Complex.log_re] at h2
    rw [Real.norm_eq_abs]
    exact h2.trans h1
  have hconst : IntervalIntegrable (fun _ : ℝ => |Real.log δ| + |Real.log B| + π)
      volume (0 : ℝ) 1 := intervalIntegrable_const
  refine hconst.mono_fun' hmeas ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono ?_
  intro u hu
  exact hC u (Set.uIoc_subset_uIcc hu)

/-- On the upper half-plane, the real part of the complex quantile log
potential agrees with the continuous raw-potential extension. -/
lemma cLogPot_re_eq_rawPotential {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {z : ℂ} (hz : z ∈ domU) :
    (cLogPot A c hAc hc1 z).re = rawPotential A c hAc hc1 z := by
  let t := globalQuantile hAc hc1
  let f : ℝ → ℝ := fun u => Real.log ‖z - ((t u : ℝ) : ℂ)‖
  have hIntC := intervalIntegrable_log_sub_quantile_complex hAc hc1 hz
  have hIntR := intervalIntegrable_log_norm_sub_quantile hAc hc1 hz
  have hre : (cLogPot A c hAc hc1 z).re = ∫ u in (0 : ℝ)..1, f u := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hIntC
    simp only [Complex.reCLM_apply] at hcomm
    dsimp [cLogPot]
    rw [← hcomm]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp [f, t]
    exact Complex.log_re _
  rw [hre]
  let p := leftFraction A c
  have hp0 : 0 ≤ p := leftFraction_nonneg hAc hc1
  have hp1 : p ≤ 1 := leftFraction_le_one hAc hc1
  have hLint : IntervalIntegrable f volume (0 : ℝ) p := by
    refine hIntR.mono_set ?_
    rw [Set.uIcc_of_le hp0, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc le_rfl hp1
  have hRint : IntervalIntegrable f volume p (1 : ℝ) := by
    refine hIntR.mono_set ?_
    rw [Set.uIcc_of_le hp1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc hp0 le_rfl
  have hsplit : (∫ u in (0 : ℝ)..p, f u) + (∫ u in p..1, f u) =
      ∫ u in (0 : ℝ)..1, f u :=
    intervalIntegral.integral_add_adjacent_intervals hLint hRint
  have hpne : p ≠ 0 := (leftFraction_pos hAc hc1).ne'
  have hcompL := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := 1) (c := p) (f := f) hpne
  have hleft_eq : (∫ u in (0 : ℝ)..p, f u) =
      p * (∫ v in (0 : ℝ)..1, f (p * v)) := by
    rw [show p * (0 : ℝ) = 0 by ring, show p * (1 : ℝ) = p by ring] at hcompL
    rw [smul_eq_mul] at hcompL
    have hmul := congrArg (fun x : ℝ => p * x) hcompL
    rw [← mul_assoc, mul_inv_cancel₀ hpne, one_mul] at hmul
    exact hmul.symm
  have hleft_val : (∫ v in (0 : ℝ)..1, f (p * v)) =
      ∫ u in (0 : ℝ)..1,
        Real.log ‖z - (((normalizedLeftCdfBranch hAc hc1).inverse u : ℝ) : ℂ)‖ := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
    dsimp [f, t]
    rw [globalQuantile_leftFraction_mul hAc hc1 hv]
  have hqpos : 0 < 1 - p := by linarith [leftFraction_lt_one hAc hc1]
  have hqne : (1 - p) ≠ 0 := hqpos.ne'
  have hcompR := intervalIntegral.integral_comp_mul_add
    (a := (0 : ℝ)) (b := 1) (c := 1 - p) (d := p) (f := f) hqne
  have hright_eq : (∫ u in p..(1 : ℝ), f u) =
      (1 - p) * (∫ v in (0 : ℝ)..1, f ((1 - p) * v + p)) := by
    rw [show (1 - p) * (0 : ℝ) + p = p by ring,
      show (1 - p) * (1 : ℝ) + p = 1 by ring] at hcompR
    rw [smul_eq_mul] at hcompR
    have hmul := congrArg (fun x : ℝ => (1 - p) * x) hcompR
    rw [← mul_assoc, mul_inv_cancel₀ hqne, one_mul] at hmul
    exact hmul.symm
  have hright_val : (∫ v in (0 : ℝ)..1, f ((1 - p) * v + p)) =
      ∫ u in (0 : ℝ)..1,
        Real.log ‖z - (((normalizedRightCdfBranch hAc hc1).inverse u : ℝ) : ℂ)‖ := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v hv
    have hv' : v ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
      exact hv
    have hpos : 0 < v := hv'.1
    have hle : v ≤ 1 := hv'.2
    have harg : (1 - p) * v + p = leftFraction A c + (1 - leftFraction A c) * v := by
      dsimp [p]; ring
    dsimp [f, t]
    rw [harg, globalQuantile_rightFraction hAc hc1 hpos hle]
  calc ∫ u in (0 : ℝ)..1, f u
      = (∫ u in (0 : ℝ)..p, f u) + (∫ u in p..(1 : ℝ), f u) := hsplit.symm
    _ = p * (∫ v in (0 : ℝ)..1, f (p * v)) +
          (1 - p) * (∫ v in (0 : ℝ)..1, f ((1 - p) * v + p)) := by
        rw [hleft_eq, hright_eq]
    _ = p * (∫ u in (0 : ℝ)..1,
          Real.log ‖z - (((normalizedLeftCdfBranch hAc hc1).inverse u : ℝ) : ℂ)‖) +
          (1 - p) * (∫ u in (0 : ℝ)..1,
          Real.log ‖z - (((normalizedRightCdfBranch hAc hc1).inverse u : ℝ) : ℂ)‖) := by
        rw [hleft_val, hright_val]
    _ = rawPotential A c hAc hc1 z := by
        dsimp [rawPotential, p]

lemma norm_real_sub_real (x y : ℝ) : ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

lemma globalQuantile_onto_left {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x : ℝ} (hxA : A < x) (hxc : x < c) :
    ∃ u0 ∈ Set.Icc (0 : ℝ) 1, globalQuantile hAc hc1 u0 = x := by
  let u0 := globalCdf A c x
  have hxle : x ≤ c := hxc.le
  have hcdf : u0 = globalLeftCdf A c x := by
    dsimp [u0, globalCdf]
    rw [ite_eq_left hxle]
  have hu0_le_p : u0 ≤ leftFraction A c := by
    rw [hcdf]
    have hmono := (globalLeftCdfBranch hAc hc1).hmono
    have hxmem : x ∈ Set.Icc A c := ⟨hxA.le, hxle⟩
    have hcmem : c ∈ Set.Icc A c := ⟨hAc.le, le_rfl⟩
    have := hmono hxmem hcmem hxle
    simpa [globalLeftCdf_apply_right] using this
  refine ⟨u0, ⟨?_, ?_⟩, ?_⟩
  · rw [hcdf]
    have hmem := (globalLeftCdfBranch hAc hc1).apply_mem ⟨hxA.le, hxle⟩
    have h0 : globalLeftCdf A c A = 0 := globalLeftCdf_apply_left
    simpa [h0] using hmem.1
  · rw [hcdf]
    have hmem := (globalLeftCdfBranch hAc hc1).apply_mem ⟨hxA.le, hxle⟩
    have h1 : globalLeftCdf A c c = leftFraction A c := globalLeftCdf_apply_right
    have hle : globalLeftCdf A c x ≤ leftFraction A c := by simpa [h1] using hmem.2
    exact hle.trans (leftFraction_le_one hAc hc1)
  · rw [globalQuantile_of_le hAc hc1 hu0_le_p]
    rw [hcdf]
    exact (globalLeftCdfBranch hAc hc1).inverse_apply ⟨hxA.le, hxle⟩

lemma globalQuantile_onto_right {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    ∃ u0 ∈ Set.Icc (0 : ℝ) 1, globalQuantile hAc hc1 u0 = x := by
  let u0 := globalCdf A c x
  have hxc : ¬ x ≤ c := by linarith
  have hcdf : u0 = globalRightCdf A c x := by
    dsimp [u0, globalCdf]
    rw [ite_eq_right hxc]
  have hp_lt : leftFraction A c < u0 := by
    rw [hcdf, globalRightCdf, lt_div_iff₀ (condenserMass_pos hAc hc1)]
    have hprod : leftFraction A c * condenserMass A c = leftPlateMass A c := by
      dsimp [leftFraction]
      field_simp [(condenserMass_pos hAc hc1).ne']
    rw [hprod]
    have hstrict := strictMonoOn_rightCdf hAc hc1
    have h := hstrict (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
      (show x ∈ Set.Icc (-1 : ℝ) 1 from ⟨hx1.le, hx2.le⟩) hx1
    have hzero : rightCdf A c (-1) = 0 := by simp [rightCdf]
    linarith
  refine ⟨u0, ⟨?_, ?_⟩, ?_⟩
  · rw [hcdf]
    have hmem := (globalRightCdfBranch hAc hc1).apply_mem
      (show x ∈ Set.Icc (-1 : ℝ) 1 from ⟨hx1.le, hx2.le⟩)
    have h0 : globalRightCdf A c (-1) = leftFraction A c := globalRightCdf_apply_left
    have hlow : leftFraction A c ≤ globalRightCdf A c x := by simpa [h0] using hmem.1
    exact (leftFraction_pos hAc hc1).le.trans hlow
  · rw [hcdf]
    have hmem := (globalRightCdfBranch hAc hc1).apply_mem
      (show x ∈ Set.Icc (-1 : ℝ) 1 from ⟨hx1.le, hx2.le⟩)
    have h1 : globalRightCdf A c 1 = 1 := globalRightCdf_apply_right hAc hc1
    simpa [h1] using hmem.2
  · rw [globalQuantile_of_not_le hAc hc1 (not_le.mpr hp_lt)]
    rw [hcdf]
    exact (globalRightCdfBranch hAc hc1).inverse_apply ⟨hx1.le, hx2.le⟩

lemma rawPotential_ofReal_eq_integral {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x : ℝ}
    (hInt : IntervalIntegrable
      (fun u => Real.log |x - globalQuantile hAc hc1 u|) volume (0 : ℝ) 1) :
    rawPotential A c hAc hc1 (x : ℂ) =
      ∫ u in (0 : ℝ)..1, Real.log |x - globalQuantile hAc hc1 u| := by
  let t := globalQuantile hAc hc1
  let f : ℝ → ℝ := fun u => Real.log |x - t u|
  let p := leftFraction A c
  have hp0 : 0 ≤ p := leftFraction_nonneg hAc hc1
  have hp1 : p ≤ 1 := leftFraction_le_one hAc hc1
  have hLint : IntervalIntegrable f volume (0 : ℝ) p := by
    refine hInt.mono_set ?_
    rw [Set.uIcc_of_le hp0, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc le_rfl hp1
  have hRint : IntervalIntegrable f volume p (1 : ℝ) := by
    refine hInt.mono_set ?_
    rw [Set.uIcc_of_le hp1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc hp0 le_rfl
  have hsplit : (∫ u in (0 : ℝ)..p, f u) + (∫ u in p..1, f u) =
      ∫ u in (0 : ℝ)..1, f u :=
    intervalIntegral.integral_add_adjacent_intervals hLint hRint
  have hpne : p ≠ 0 := (leftFraction_pos hAc hc1).ne'
  have hcompL := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := 1) (c := p) (f := f) hpne
  have hleft_eq : (∫ u in (0 : ℝ)..p, f u) =
      p * (∫ v in (0 : ℝ)..1, f (p * v)) := by
    rw [show p * (0 : ℝ) = 0 by ring, show p * (1 : ℝ) = p by ring] at hcompL
    rw [smul_eq_mul] at hcompL
    have hmul := congrArg (fun y : ℝ => p * y) hcompL
    rw [← mul_assoc, mul_inv_cancel₀ hpne, one_mul] at hmul
    exact hmul.symm
  have hleft_val : (∫ v in (0 : ℝ)..1, f (p * v)) =
      ∫ u in (0 : ℝ)..1,
        Real.log ‖(x : ℂ) - (((normalizedLeftCdfBranch hAc hc1).inverse u : ℝ) : ℂ)‖ := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
    dsimp [f, t]
    rw [globalQuantile_leftFraction_mul hAc hc1 hv]
    rw [norm_real_sub_real]
  have hqpos : 0 < 1 - p := by linarith [leftFraction_lt_one hAc hc1]
  have hqne : (1 - p) ≠ 0 := hqpos.ne'
  have hcompR := intervalIntegral.integral_comp_mul_add
    (a := (0 : ℝ)) (b := 1) (c := 1 - p) (d := p) (f := f) hqne
  have hright_eq : (∫ u in p..(1 : ℝ), f u) =
      (1 - p) * (∫ v in (0 : ℝ)..1, f ((1 - p) * v + p)) := by
    rw [show (1 - p) * (0 : ℝ) + p = p by ring,
      show (1 - p) * (1 : ℝ) + p = 1 by ring] at hcompR
    rw [smul_eq_mul] at hcompR
    have hmul := congrArg (fun y : ℝ => (1 - p) * y) hcompR
    rw [← mul_assoc, mul_inv_cancel₀ hqne, one_mul] at hmul
    exact hmul.symm
  have hright_val : (∫ v in (0 : ℝ)..1, f ((1 - p) * v + p)) =
      ∫ u in (0 : ℝ)..1,
        Real.log ‖(x : ℂ) - (((normalizedRightCdfBranch hAc hc1).inverse u : ℝ) : ℂ)‖ := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v hv
    have hv' : v ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
      exact hv
    have hpos : 0 < v := hv'.1
    have hle : v ≤ 1 := hv'.2
    have harg : (1 - p) * v + p = leftFraction A c + (1 - leftFraction A c) * v := by
      dsimp [p]; ring
    dsimp [f, t]
    rw [harg, globalQuantile_rightFraction hAc hc1 hpos hle]
    rw [norm_real_sub_real]
  calc rawPotential A c hAc hc1 (x : ℂ)
      = p * (∫ u in (0 : ℝ)..1,
          Real.log ‖(x : ℂ) - (((normalizedLeftCdfBranch hAc hc1).inverse u : ℝ) : ℂ)‖) +
        (1 - p) * (∫ u in (0 : ℝ)..1,
          Real.log ‖(x : ℂ) - (((normalizedRightCdfBranch hAc hc1).inverse u : ℝ) : ℂ)‖) := by
        dsimp [rawPotential, p]
    _ = p * (∫ v in (0 : ℝ)..1, f (p * v)) +
          (1 - p) * (∫ v in (0 : ℝ)..1, f ((1 - p) * v + p)) := by
        rw [hleft_val, hright_val]
    _ = (∫ u in (0 : ℝ)..p, f u) + (∫ u in p..(1 : ℝ), f u) := by
        rw [hleft_eq, hright_eq]
    _ = ∫ u in (0 : ℝ)..1, f u := hsplit

lemma rawPotential_ofReal_eq_glp {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x u0 : ℝ} (hu0 : u0 ∈ Set.Icc (0 : ℝ) 1)
    (hx : x = globalQuantile hAc hc1 u0) :
    rawPotential A c hAc hc1 (x : ℂ) = globalLogPotential A c x := by
  have hM := CD005Cauchy.condenserMass_eq_one hAc hc1
  have hInt0 := (globalQuantileSpec hAc hc1).intervalIntegrable_log_distance hu0
  have hInt : IntervalIntegrable
      (fun u => Real.log |x - globalQuantile hAc hc1 u|) volume (0 : ℝ) 1 := by
    rw [hx]
    exact hInt0
  rw [rawPotential_ofReal_eq_integral hAc hc1 hInt]
  rw [hx]
  exact global_quantile_log_integral_of_mass_one hAc hc1 hM hu0 rfl

lemma uIcc_between {x0 x t : ℝ} (ht : t ∈ Set.uIcc x0 x) :
    min x0 x ≤ t ∧ t ≤ max x0 x := by
  rcases le_total x0 x with h | h
  · rw [Set.uIcc_of_le h] at ht
    exact ⟨by simpa [min_eq_left h] using ht.1, by simpa [max_eq_right h] using ht.2⟩
  · rw [Set.uIcc_comm x0 x, Set.uIcc_of_le h] at ht
    exact ⟨by simpa [min_eq_right h] using ht.1, by simpa [max_eq_left h] using ht.2⟩

lemma abs_between_le {x0 x t : ℝ} (hmin : min x0 x ≤ t) (hmax : t ≤ max x0 x) :
    |t| ≤ |x0| + |x| := by
  apply abs_le.mpr
  constructor
  · have h1 : -|x0| ≤ x0 := neg_abs_le x0
    have h2 : -|x| ≤ x := neg_abs_le x
    have h3 : min x0 x = x0 ∨ min x0 x = x := min_choice x0 x
    have h4 : -(|x0| + |x|) ≤ min x0 x := by
      rcases h3 with h | h <;> rw [h] <;> linarith [abs_nonneg x0, abs_nonneg x]
    linarith
  · have h1 : x0 ≤ |x0| := le_abs_self x0
    have h2 : x ≤ |x| := le_abs_self x
    have h3 : max x0 x = x0 ∨ max x0 x = x := max_choice x0 x
    have h4 : max x0 x ≤ |x0| + |x| := by
      rcases h3 with h | h <;> rw [h] <;> linarith [abs_nonneg x0, abs_nonneg x]
    linarith

lemma norm_Y_eq (A c : ℝ) (z : ℂ) :
    ‖CD005Sqrt.Y A c z‖ =
      Real.sqrt ‖z - (A : ℂ)‖ * Real.sqrt ‖z - (c : ℂ)‖ *
        Real.sqrt ‖z - (1 : ℂ)‖ * Real.sqrt ‖z - (-1 : ℂ)‖ := by
  dsimp [CD005Sqrt.Y]
  rw [norm_mul, norm_mul, norm_mul]
  rw [CD005Cauchy.norm_sqrt, CD005Cauchy.norm_sqrt,
    CD005Cauchy.norm_sqrt, CD005Cauchy.norm_sqrt]

lemma norm_sub_real_of_im (t ε r : ℝ) :
    |t - r| ≤ ‖(t : ℂ) + (ε : ℂ) * Complex.I - (r : ℂ)‖ := by
  have hre : ((t : ℂ) + (ε : ℂ) * Complex.I - (r : ℂ)).re = t - r := by simp
  have h := Complex.abs_re_le_norm ((t : ℂ) + (ε : ℂ) * Complex.I - (r : ℂ))
  rwa [hre] at h

lemma norm_add_I_le (t ε : ℝ) (hε : 0 ≤ ε) :
    ‖(t : ℂ) + (ε : ℂ) * Complex.I‖ ≤ |t| + ε := by
  have h1 : ‖(t : ℂ)‖ = |t| := by simp
  have h2 : ‖(ε : ℂ) * Complex.I‖ = ε := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hε]
  calc ‖(t : ℂ) + (ε : ℂ) * Complex.I‖ ≤ ‖(t : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |t| + ε := by rw [h1, h2]

lemma norm_algF_le_right {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x0 x : ℝ} (hx0a : -1 < x0) (hx0b : x0 < 1) (hxa : -1 < x) (hxb : x < 1) :
    ∃ C > 0, ∀ t ∈ Set.uIcc x0 x, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ C := by
  let m := min x0 x
  let M := max x0 x
  have hm1 : 0 < m + 1 := by
    have h : m = x0 ∨ m = x := min_choice x0 x
    rcases h with h | h <;> rw [h] <;> linarith
  have h1M : 0 < 1 - M := by
    have h : M = x0 ∨ M = x := max_choice x0 x
    rcases h with h | h <;> rw [h] <;> linarith
  have hmA : 0 < m - A := by
    have h : m = x0 ∨ m = x := min_choice x0 x
    rcases h with h | h <;> rw [h] <;> linarith
  have hmc : 0 < m - c := by
    have h : m = x0 ∨ m = x := min_choice x0 x
    rcases h with h | h <;> rw [h] <;> linarith
  let δ : ℝ := min (min (m + 1) (1 - M)) (min (m - A) (m - c))
  have hδ : 0 < δ := lt_min (lt_min hm1 h1M) (lt_min hmA hmc)
  let B : ℝ := |x0| + |x| + |c| + 2
  have hB : 0 < B := by positivity
  refine ⟨B / δ ^ 2, by positivity, ?_⟩
  intro t ht ε hε0 hε1
  let z : ℂ := (t : ℂ) + (ε : ℂ) * Complex.I
  have hb := uIcc_between ht
  have hm_le : m ≤ t := hb.1
  have ht_le : t ≤ M := hb.2
  have hm_gt : -1 < m := by
    have h : m = x0 ∨ m = x := min_choice x0 x
    rcases h with h | h <;> rw [h] <;> linarith
  have hM_lt : M < 1 := by
    have h : M = x0 ∨ M = x := max_choice x0 x
    rcases h with h | h <;> rw [h] <;> linarith
  have hδ1 : δ ≤ m + 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 - M := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ m - A := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ m - c := (min_le_right _ _).trans (min_le_right _ _)
  have hlowA : δ ≤ ‖z - (A : ℂ)‖ := by
    have h := norm_sub_real_of_im t ε A
    dsimp [z] at h ⊢
    rw [abs_of_pos (by linarith [hmA])] at h
    linarith
  have hlowc : δ ≤ ‖z - (c : ℂ)‖ := by
    have h := norm_sub_real_of_im t ε c
    dsimp [z] at h ⊢
    rw [abs_of_pos (by linarith [hmc])] at h
    linarith
  have hlow1 : δ ≤ ‖z - (1 : ℂ)‖ := by
    have h := norm_sub_real_of_im t ε 1
    dsimp [z] at h ⊢
    rw [abs_of_neg (by linarith)] at h
    linarith
  have hlowm1 : δ ≤ ‖z - (-1 : ℂ)‖ := by
    have h := norm_sub_real_of_im t ε (-1)
    dsimp [z] at h ⊢
    simp only [Complex.ofReal_neg, Complex.ofReal_one] at h
    rw [show t - (-1 : ℝ) = t + 1 by ring, abs_of_pos (by linarith)] at h
    linarith
  have hYlb : δ ^ 2 ≤ ‖CD005Sqrt.Y A c z‖ := by
    rw [norm_Y_eq]
    have hA' : Real.sqrt δ ≤ Real.sqrt ‖z - (A : ℂ)‖ := Real.sqrt_le_sqrt hlowA
    have hc' : Real.sqrt δ ≤ Real.sqrt ‖z - (c : ℂ)‖ := Real.sqrt_le_sqrt hlowc
    have h1' : Real.sqrt δ ≤ Real.sqrt ‖z - (1 : ℂ)‖ := Real.sqrt_le_sqrt hlow1
    have hm1' : Real.sqrt δ ≤ Real.sqrt ‖z - (-1 : ℂ)‖ := Real.sqrt_le_sqrt hlowm1
    have hsq0 : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
    have h12 : Real.sqrt δ * Real.sqrt δ ≤
        Real.sqrt ‖z - (A : ℂ)‖ * Real.sqrt ‖z - (c : ℂ)‖ :=
      mul_le_mul hA' hc' hsq0 (Real.sqrt_nonneg _)
    have h34 : Real.sqrt δ * Real.sqrt δ ≤
        Real.sqrt ‖z - (1 : ℂ)‖ * Real.sqrt ‖z - (-1 : ℂ)‖ :=
      mul_le_mul h1' hm1' hsq0 (Real.sqrt_nonneg _)
    have h1234 := mul_le_mul h12 h34 (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc δ ^ 2 = (Real.sqrt δ * Real.sqrt δ) * (Real.sqrt δ * Real.sqrt δ) := by
          rw [Real.mul_self_sqrt hδ.le]; ring
      _ ≤ (Real.sqrt ‖z - (A : ℂ)‖ * Real.sqrt ‖z - (c : ℂ)‖) *
            (Real.sqrt ‖z - (1 : ℂ)‖ * Real.sqrt ‖z - (-1 : ℂ)‖) := h1234
      _ = Real.sqrt ‖z - (A : ℂ)‖ * Real.sqrt ‖z - (c : ℂ)‖ *
            Real.sqrt ‖z - (1 : ℂ)‖ * Real.sqrt ‖z - (-1 : ℂ)‖ := by ring
  have htabs : |t| ≤ |x0| + |x| := abs_between_le hb.1 hb.2
  have hnum : ‖z - (c : ℂ)‖ ≤ B := by
    calc ‖z - (c : ℂ)‖ ≤ ‖z‖ + ‖(c : ℂ)‖ := norm_sub_le _ _
      _ ≤ (|t| + ε) + |c| := by
          have h1 : ‖z‖ ≤ |t| + ε := by
            dsimp [z]; exact norm_add_I_le t ε hε0.le
          have hcabs : ‖(c : ℂ)‖ = |c| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
          linarith
      _ ≤ |x0| + |x| + |c| + 2 := by
          have hcpos := abs_nonneg c
          linarith [htabs, hε1]
  have hYpos : 0 < ‖CD005Sqrt.Y A c z‖ :=
    lt_of_lt_of_le (by positivity : 0 < δ ^ 2) hYlb
  calc ‖algF A c z‖ = ‖z - (c : ℂ)‖ / ‖CD005Sqrt.Y A c z‖ := by
        dsimp [algF]; rw [norm_div]
    _ ≤ B / δ ^ 2 := div_le_div₀ (by positivity : 0 ≤ B) hnum (by positivity) hYlb

lemma norm_algF_le_left {A c : ℝ} (_hAc : A < c) (hc1 : c < -1)
    {x0 x : ℝ} (hx0a : A < x0) (hx0b : x0 < c) (hxa : A < x) (hxb : x < c) :
    ∃ C > 0, ∀ t ∈ Set.uIcc x0 x, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ C := by
  let m := min x0 x
  let M := max x0 x
  have hmA : 0 < m - A := by
    have h : m = x0 ∨ m = x := min_choice x0 x
    rcases h with h | h <;> rw [h] <;> linarith
  have hcM : 0 < c - M := by
    have h : M = x0 ∨ M = x := max_choice x0 x
    rcases h with h | h <;> rw [h] <;> linarith
  have h1M : 0 < 1 - M := by
    have h : M = x0 ∨ M = x := max_choice x0 x
    rcases h with h | h <;> rw [h] <;> linarith
  have hmM : 0 < -1 - M := by
    have h : M = x0 ∨ M = x := max_choice x0 x
    rcases h with h | h <;> rw [h] <;> linarith
  let δ : ℝ := min (min (m - A) (c - M)) (min (1 - M) (-1 - M))
  have hδ : 0 < δ := lt_min (lt_min hmA hcM) (lt_min h1M hmM)
  let B : ℝ := |x0| + |x| + |c| + 2
  have hB : 0 < B := by positivity
  refine ⟨B / δ ^ 2, by positivity, ?_⟩
  intro t ht ε hε0 hε1
  let z : ℂ := (t : ℂ) + (ε : ℂ) * Complex.I
  have hb := uIcc_between ht
  have hm_le : m ≤ t := hb.1
  have ht_le : t ≤ M := hb.2
  have hδ1 : δ ≤ m - A := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ c - M := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ 1 - M := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ -1 - M := (min_le_right _ _).trans (min_le_right _ _)
  have hlowA : δ ≤ ‖z - (A : ℂ)‖ := by
    have h := norm_sub_real_of_im t ε A
    dsimp [z] at h ⊢
    rw [abs_of_pos (by linarith)] at h
    linarith
  have hlowc : δ ≤ ‖z - (c : ℂ)‖ := by
    have h := norm_sub_real_of_im t ε c
    dsimp [z] at h ⊢
    rw [abs_of_neg (by linarith)] at h
    linarith
  have hlow1 : δ ≤ ‖z - (1 : ℂ)‖ := by
    have h := norm_sub_real_of_im t ε 1
    dsimp [z] at h ⊢
    rw [abs_of_neg (by linarith)] at h
    linarith
  have hlowm1 : δ ≤ ‖z - (-1 : ℂ)‖ := by
    have h := norm_sub_real_of_im t ε (-1)
    dsimp [z] at h ⊢
    simp only [Complex.ofReal_neg, Complex.ofReal_one] at h
    rw [show t - (-1 : ℝ) = t + 1 by ring, abs_of_neg (by linarith)] at h
    linarith
  have hYlb : δ ^ 2 ≤ ‖CD005Sqrt.Y A c z‖ := by
    rw [norm_Y_eq]
    have hA' : Real.sqrt δ ≤ Real.sqrt ‖z - (A : ℂ)‖ := Real.sqrt_le_sqrt hlowA
    have hc' : Real.sqrt δ ≤ Real.sqrt ‖z - (c : ℂ)‖ := Real.sqrt_le_sqrt hlowc
    have h1' : Real.sqrt δ ≤ Real.sqrt ‖z - (1 : ℂ)‖ := Real.sqrt_le_sqrt hlow1
    have hm1' : Real.sqrt δ ≤ Real.sqrt ‖z - (-1 : ℂ)‖ := Real.sqrt_le_sqrt hlowm1
    have hsq0 : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
    have h12 : Real.sqrt δ * Real.sqrt δ ≤
        Real.sqrt ‖z - (A : ℂ)‖ * Real.sqrt ‖z - (c : ℂ)‖ :=
      mul_le_mul hA' hc' hsq0 (Real.sqrt_nonneg _)
    have h34 : Real.sqrt δ * Real.sqrt δ ≤
        Real.sqrt ‖z - (1 : ℂ)‖ * Real.sqrt ‖z - (-1 : ℂ)‖ :=
      mul_le_mul h1' hm1' hsq0 (Real.sqrt_nonneg _)
    have h1234 := mul_le_mul h12 h34 (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc δ ^ 2 = (Real.sqrt δ * Real.sqrt δ) * (Real.sqrt δ * Real.sqrt δ) := by
          rw [Real.mul_self_sqrt hδ.le]; ring
      _ ≤ (Real.sqrt ‖z - (A : ℂ)‖ * Real.sqrt ‖z - (c : ℂ)‖) *
            (Real.sqrt ‖z - (1 : ℂ)‖ * Real.sqrt ‖z - (-1 : ℂ)‖) := h1234
      _ = Real.sqrt ‖z - (A : ℂ)‖ * Real.sqrt ‖z - (c : ℂ)‖ *
            Real.sqrt ‖z - (1 : ℂ)‖ * Real.sqrt ‖z - (-1 : ℂ)‖ := by ring
  have htabs : |t| ≤ |x0| + |x| := abs_between_le hb.1 hb.2
  have hnum : ‖z - (c : ℂ)‖ ≤ B := by
    calc ‖z - (c : ℂ)‖ ≤ ‖z‖ + ‖(c : ℂ)‖ := norm_sub_le _ _
      _ ≤ (|t| + ε) + |c| := by
          have h1 : ‖z‖ ≤ |t| + ε := by
            dsimp [z]; exact norm_add_I_le t ε hε0.le
          have hcabs : ‖(c : ℂ)‖ = |c| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
          linarith
      _ ≤ |x0| + |x| + |c| + 2 := by
          have hcpos := abs_nonneg c
          linarith [htabs, hε1]
  have hYpos : 0 < ‖CD005Sqrt.Y A c z‖ :=
    lt_of_lt_of_le (by positivity : 0 < δ ^ 2) hYlb
  calc ‖algF A c z‖ = ‖z - (c : ℂ)‖ / ‖CD005Sqrt.Y A c z‖ := by
        dsimp [algF]; rw [norm_div]
    _ ≤ B / δ ^ 2 := div_le_div₀ (by positivity : 0 ≤ B) hnum (by positivity) hYlb

lemma continuous_algF_line {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun t : ℝ => algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)) := by
  have hcontOn : ContinuousOn (algF A c) domU :=
    (algF_differentiableOn hAc hc1).continuousOn
  have hmap : Continuous (fun t : ℝ => (t : ℂ) + (ε : ℂ) * Complex.I) := by
    fun_prop
  have hmem : ∀ t : ℝ, (t : ℂ) + (ε : ℂ) * Complex.I ∈ domU := by
    intro t
    rw [domU, Set.mem_union]
    left
    change 0 < ((t : ℂ) + (ε : ℂ) * Complex.I).im
    simp [hε]
  exact hcontOn.comp_continuous hmap hmem

lemma tendsto_Fupper_re_zero {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {t : ℝ} (hpl : (A < t ∧ t < c) ∨ (-1 < t ∧ t < 1)) :
    Tendsto (fun ε : ℝ => (algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 := CD005Sqrt.tendsto_F_upper hAc hc1 hpl
  have h2 := Complex.continuous_re.continuousAt.tendsto.comp h1
  have hzero : (CD005Condenser.Fupper A c t).re = 0 := Fupper_re_eq_zero hAc hc1 hpl
  rw [hzero] at h2
  exact h2

/-- Interior plate constancy from the FTC along horizontal lines: if the
segment `[x0,x]` lies in one plate, the genuine log potential has equal values
at its endpoints. -/
lemma hasDerivAt_cLogPot_line {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cLogPot A c hAc hc1 ((s : ℂ) + (ε : ℂ) * Complex.I))
      (algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)) t := by
  have hzdom : ((t : ℂ) + (ε : ℂ) * Complex.I) ∈ domU := by
    rw [domU, Set.mem_union]
    left
    change 0 < ((t : ℂ) + (ε : ℂ) * Complex.I).im
    simp [hε]
  have hw : HasDerivAt (fun w : ℂ => w + (ε : ℂ) * Complex.I) 1 (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).add_const ((ε : ℂ) * Complex.I)
  have hbase := hasDerivAt_cLogPot hAc hc1 hzdom
  have hshift : HasDerivAt
      (fun w : ℂ => cLogPot A c hAc hc1 (w + (ε : ℂ) * Complex.I))
      (cCauchy A c hAc hc1 ((t : ℂ) + (ε : ℂ) * Complex.I)) (t : ℂ) := by
    have := hbase.comp (t : ℂ) hw
    simpa [Function.comp_def, one_mul] using this
  have hreal := hshift.comp_ofReal (z := t)
  have hval : cCauchy A c hAc hc1 ((t : ℂ) + (ε : ℂ) * Complex.I) =
      algF A c ((t : ℂ) + (ε : ℂ) * Complex.I) :=
    cCauchy_eq_algF hAc hc1 hzdom
  simpa [hval] using hreal

lemma FTC_cLogPot_line {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x0 x ε : ℝ} (hε : 0 < ε) :
    (cLogPot A c hAc hc1 ((x : ℂ) + (ε : ℂ) * Complex.I)).re -
        (cLogPot A c hAc hc1 ((x0 : ℂ) + (ε : ℂ) * Complex.I)).re =
      ∫ t in x0..x, (algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)).re := by
  let φ : ℝ → ℂ := fun t => cLogPot A c hAc hc1 ((t : ℂ) + (ε : ℂ) * Complex.I)
  have hderiv : ∀ t ∈ Set.uIcc x0 x, HasDerivAt φ
      (algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)) t :=
    fun t _ => hasDerivAt_cLogPot_line hAc hc1 hε t
  have hint : IntervalIntegrable
      (fun t : ℝ => algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)) volume x0 x :=
    (continuous_algF_line hAc hc1 hε).continuousOn.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hre := congrArg Complex.re hftc
  simp only [Complex.sub_re] at hre
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  rw [hcomm]
  exact hre.symm

lemma tendsto_rawPotential_line {A c : ℝ} (hAc : A < c) (hc1 : c < -1) (x : ℝ) :
    Tendsto (fun ε : ℝ => rawPotential A c hAc hc1 ((x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (rawPotential A c hAc hc1 (x : ℂ))) := by
  have htend : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    have hcont : Continuous (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
    have h := (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  exact (continuous_rawPotential hAc hc1).continuousAt.tendsto.comp htend

lemma tendsto_algF_re_integral_zero {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x0 x : ℝ}
    (hseg : ∀ t ∈ Set.uIcc x0 x, (A < t ∧ t < c) ∨ (-1 < t ∧ t < 1))
    (hC : ∃ C > 0, ∀ t ∈ Set.uIcc x0 x, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ C) :
    Tendsto
      (fun ε : ℝ => ∫ t in x0..x, (algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, hCpos, hCbound⟩ := hC
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio 1, Iio_mem_nhds (by norm_num), ?_⟩
    intro y hy
    exact ⟨hy.2, hy.1⟩
  have hf_meas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun t : ℝ => (algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)).re)
        (volume.restrict (Set.uIoc x0 x)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hcont : Continuous
        (fun t : ℝ => (algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)).re) :=
      Complex.continuous_re.comp (continuous_algF_line hAc hc1 hε)
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ t : ℝ ∂volume,
      t ∈ Set.uIoc x0 x →
        ‖(algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)).re‖ ≤ (fun _ : ℝ => C) t := by
    filter_upwards [hIoo] with ε hε
    filter_upwards [] with t
    intro htIoc
    have htU := Set.uIoc_subset_uIcc htIoc
    have hnorm := hCbound t htU ε hε.1 hε.2
    have hre : ‖(algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)).re‖ ≤
        ‖algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)‖ := by
      rw [Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    exact hre.trans hnorm
  have hlim : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc x0 x →
      Tendsto (fun ε : ℝ => (algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)).re)
        (𝓝[>] (0 : ℝ)) (𝓝 ((fun _ : ℝ => (0 : ℝ)) t)) := by
    filter_upwards [] with t
    intro htIoc
    exact tendsto_Fupper_re_zero hAc hc1 (hseg t (Set.uIoc_subset_uIcc htIoc))
  have hres := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := x0) (b := x) (f := fun _ : ℝ => (0 : ℝ))
    (F := fun ε : ℝ => fun t : ℝ =>
      (algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)).re)
    (bound := fun _ : ℝ => C)
    (l := 𝓝[>] (0 : ℝ))
    hf_meas hbound intervalIntegrable_const hlim
  simpa using hres

/-- Interior plate constancy from the FTC along horizontal lines: if the
segment `[x0,x]` lies in one plate, the genuine log potential has equal values
at its endpoints. -/
theorem glp_eq_of_plate_segment {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x0 x : ℝ}
    (hseg : ∀ t ∈ Set.uIcc x0 x, (A < t ∧ t < c) ∨ (-1 < t ∧ t < 1))
    (hC : ∃ C > 0, ∀ t ∈ Set.uIcc x0 x, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ C)
    (hx0raw : rawPotential A c hAc hc1 (x0 : ℂ) = globalLogPotential A c x0)
    (hxraw : rawPotential A c hAc hc1 (x : ℂ) = globalLogPotential A c x) :
    globalLogPotential A c x = globalLogPotential A c x0 := by
  have hdom_line : ∀ (y : ℝ) {ε : ℝ}, 0 < ε → ((y : ℂ) + (ε : ℂ) * Complex.I) ∈ domU := by
    intro y ε hε
    rw [domU, Set.mem_union]
    left
    change 0 < ((y : ℂ) + (ε : ℂ) * Complex.I).im
    simp [hε]
  have hEq_raw : ∀ ε : ℝ, 0 < ε →
      rawPotential A c hAc hc1 ((x : ℂ) + (ε : ℂ) * Complex.I) -
        rawPotential A c hAc hc1 ((x0 : ℂ) + (ε : ℂ) * Complex.I) =
      ∫ t in x0..x, (algF A c ((t : ℂ) + (ε : ℂ) * Complex.I)).re := by
    intro ε hε
    have h1 := FTC_cLogPot_line (A := A) (c := c) hAc hc1 (x0 := x0) (x := x) hε
    rw [cLogPot_re_eq_rawPotential hAc hc1 (hdom_line x hε),
      cLogPot_re_eq_rawPotential hAc hc1 (hdom_line x0 hε)] at h1
    exact h1
  have hlim_lhs : Tendsto
      (fun ε : ℝ => rawPotential A c hAc hc1 ((x : ℂ) + (ε : ℂ) * Complex.I) -
        rawPotential A c hAc hc1 ((x0 : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (𝓝 (rawPotential A c hAc hc1 (x : ℂ) - rawPotential A c hAc hc1 (x0 : ℂ))) :=
    (tendsto_rawPotential_line hAc hc1 x).sub (tendsto_rawPotential_line hAc hc1 x0)
  have hlim_rhs := tendsto_algF_re_integral_zero hAc hc1 hseg hC
  have hlim_eq0 : Tendsto
      (fun ε : ℝ => rawPotential A c hAc hc1 ((x : ℂ) + (ε : ℂ) * Complex.I) -
        rawPotential A c hAc hc1 ((x0 : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hEq_raw ε hε).symm
  have hzero := tendsto_nhds_unique hlim_lhs hlim_eq0
  have hraw_eq : rawPotential A c hAc hc1 (x : ℂ) = rawPotential A c hAc hc1 (x0 : ℂ) := by
    linarith
  rw [hxraw, hx0raw] at hraw_eq
  exact hraw_eq

theorem glp_eq_of_interior_right {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x0 x : ℝ} (hx0a : -1 < x0) (hx0b : x0 < 1) (hxa : -1 < x) (hxb : x < 1) :
    globalLogPotential A c x = globalLogPotential A c x0 := by
  have hseg : ∀ t ∈ Set.uIcc x0 x, (A < t ∧ t < c) ∨ (-1 < t ∧ t < 1) := by
    intro t ht
    right
    have hb := uIcc_between ht
    have hm : -1 < min x0 x := lt_min hx0a hxa
    have hM : max x0 x < 1 := max_lt hx0b hxb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hC := norm_algF_le_right hAc hc1 hx0a hx0b hxa hxb
  have hx0raw : rawPotential A c hAc hc1 (x0 : ℂ) = globalLogPotential A c x0 := by
    obtain ⟨u0, hu0, hxu⟩ := globalQuantile_onto_right (x := x0) hAc hc1 hx0a hx0b
    exact rawPotential_ofReal_eq_glp hAc hc1 hu0 hxu.symm
  have hxraw : rawPotential A c hAc hc1 (x : ℂ) = globalLogPotential A c x := by
    obtain ⟨u0, hu0, hxu⟩ := globalQuantile_onto_right (x := x) hAc hc1 hxa hxb
    exact rawPotential_ofReal_eq_glp hAc hc1 hu0 hxu.symm
  exact glp_eq_of_plate_segment hAc hc1 hseg hC hx0raw hxraw

theorem glp_eq_of_interior_left {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x0 x : ℝ} (hx0a : A < x0) (hx0b : x0 < c) (hxa : A < x) (hxb : x < c) :
    globalLogPotential A c x = globalLogPotential A c x0 := by
  have hseg : ∀ t ∈ Set.uIcc x0 x, (A < t ∧ t < c) ∨ (-1 < t ∧ t < 1) := by
    intro t ht
    left
    have hb := uIcc_between ht
    have hm : A < min x0 x := lt_min hx0a hxa
    have hM : max x0 x < c := max_lt hx0b hxb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hC := norm_algF_le_left hAc hc1 hx0a hx0b hxa hxb
  have hx0raw : rawPotential A c hAc hc1 (x0 : ℂ) = globalLogPotential A c x0 := by
    obtain ⟨u0, hu0, hxu⟩ := globalQuantile_onto_left (x := x0) hAc hc1 hx0a hx0b
    exact rawPotential_ofReal_eq_glp hAc hc1 hu0 hxu.symm
  have hxraw : rawPotential A c hAc hc1 (x : ℂ) = globalLogPotential A c x := by
    obtain ⟨u0, hu0, hxu⟩ := globalQuantile_onto_left (x := x) hAc hc1 hxa hxb
    exact rawPotential_ofReal_eq_glp hAc hc1 hu0 hxu.symm
  exact glp_eq_of_plate_segment hAc hc1 hseg hC hx0raw hxraw

lemma continuous_eq_const_of_Ioo {f : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hcont : Continuous f) (hconst : ∀ t ∈ Set.Ioo a b, f t = C) :
    ∀ x ∈ Set.Icc a b, f x = C := by
  have hmemL : Set.Ioo a b ∈ 𝓝[>] a := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio b, Iio_mem_nhds hab, ?_⟩
    intro y hy
    exact ⟨hy.2, hy.1⟩
  have hmemR : Set.Ioo a b ∈ 𝓝[<] b := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Ioi a, Ioi_mem_nhds hab, ?_⟩
    intro y hy
    exact hy
  intro x hx
  rcases lt_or_eq_of_le hx.1 with hxa | hxa
  · rcases lt_or_eq_of_le hx.2 with hxb | hxb
    · exact hconst x ⟨hxa, hxb⟩
    · rw [hxb]
      have hcont_at : Tendsto f (𝓝[<] b) (𝓝 (f b)) :=
        hcont.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio b))
      have hev : f =ᶠ[𝓝[<] b] fun _ => C := by
        filter_upwards [hmemR] with t ht
        exact hconst t ht
      have hconst_at : Tendsto f (𝓝[<] b) (𝓝 C) :=
        Filter.Tendsto.congr' hev.symm tendsto_const_nhds
      exact tendsto_nhds_unique hcont_at hconst_at
  · rw [← hxa]
    have hcont_at : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
      hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi a))
    have hev : f =ᶠ[𝓝[>] a] fun _ => C := by
      filter_upwards [hmemL] with t ht
      exact hconst t ht
    have hconst_at : Tendsto f (𝓝[>] a) (𝓝 C) :=
      Filter.Tendsto.congr' hev.symm tendsto_const_nhds
    exact tendsto_nhds_unique hcont_at hconst_at

theorem plateConstancy_right {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      globalLogPotential A c x = globalLogPotential A c 1 := by
  have hcont := continuous_globalLogPotential hAc hc1
  have hconst0 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      globalLogPotential A c t = globalLogPotential A c 0 := by
    intro t ht
    exact glp_eq_of_interior_right hAc hc1 (by norm_num) (by norm_num) ht.1 ht.2
  have hall := continuous_eq_const_of_Ioo (f := globalLogPotential A c)
    (a := (-1 : ℝ)) (b := 1) (C := globalLogPotential A c 0)
    (by norm_num) hcont hconst0
  intro x hx
  have hx0 := hall x hx
  have h10 : globalLogPotential A c 1 = globalLogPotential A c 0 :=
    hall 1 (by norm_num)
  rw [hx0, ← h10]

theorem plateConstancy_left {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    ∀ x ∈ Set.Icc A c, globalLogPotential A c x = globalLogPotential A c c := by
  have hcont := continuous_globalLogPotential hAc hc1
  let mid : ℝ := (A + c) / 2
  have hmidA : A < mid := by dsimp [mid]; linarith
  have hmidc : mid < c := by dsimp [mid]; linarith
  have hconst0 : ∀ t ∈ Set.Ioo A c,
      globalLogPotential A c t = globalLogPotential A c mid := by
    intro t ht
    exact glp_eq_of_interior_left hAc hc1 hmidA hmidc ht.1 ht.2
  have hall := continuous_eq_const_of_Ioo (f := globalLogPotential A c)
    (a := A) (b := c) (C := globalLogPotential A c mid)
    hAc hcont hconst0
  intro x hx
  have hx0 := hall x hx
  have hcm : globalLogPotential A c c = globalLogPotential A c mid :=
    hall c (Set.right_mem_Icc.mpr hAc.le)
  rw [hx0, ← hcm]

/-- Unconditional plate constancy of the genuine logarithmic condenser
potential. -/
theorem plateConstancy {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    PlateConstancy A c where
  hright := plateConstancy_right hAc hc1
  hleft := plateConstancy_left hAc hc1

end CD005Nodal
