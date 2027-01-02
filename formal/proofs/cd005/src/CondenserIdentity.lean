import CondenserIntegralIdentity
import HoleSpecial
import ContourFixed
import OuterLimit
import HolePlateLimits
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma eventually_lt_pos_nhdsWithin_Ioi_zero {α : ℝ} (hα : 0 < α) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < α := by
  exact nhdsWithin_le_nhds (Iio_mem_nhds hα) (s := Set.Ioi (0 : ℝ))

/-- Common final limit argument: if the sum of the two hole boundaries plus the
pole term tends to zero, then the algebraic branch equals the Cauchy transform. -/
lemma finish_from_eventual_zero {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hzc : c < z)
    (hzout : z < -1 ∨ 1 < z)
    (hzero : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
        rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε +
        2 * π * Complex.I * Fcomp A c (z : ℂ) = 0) :
    Fcomp A c (z : ℂ) = (cauchyTransform A c z : ℂ) := by
  have hL := tendsto_hole_left (A := A) (c := c) (z := z) hAc hc1 hzc
  have hR := tendsto_hole_right (A := A) (c := c) (z := z) hAc hc1 hzout
  let limL : ℂ := ∫ x in A..c,
    2 * π * Complex.I * (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ))
  let limR : ℂ := ∫ x in (-1)..1,
    2 * π * Complex.I * (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ))
  let pole : ℂ := 2 * π * Complex.I * Fcomp A c (z : ℂ)
  have hlim : Tendsto (fun ε : ℝ =>
      rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
        rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε + pole)
      (𝓝[>] (0 : ℝ)) (𝓝 (limL + limR + pole)) := by
    have hconst : Tendsto (fun _ : ℝ => pole) (𝓝[>] (0 : ℝ)) (𝓝 pole) :=
      tendsto_const_nhds
    exact (hL.add hR).add hconst
  have hzero_tend : Tendsto (fun ε : ℝ =>
      rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
        rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε + pole)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hconst0 : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds
    have heq : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)] (fun ε : ℝ =>
        rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
          rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε + pole) := by
      filter_upwards [hzero] with ε hε
      dsimp [pole]
      exact hε.symm
    exact Filter.Tendsto.congr' heq hconst0
  have hlim_zero : limL + limR + pole = 0 :=
    tendsto_nhds_unique hlim hzero_tend
  -- Rewrite the two plate integrals as `-` real Cauchy integrals.
  let IA : ℂ := ∫ x in A..c, (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ))
  let IR : ℂ := ∫ x in (-1)..1, (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ))
  have hlimL_eq : limL = 2 * π * Complex.I * IA := by
    dsimp [limL, IA]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have hlimR_eq : limR = 2 * π * Complex.I * IR := by
    dsimp [limR, IR]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have hIA_neg : IA = -((∫ x in A..c, muDens A c x / (z - x) : ℝ) : ℂ) :=
    integral_mu_div_x_sub_z_eq_neg A c z A c
  have hIR_neg : IR = -((∫ x in (-1)..1, muDens A c x / (z - x) : ℝ) : ℂ) :=
    integral_mu_div_x_sub_z_eq_neg A c z (-1) 1
  have hCauchy : (cauchyTransform A c z : ℂ) =
      ((∫ x in A..c, muDens A c x / (z - x) : ℝ) : ℂ) +
        ((∫ x in (-1)..1, muDens A c x / (z - x) : ℝ) : ℂ) := by
    dsimp [cauchyTransform]
    push_cast
    ring
  have hmul : (2 * π * Complex.I : ℂ) *
      (Fcomp A c (z : ℂ) - (cauchyTransform A c z : ℂ)) = 0 := by
    have h := hlim_zero
    rw [hlimL_eq, hlimR_eq, hIA_neg, hIR_neg] at h
    dsimp [pole] at h
    rw [hCauchy]
    linear_combination h
  have htwo_ne : (2 * π * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hdiff : Fcomp A c (z : ℂ) - (cauchyTransform A c z : ℂ) = 0 := by
    rcases mul_eq_zero.mp hmul with h | h
    · exact (htwo_ne h).elim
    · exact h
  exact sub_eq_zero.mp hdiff

/-- Pointwise Cauchy-transform identity for real `z > 1`. -/
lemma cauchyTransform_eq_gt {A c z : ℝ} (hAc : A < c) (hc1 : c < -1) (hz1 : 1 < z) :
    cauchyTransform A c z = (z - c) / Real.sqrt (Q A c z) := by
  have hzero_event : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
        rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε +
        2 * π * Complex.I * Fcomp A c (z : ℂ) = 0 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_lt_pos_nhdsWithin_Ioi_zero (show 0 < (-1 - c) / 2 by linarith),
      eventually_lt_pos_nhdsWithin_Ioi_zero (show 0 < z - 1 by linarith)]
      with ε hεpos hεgap hεz
    have hεpos' : 0 < ε := by simpa using hεpos
    have hgap : c + ε ≤ -1 - ε := by linarith
    have hzε : 1 + ε < z := by linarith
    have hxA : A - ε ≤ c + ε := by linarith
    let C : ℂ := rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
      rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε +
      2 * π * Complex.I * Fcomp A c (z : ℂ)
    have houter := tendsto_rectB_outer_zero A c z
    have hEqT : ∀ᶠ T : ℝ in atTop,
        rectB (contourFun A c z) (-T) T (-T) T = C := by
      filter_upwards [Filter.eventually_ge_atTop (-A + ε),
        Filter.eventually_ge_atTop (1 + ε), Filter.eventually_gt_atTop z] with T hTA hT1 hTz
      have hTA' : -T ≤ A - ε := by linarith
      have hTz' : z < T := hTz
      exact contour_equation_gt (A := A) (c := c) (z := z) (ε := ε) (T := T)
        hAc hc1 hεpos' hz1 hzε hTz' hTA' hT1 hxA hgap
    have hConst : Tendsto (fun _ : ℝ => C) atTop (𝓝 0) := by
      have heq : (fun T : ℝ => rectB (contourFun A c z) (-T) T (-T) T)
          =ᶠ[atTop] (fun _ : ℝ => C) := hEqT
      exact Filter.Tendsto.congr' heq houter
    have hCzero : C = 0 := (tendsto_nhds_unique hConst tendsto_const_nhds).symm
    exact hCzero
  have hF : Fcomp A c (z : ℂ) = (cauchyTransform A c z : ℂ) :=
    finish_from_eventual_zero hAc hc1 (by linarith [lt_trans hAc hc1] : c < z) (Or.inr hz1) hzero_event
  have hval := Fcomp_real_gt (A := A) (c := c) (x := z) hAc hc1 hz1
  have hreal : (cauchyTransform A c z : ℂ) = (((z - c) / Real.sqrt (Q A c z) : ℝ) : ℂ) := by
    rw [← hF, hval]
  exact Complex.ofReal_injective hreal

/-- Pointwise Cauchy-transform identity for real `c < z < -1`. -/
lemma cauchyTransform_eq_gap {A c z : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hzc : c < z) (hz1 : z < -1) :
    cauchyTransform A c z = -((z - c) / Real.sqrt (Q A c z)) := by
  have hzero_event : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
        rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε +
        2 * π * Complex.I * Fcomp A c (z : ℂ) = 0 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_lt_pos_nhdsWithin_Ioi_zero (show 0 < z - c by linarith),
      eventually_lt_pos_nhdsWithin_Ioi_zero (show 0 < -1 - z by linarith)]
      with ε hεpos hεz1 hεz2
    have hεpos' : 0 < ε := by simpa using hεpos
    have hzε1 : c + ε < z := by linarith
    have hzε2 : z < -1 - ε := by linarith
    have hxA : A - ε ≤ c + ε := by linarith
    let C : ℂ := rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
      rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε +
      2 * π * Complex.I * Fcomp A c (z : ℂ)
    have houter := tendsto_rectB_outer_zero A c z
    have hEqT : ∀ᶠ T : ℝ in atTop,
        rectB (contourFun A c z) (-T) T (-T) T = C := by
      filter_upwards [Filter.eventually_ge_atTop (-A + ε),
        Filter.eventually_ge_atTop (1 + ε), Filter.eventually_gt_atTop z] with T hTA hT1 hTz
      have hTA' : -T ≤ A - ε := by linarith
      have hTz' : z < T := hTz
      exact contour_equation_gap (A := A) (c := c) (z := z) (ε := ε) (T := T)
        hAc hc1 hεpos' hzc hz1 hzε1 hzε2 hTz' hTA' hT1 hxA
    have hConst : Tendsto (fun _ : ℝ => C) atTop (𝓝 0) := by
      have heq : (fun T : ℝ => rectB (contourFun A c z) (-T) T (-T) T)
          =ᶠ[atTop] (fun _ : ℝ => C) := hEqT
      exact Filter.Tendsto.congr' heq houter
    have hCzero : C = 0 := (tendsto_nhds_unique hConst tendsto_const_nhds).symm
    exact hCzero
  have hF : Fcomp A c (z : ℂ) = (cauchyTransform A c z : ℂ) :=
    finish_from_eventual_zero hAc hc1 hzc (Or.inl hz1) hzero_event
  have hval := Fcomp_real_gap (A := A) (c := c) (x := z) hAc hc1 hzc hz1
  have hreal : (cauchyTransform A c z : ℂ) = ((-((z - c) / Real.sqrt (Q A c z)) : ℝ) : ℂ) := by
    rw [← hF, hval]
  exact Complex.ofReal_injective hreal

end CD005Cauchy
