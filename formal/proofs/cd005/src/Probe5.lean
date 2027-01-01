import Probe4
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

lemma gfun_analyticAt_of_lt {y : ℂ} (hy : ‖y‖ < 2) : AnalyticAt ℂ gfun y := by
  have hmem : y ∈ Metric.eball (0 : ℂ) ((2 : ℝ≥0) : ℝ≥0∞) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    exact_mod_cast hy
  exact gfun_analyticOn y hmem

lemma HfunC_analyticAt {y : ℂ} (hy : ‖y‖ ≤ 7 / 5) : AnalyticAt ℂ HfunC y := by
  have hy2 : ‖y‖ < 2 := by linarith
  have hgan : AnalyticAt ℂ gfun y := gfun_analyticAt_of_lt hy2
  have hF : AnalyticAt ℂ Ffun (gfun y) := Ffun_analyticAt (gfun_norm_le hy)
  exact hF.comp hgan

lemma HfunC_norm_le_sphere {y : ℂ} (hy : ‖y‖ ≤ 7 / 5) : ‖HfunC y‖ ≤ 77000 := by
  unfold HfunC
  exact Ffun_norm_le (gfun_norm_le hy)

lemma HfunC_diffContOnCl :
    DiffContOnCl ℂ HfunC (Metric.ball (0 : ℂ) (7 / 5 : ℝ)) := by
  constructor
  · intro z hz
    have hzle : ‖z‖ ≤ 7 / 5 := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact le_of_lt hz
    exact (HfunC_analyticAt hzle).differentiableAt.differentiableWithinAt
  · intro z hz
    have hsub : closure (Metric.ball (0 : ℂ) (7 / 5 : ℝ)) ⊆ Metric.closedBall (0 : ℂ) (7 / 5 : ℝ) :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have hz' := hsub hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz'
    exact (HfunC_analyticAt hz').continuousAt.continuousWithinAt

lemma cauchy_iteratedDeriv_bound (n : ℕ) :
    ‖iteratedDeriv n HfunC 0‖ ≤ (n.factorial : ℝ) * 77000 / (7 / 5 : ℝ) ^ n := by
  have hR : (0 : ℝ) < 7 / 5 := by norm_num
  have hRne : (7 / 5 : ℝ) ≠ 0 := hR.ne'
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) (7 / 5 : ℝ), ‖HfunC z‖ ≤ 77000 := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact HfunC_norm_le_sphere (le_of_eq hz)
  have hp2 : ∀ z ∈ Metric.sphere (0 : ℂ) (7 / 5 : ℝ),
      ‖(1 / (z - 0) ^ (n + 1)) • HfunC z‖ ≤ 77000 / ((7 / 5 : ℝ) ^ (n + 1)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hCz := hC z (by rw [Metric.mem_sphere, dist_zero_right]; exact hz)
    rw [sub_zero, norm_smul, norm_div, norm_one, norm_pow, hz]
    calc 1 / (7 / 5 : ℝ) ^ (n + 1) * ‖HfunC z‖
        ≤ 1 / (7 / 5 : ℝ) ^ (n + 1) * 77000 := by
            apply mul_le_mul_of_nonneg_left hCz (by positivity)
      _ = 77000 / ((7 / 5 : ℝ) ^ (n + 1)) := by ring
  have hci := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hR n HfunC_diffContOnCl
  have hnz : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hpiz : (2 * π * I : ℂ) ≠ 0 := by
    have h1 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [Complex.ext_iff, h1]
  have hscalar : (n.factorial : ℂ) * (2 * π * I)⁻¹ *
      ((2 * π * I) / (n.factorial : ℂ)) = 1 := by
    field_simp [hnz, hpiz]
  have hq : iteratedDeriv n HfunC 0 =
      (n.factorial : ℂ) • (2 * π * I)⁻¹ •
        ∮ z in C(0, (7 / 5 : ℝ)), (1 / (z - 0) ^ (n + 1)) • HfunC z := by
    rw [hci, smul_smul, smul_smul, hscalar, one_smul]
  have hbound := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z : ℂ => (1 / (z - 0) ^ (n + 1)) • HfunC z)
    (c := 0) (R := (7 / 5 : ℝ)) (C := 77000 / ((7 / 5 : ℝ) ^ (n + 1))) hR.le hp2
  have hstep : ‖iteratedDeriv n HfunC 0‖ ≤
      (n.factorial : ℝ) * ((7 / 5 : ℝ) * (77000 / ((7 / 5 : ℝ) ^ (n + 1)))) := by
    rw [hq]
    calc ‖(n.factorial : ℂ) • ((2 * π * I)⁻¹ •
          ∮ z in C(0, (7 / 5 : ℝ)), (1 / (z - 0) ^ (n + 1)) • HfunC z)‖
        = ‖(n.factorial : ℂ)‖ * ‖(2 * π * I)⁻¹ •
            ∮ z in C(0, (7 / 5 : ℝ)), (1 / (z - 0) ^ (n + 1)) • HfunC z‖ :=
            norm_smul _ _
      _ = (n.factorial : ℝ) * ‖(2 * π * I)⁻¹ •
            ∮ z in C(0, (7 / 5 : ℝ)), (1 / (z - 0) ^ (n + 1)) • HfunC z‖ := by
            have hfacnorm : ‖(n.factorial : ℂ)‖ = (n.factorial : ℝ) := by simp
            rw [hfacnorm]
      _ ≤ (n.factorial : ℝ) * ((7 / 5 : ℝ) * (77000 / ((7 / 5 : ℝ) ^ (n + 1)))) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
  refine hstep.trans_eq ?_
  field_simp [hRne]
  ring

end CD005Envelope
