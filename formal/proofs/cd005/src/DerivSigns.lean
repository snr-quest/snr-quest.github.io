import WindowBounds
set_option linter.all false

set_option maxHeartbeats 800000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology

namespace CD005Scalar

/-- Derivative of `Is (·) s` at `c` (the integration-by-parts form). -/
def IsDeriv (c s : ℝ) : ℝ := ∫ θ in (0:ℝ)..(π / 2), gIp c s θ

/-- Derivative of `Js (·) s` at `c`. -/
def JsDeriv (c s : ℝ) : ℝ := ∫ θ in (0:ℝ)..(π / 2), gJc c s θ

lemma integral_cos_zero_pi_div_two :
    (∫ θ in (0:ℝ)..(π / 2), Real.cos θ) = 1 := by
  have hder : ∀ θ ∈ uIcc (0:ℝ) (π / 2), HasDerivAt Real.sin (Real.cos θ) θ := by
    intro θ _; exact Real.hasDerivAt_sin θ
  have hint : IntervalIntegrable (fun θ : ℝ => Real.cos θ) volume (0:ℝ) (π / 2) := by
    exact Real.continuous_cos.continuousOn.intervalIntegrable_of_Icc (by positivity)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  simpa [Real.sin_pi_div_two, Real.sin_zero] using h

lemma IsDeriv_eq (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    IsDeriv c s = ∫ θ in (0:ℝ)..(π / 2), gIp c s θ := rfl

lemma hasDerivAt_Is' (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    HasDerivAt (fun z => Is z s) (IsDeriv c s) c := by
  simpa [IsDeriv] using hasDerivAt_Is c s hA hc

lemma hasDerivAt_Js' (c s : ℝ) (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) :
    HasDerivAt (fun z => Js z s) (JsDeriv c s) c := by
  simpa [JsDeriv] using hasDerivAt_Js c s hA hc hR

lemma IsDeriv_neg (c s : ℝ) (hA : Abar s < c) (hc : c < -1) : IsDeriv c s < 0 := by
  have hpi : (0:ℝ) < π / 2 := by positivity
  have hQ : ∀ θ : ℝ, 0 < QI c s θ := fun θ => QI_pos hA hc θ
  have hpos : (0 : ℝ) < ∫ θ in (0:ℝ)..(π / 2), 1 / Real.sqrt (QI c s θ) := by
    apply intervalIntegral.integral_pos hpi
    · have hcont : ContinuousOn (fun θ : ℝ => 1 / Real.sqrt (QI c s θ)) (Icc 0 (π / 2)) := by
        have hden : Continuous (fun θ : ℝ => Real.sqrt (QI c s θ)) := (continuous_QI c s).sqrt
        have hne : ∀ θ : ℝ, Real.sqrt (QI c s θ) ≠ 0 := by
          intro θ; exact (Real.sqrt_pos.mpr (hQ θ)).ne'
        exact continuousOn_const.div hden.continuousOn (fun θ _ => hne θ)
      exact hcont
    · intro θ hθ
      have hdenpos : 0 < Real.sqrt (QI c s θ) := Real.sqrt_pos.mpr (hQ θ)
      positivity
    · refine ⟨π / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      have hdenpos : 0 < Real.sqrt (QI c s (π / 4)) := Real.sqrt_pos.mpr (hQ (π / 4))
      positivity
  have hgIp : (fun θ : ℝ => gIp c s θ) = fun θ => -(1 / Real.sqrt (QI c s θ)) := by
    funext θ; unfold gIp; ring
  have hneg : IsDeriv c s = -∫ θ in (0:ℝ)..(π / 2), 1 / Real.sqrt (QI c s θ) := by
    unfold IsDeriv
    rw [hgIp, intervalIntegral.integral_neg]
  rw [hneg]
  linarith

lemma JsDeriv_neg (c s : ℝ) (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) :
    JsDeriv c s < 0 := by
  have hpi : (0:ℝ) < π / 2 := by positivity
  have hv : 0 < Rbar s - 1 := by linarith
  have hQ : ∀ θ : ℝ, 0 < QJ c s θ := fun θ => QJ_pos hA hc hR θ
  have hpos : (0 : ℝ) < ∫ θ in (0:ℝ)..(π / 2),
      Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (QJ c s θ) := by
    apply intervalIntegral.integral_pos hpi
    · have hcont : ContinuousOn (fun θ : ℝ =>
          Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (QJ c s θ)) (Icc 0 (π / 2)) := by
        have hnum : Continuous (fun θ : ℝ => Real.sqrt (Rbar s - 1) * Real.cos θ) :=
          continuous_const.mul Real.continuous_cos
        have hden : Continuous (fun θ : ℝ => Real.sqrt (QJ c s θ)) := (continuous_QJ c s).sqrt
        have hne : ∀ θ : ℝ, Real.sqrt (QJ c s θ) ≠ 0 := by
          intro θ; exact (Real.sqrt_pos.mpr (hQ θ)).ne'
        exact hnum.continuousOn.div hden.continuousOn (fun θ _ => hne θ)
      exact hcont
    · intro θ hθ
      have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      have hdenpos : 0 < Real.sqrt (QJ c s θ) := Real.sqrt_pos.mpr (hQ θ)
      positivity
    · refine ⟨π / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      have hcos : 0 < Real.cos (π / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hdenpos : 0 < Real.sqrt (QJ c s (π / 4)) := Real.sqrt_pos.mpr (hQ (π / 4))
      have hsqrtv : 0 < Real.sqrt (Rbar s - 1) := Real.sqrt_pos.mpr hv
      positivity
  have hgJc : (fun θ : ℝ => gJc c s θ) =
      fun θ => -(Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (QJ c s θ)) := by
    funext θ; unfold gJc; ring
  have hneg : JsDeriv c s = -∫ θ in (0:ℝ)..(π / 2),
      Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (QJ c s θ) := by
    unfold JsDeriv
    rw [hgJc, intervalIntegral.integral_neg]
  rw [hneg]
  linarith

lemma neg_IsDeriv_eq (c s : ℝ) :
    -IsDeriv c s = ∫ θ in (0:ℝ)..(π / 2), 1 / Real.sqrt (QI c s θ) := by
  unfold IsDeriv
  have hgIp : (fun θ : ℝ => gIp c s θ) = fun θ => -(1 / Real.sqrt (QI c s θ)) := by
    funext θ; unfold gIp; ring
  rw [hgIp, intervalIntegral.integral_neg, neg_neg]

lemma neg_JsDeriv_eq (c s : ℝ) :
    -JsDeriv c s = ∫ θ in (0:ℝ)..(π / 2),
      Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (QJ c s θ) := by
  unfold JsDeriv
  have hgJc : (fun θ : ℝ => gJc c s θ) =
      fun θ => -(Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (QJ c s θ)) := by
    funext θ; unfold gJc; ring
  rw [hgJc, intervalIntegral.integral_neg, neg_neg]

lemma IsDeriv_bound (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    ((π / 2) / Real.sqrt ((-1 - Abar s) * (1 - c))) ≤ -IsDeriv c s := by
  have hpi : (0:ℝ) ≤ π / 2 := by positivity
  have hQ : ∀ θ : ℝ, 0 < QI c s θ := fun θ => QI_pos hA hc θ
  have hα : 0 < -1 - Abar s := by linarith
  have hw : 0 < 1 - c := by linarith
  have hdenpos : 0 < Real.sqrt ((-1 - Abar s) * (1 - c)) :=
    Real.sqrt_pos.mpr (mul_pos hα hw)
  have hint : IntervalIntegrable (fun θ : ℝ => 1 / Real.sqrt (QI c s θ)) volume (0:ℝ) (π / 2) := by
    have hden : Continuous (fun θ : ℝ => Real.sqrt (QI c s θ)) := (continuous_QI c s).sqrt
    have hne : ∀ θ : ℝ, Real.sqrt (QI c s θ) ≠ 0 := by
      intro θ; exact (Real.sqrt_pos.mpr (hQ θ)).ne'
    exact (continuousOn_const.div hden.continuousOn (fun θ _ => hne θ)).intervalIntegrable_of_Icc hpi
  have hconst : IntervalIntegrable (fun _ : ℝ => 1 / Real.sqrt ((-1 - Abar s) * (1 - c)))
      volume (0:ℝ) (π / 2) := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hpi hconst hint (f := fun _ : ℝ =>
      1 / Real.sqrt ((-1 - Abar s) * (1 - c))) (g := fun θ : ℝ => 1 / Real.sqrt (QI c s θ))
    (by intro θ hθ; apply one_div_le_one_div_of_le
        · exact Real.sqrt_pos.mpr (hQ θ)
        · apply Real.sqrt_le_sqrt
          unfold QI
          have htle : c + (-1 - c) * Real.sin θ ^ 2 ≤ -1 := by
            have hu : 0 ≤ -1 - c := by linarith
            nlinarith [Real.sin_sq_le_one θ]
          have htAge : 0 ≤ (c + (-1 - c) * Real.sin θ ^ 2) - Abar s := by
            have hu : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := by positivity
            linarith
          have hfac1 : 0 ≤ 2 + (-1 - c) * Real.cos θ ^ 2 := by positivity
          have h1 : (c + (-1 - c) * Real.sin θ ^ 2) - Abar s ≤ -1 - Abar s := by linarith
          have h2 : 2 + (-1 - c) * Real.cos θ ^ 2 ≤ 1 - c := by
            have := Real.cos_sq_le_one θ
            nlinarith
          have hposA : 0 < (c + (-1 - c) * Real.sin θ ^ 2) - Abar s := by
            have hu : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := by positivity
            linarith
          have hposB : 0 < 2 + (-1 - c) * Real.cos θ ^ 2 := by positivity
          nlinarith [mul_le_mul h1 h2 hfac1 (by linarith : 0 ≤ -1 - Abar s)])
  have hval : (∫ _ in (0:ℝ)..(π / 2), 1 / Real.sqrt ((-1 - Abar s) * (1 - c))) =
      (π / 2) * (1 / Real.sqrt ((-1 - Abar s) * (1 - c))) := by
    simp
  rw [neg_IsDeriv_eq]
  have := hmono
  rw [hval] at this
  have heq : (π / 2) * (1 / Real.sqrt ((-1 - Abar s) * (1 - c))) =
      (π / 2) / Real.sqrt ((-1 - Abar s) * (1 - c)) := by ring
  linarith

lemma JsDeriv_bound (c s : ℝ) (hs : s ∈ Icc sLo sHi) (hA : Abar s < c) (hc : c < -1)
    (hR : 1 < Rbar s) :
    -JsDeriv c s ≤ Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) := by
  have hpi : (0:ℝ) ≤ π / 2 := by positivity
  have hQ : ∀ θ : ℝ, 0 < QJ c s θ := fun θ => QJ_pos hA hc hR θ
  have hv : 0 ≤ Rbar s - 1 := by linarith
  have hα : 0 < 1 - Abar s := by linarith
  have hw : 0 < 1 - c := by linarith
  have hdenpos : 0 < Real.sqrt (2 * (1 - Abar s) * (1 - c)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hcont : ContinuousOn (fun θ : ℝ =>
      Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (QJ c s θ)) (Icc 0 (π / 2)) := by
    have hnum : Continuous (fun θ : ℝ => Real.sqrt (Rbar s - 1) * Real.cos θ) :=
      continuous_const.mul Real.continuous_cos
    have hden : Continuous (fun θ : ℝ => Real.sqrt (QJ c s θ)) := (continuous_QJ c s).sqrt
    have hne : ∀ θ : ℝ, Real.sqrt (QJ c s θ) ≠ 0 := by
      intro θ; exact (Real.sqrt_pos.mpr (hQ θ)).ne'
    exact hnum.continuousOn.div hden.continuousOn (fun θ _ => hne θ)
  have hint : IntervalIntegrable (fun θ : ℝ =>
      Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (QJ c s θ)) volume (0:ℝ) (π / 2) :=
    hcont.intervalIntegrable_of_Icc hpi
  have hcomp : ContinuousOn (fun θ : ℝ =>
      Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) * Real.cos θ)
      (Icc 0 (π / 2)) := by
    exact (continuousOn_const.mul Real.continuous_cos.continuousOn)
  have hcompint : IntervalIntegrable (fun θ : ℝ =>
      Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) * Real.cos θ)
      volume (0:ℝ) (π / 2) := hcomp.intervalIntegrable_of_Icc hpi
  have hmono := intervalIntegral.integral_mono_on hpi hint hcompint
    (f := fun θ : ℝ => Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (QJ c s θ))
    (g := fun θ : ℝ => Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) * Real.cos θ)
    (by
      intro θ hθ
      have hcos : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      have hvpos : 0 < Rbar s - 1 := by linarith
      have hqpos : 0 < QJ c s θ := hQ θ
      have hQge : 2 * (1 - Abar s) * (1 - c) ≤ QJ c s θ := by
        unfold QJ
        have ht1 : 1 + (Rbar s - 1) * Real.sin θ ^ 2 - c ≥ 1 - c := by
          have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
          linarith
        have ht2 : 1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s ≥ 1 - Abar s := by
          have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
          linarith
        have ht3 : 2 + (Rbar s - 1) * Real.sin θ ^ 2 ≥ 2 := by
          have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
          linarith
        have h1 : 0 ≤ 1 - c := by linarith
        have h2 : 0 ≤ 1 - Abar s := by linarith
        have hm12 : (1 - c) * (1 - Abar s) ≤
            (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) *
              (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) :=
          mul_le_mul ht1 ht2 h2 (by linarith)
        have hm123 : ((1 - c) * (1 - Abar s)) * 2 ≤
            ((1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) *
              (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) *
              (2 + (Rbar s - 1) * Real.sin θ ^ 2) :=
          mul_le_mul hm12 ht3 (by norm_num) (by nlinarith [h1, h2])
        nlinarith [hm123]
      have hsqrtge : Real.sqrt (2 * (1 - Abar s) * (1 - c)) ≤ Real.sqrt (QJ c s θ) :=
        Real.sqrt_le_sqrt hQge
      have h1 : Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (QJ c s θ) ≤
          Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (2 * (1 - Abar s) * (1 - c)) := by
        apply div_le_div_of_nonneg_left
        · positivity
        · exact hdenpos
        · exact hsqrtge
      have h2 : Real.sqrt (Rbar s - 1) * Real.cos θ / Real.sqrt (2 * (1 - Abar s) * (1 - c)) =
          Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) * Real.cos θ := by ring
      linarith)
  rw [neg_JsDeriv_eq]
  have hval : (∫ θ in (0:ℝ)..(π / 2),
      Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) * Real.cos θ) =
      Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) := by
    rw [intervalIntegral.integral_const_mul]
    have := integral_cos_zero_pi_div_two
    rw [this, mul_one]
  rw [hval] at hmono
  exact hmono

lemma Deriv_comparison (c s : ℝ) (hs : s ∈ Icc sLo sHi) (hA : Abar s < c) (hc : c < -1)
    (hR : 1 < Rbar s) :
    IsDeriv c s < JsDeriv c s ∧ JsDeriv c s < 0 := by
  have hb1 := IsDeriv_bound c s hA hc
  have hb2 := JsDeriv_bound c s hs hA hc hR
  have hAc := Abar_window_coarse hs
  have hRc := Rbar_window_coarse hs
  have hpi := pi_bounds
  have hα : 0 < -1 - Abar s := by linarith [hAc.2]
  have hw : 0 < 1 - c := by linarith
  have hv : 0 < Rbar s - 1 := by linarith [hR]
  have hsqrt_rest : 0 < Real.sqrt ((-1 - Abar s) * (1 - c)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsqrts : Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) <
      (π / 2) / Real.sqrt ((-1 - Abar s) * (1 - c)) := by
    have hAα : -1 - Abar s < 61 := by linarith [hAc.1]
    have hAα2 : 59 < -1 - Abar s := by linarith [hAc.2]
    have hvle : Rbar s - 1 < (3 : ℝ) / 2 := by linarith
    have hA2 : (1 - Abar s) = (-1 - Abar s) + 2 := by ring
    have hcore : (Rbar s - 1) * (-1 - Abar s) < ((π / 2) ^ 2) * (2 * (1 - Abar s)) := by
      have hp : (π / 2) ^ 2 > (3 : ℝ) / 2 := by nlinarith [hpi.1]
      have h1 : 0 < Rbar s - 1 := hv
      have h2 : 0 < -1 - Abar s := hα
      nlinarith [hvle, hAα, hAα2, hp, h1, h2, hA2]
    have hlhs : Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) =
        Real.sqrt ((Rbar s - 1) / (2 * (1 - Abar s) * (1 - c))) := by
      rw [Real.sqrt_div hv.le]
    have hrhs : (π / 2) / Real.sqrt ((-1 - Abar s) * (1 - c)) =
        Real.sqrt (((π / 2) ^ 2) / ((-1 - Abar s) * (1 - c))) := by
      rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ (π / 2) ^ 2),
        Real.sqrt_sq (by positivity : (0:ℝ) ≤ π / 2)]
    rw [hlhs, hrhs]
    apply Real.sqrt_lt_sqrt
    · have hnum : 0 ≤ Rbar s - 1 := le_of_lt hv
      have hden : 0 < 2 * (1 - Abar s) * (1 - c) := by
        have : 0 < 1 - Abar s := by linarith
        positivity
      exact div_nonneg hnum hden.le
    · have h2pos : (0:ℝ) < 2 * (1 - Abar s) * (1 - c) := by
        have : 0 < 1 - Abar s := by linarith
        positivity
      have h1pos : (0:ℝ) < (-1 - Abar s) * (1 - c) := mul_pos hα hw
      rw [div_lt_div_iff₀ h2pos h1pos]
      nlinarith [hcore, hw]
  have hneg := JsDeriv_neg c s hA hc hR
  constructor
  · linarith
  · exact hneg

lemma integral_sin_sq_zero_pi_div_two :
    (∫ θ in (0:ℝ)..(π / 2), Real.sin θ ^ 2) = π / 4 := by
  have hpi : (0:ℝ) ≤ π / 2 := by positivity
  have hderiv : ∀ θ ∈ Ioo (0:ℝ) (π / 2),
      HasDerivAt (fun z => z / 2 - Real.sin (2 * z) / 4) (Real.sin θ ^ 2) θ := by
    intro θ _
    have h2 : HasDerivAt (fun z : ℝ => 2 * z) 2 θ := by
      have h := (hasDerivAt_id θ).const_mul (2 : ℝ)
      convert h using 1
      · funext z; simp
      · ring
    have hsin : HasDerivAt (fun z : ℝ => Real.sin (2 * z)) (Real.cos (2 * θ) * 2) θ := by
      have h := (Real.hasDerivAt_sin (2 * θ)).comp θ h2
      simpa [Function.comp_def] using h
    have hlin : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) θ := by
      have h := (hasDerivAt_id θ).const_mul (1 / 2 : ℝ)
      convert h using 1
      · funext z; simp [div_eq_mul_inv, mul_comm]
      · ring
    have hsub := hlin.sub (hsin.const_mul (1 / 4 : ℝ))
    have hval : (1 / 2 : ℝ) - (1 / 4) * (Real.cos (2 * θ) * 2) = Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    convert hsub using 1
    · funext z; simp; ring
    · rw [← hval]
  have hcont : ContinuousOn (fun z : ℝ => z / 2 - Real.sin (2 * z) / 4) (Icc 0 (π / 2)) := by fun_prop
  have hint : IntervalIntegrable (fun θ : ℝ => Real.sin θ ^ 2) volume (0:ℝ) (π / 2) :=
    (by fun_prop : ContinuousOn (fun θ : ℝ => Real.sin θ ^ 2) (Icc 0 (π / 2))).intervalIntegrable_of_Icc hpi
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi hcont hderiv hint
  rw [hFTC]
  have hsinpi : Real.sin (2 * (π / 2)) = 0 := by
    rw [show 2 * (π / 2) = π by ring, Real.sin_pi]
  rw [hsinpi, show 2 * 0 = (0:ℝ) by norm_num, Real.sin_zero]
  ring

lemma window_mem_open {s : ℝ} (hs : s ∈ Icc sLo sHi) : 0 < s ∧ s < 1 / 8 := by
  have h1 : sLo = 2650 / 100000 := rfl
  have h2 : sHi = 2651 / 100000 := rfl
  constructor <;> linarith [hs.1, hs.2]

lemma Pval_pos_of_gt_A (s c : ℝ) (hs : s ∈ Icc sLo sHi)
    (hA1 : Abar s < c) (hc1 : c < -1) (hulow : (58 : ℝ) < -1 - c) :
    0 < Is c s - Js c s := by
  have hA := Abar_window_coarse hs
  have hR := Rbar_window_coarse hs
  have hRl := Rbar_window_lower hs
  have hopen := window_mem_open hs
  have hR1 : 1 < Rbar s := by linarith
  have hIs_eq : Is c s = ∫ θ in (0:ℝ)..(π / 2), gIth c s θ :=
    Is_eq_theta c s hc1 hA1
  have hJs_eq : Js c s = ∫ θ in (0:ℝ)..(π / 2), gJth c s θ :=
    Js_eq_theta c s hA1 hc1 hR1
  -- lower bound on Is
  have hα : -1 - Abar s = 59 * 0 + (-1 - Abar s) := by ring
  have hAlim : 1 - Abar s < 62 := by linarith [hA.1]
  have hApos : 0 < 1 - Abar s := by linarith [hA.2]
  have hpi : (0:ℝ) ≤ π / 2 := by positivity
  have hcontI : ContinuousOn (fun θ : ℝ => gIth c s θ) (Icc 0 (π / 2)) :=
    continuousOn_gIth c s hA1 hc1
  have hcontF : ContinuousOn (fun θ : ℝ => 4 * (-1 - c) * Real.sin θ ^ 2 / (1 - Abar s))
      (Icc 0 (π / 2)) := by fun_prop
  have hmonoI := intervalIntegral.integral_mono_on hpi (hcontF.intervalIntegrable_of_Icc (μ := volume) hpi)
    (hcontI.intervalIntegrable_of_Icc hpi)
    (f := fun θ : ℝ => 4 * (-1 - c) * Real.sin θ ^ 2 / (1 - Abar s))
    (g := fun θ : ℝ => gIth c s θ)
    (by
      intro θ hθ
      have hu : 0 < -1 - c := by linarith
      have hX : 0 < (c + (-1 - c) * Real.sin θ ^ 2) - Abar s := by
        have : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := by positivity
        linarith
      have hY : 0 < 2 + (-1 - c) * Real.cos θ ^ 2 := by positivity
      have hsum : ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) +
          (2 + (-1 - c) * Real.cos θ ^ 2) = 1 - Abar s := by
        have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith
      have hsqrt_le : Real.sqrt (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c) * Real.cos θ ^ 2)) ≤ (1 - Abar s) / 2 := by
        have hsq : ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
            (2 + (-1 - c) * Real.cos θ ^ 2) ≤ ((1 - Abar s) / 2) ^ 2 := by
          nlinarith [sq_nonneg (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) -
            (2 + (-1 - c) * Real.cos θ ^ 2)), hsum, hX, hY]
        calc Real.sqrt (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
              (2 + (-1 - c) * Real.cos θ ^ 2))
            ≤ Real.sqrt (((1 - Abar s) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = (1 - Abar s) / 2 := by rw [Real.sqrt_sq (by positivity)]
      have hsqrt_pos : 0 < Real.sqrt (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c) * Real.cos θ ^ 2)) := Real.sqrt_pos.mpr (mul_pos hX hY)
      unfold gIth
      have hnum_nonneg : 0 ≤ 2 * (-1 - c) * Real.sin θ ^ 2 := by positivity
      have hden_le : Real.sqrt (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c) * Real.cos θ ^ 2)) ≤ (1 - Abar s) / 2 := hsqrt_le
      have hden_pos : 0 < Real.sqrt (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c) * Real.cos θ ^ 2)) := hsqrt_pos
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 1 - Abar s) hden_pos]
      nlinarith [hden_le, hnum_nonneg, hApos, hden_pos])
  have hIs_lower : (2 : ℝ) < Is c s := by
    rw [hIs_eq]
    calc (2 : ℝ) < π * (-1 - c) / (1 - Abar s) := by
          have hp : π > 3.14 := by linarith [pi_bounds.1]
          rw [lt_div_iff₀ hApos]
          nlinarith [hulow, hAlim, hp]
      _ = ∫ θ in (0:ℝ)..(π / 2), 4 * (-1 - c) * Real.sin θ ^ 2 / (1 - Abar s) := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
          have hsin := integral_sin_sq_zero_pi_div_two
          rw [hsin]
          field_simp
      _ ≤ ∫ θ in (0:ℝ)..(π / 2), gIth c s θ := hmonoI
  -- upper bound on Js
  have hcontJ : ContinuousOn (fun θ : ℝ => gJth c s θ) (Icc 0 (π / 2)) :=
    continuousOn_gJth c s hA1 hc1 hR1
  have hcontG : ContinuousOn (fun θ : ℝ => Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ)
      (Icc 0 (π / 2)) := by fun_prop
  have hmonoJ := intervalIntegral.integral_mono_on hpi
    (hcontJ.intervalIntegrable_of_Icc (μ := volume) hpi) (hcontG.intervalIntegrable_of_Icc (μ := volume) hpi)
    (f := fun θ : ℝ => gJth c s θ)
    (g := fun θ : ℝ => Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ)
    (by
      intro θ hθ
      have hv : 0 < Rbar s - 1 := by linarith
      have hcos : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      set ht : ℝ := 1 + (Rbar s - 1) * Real.sin θ ^ 2 with htdef
      have hsin0 : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
      have htc : 0 < ht - c := by rw [htdef]; linarith [hc1]
      have htA : 0 < ht - Abar s := by rw [htdef]; linarith [hA1, hc1]
      have htc_lt : ht - c < ht - Abar s := by linarith
      have hratio : Real.sqrt (ht - c) / Real.sqrt (ht - Abar s) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr htA)]
        exact Real.sqrt_le_sqrt htc_lt.le
      have h2v : Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) ≥ Real.sqrt 2 := by
        apply Real.sqrt_le_sqrt
        linarith
      have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h2pos : 0 < 2 + (Rbar s - 1) * Real.sin θ ^ 2 := by linarith
      unfold gJth
      change 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
          Real.sqrt (ht - c) / Real.sqrt ((ht - Abar s) * (2 + (Rbar s - 1) * Real.sin θ ^ 2))
        ≤ Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ
      rw [Real.sqrt_mul htA.le]
      have hsqA : 0 < Real.sqrt (ht - Abar s) := Real.sqrt_pos.mpr htA
      have hsq2 : 0 < Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) := Real.sqrt_pos.mpr h2pos
      have hfact : 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
            Real.sqrt (ht - c) / (Real.sqrt (ht - Abar s) *
              Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2)) =
          2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
            (Real.sqrt (ht - c) / Real.sqrt (ht - Abar s)) /
            Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) := by
        field_simp [hsqA.ne', hsq2.ne']
      rw [hfact]
      have hcorr : 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
          (Real.sqrt (ht - c) / Real.sqrt (ht - Abar s)) /
          Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) ≤
          Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ := by
        have hnum_nonneg : 0 ≤ 2 * Real.sqrt (Rbar s - 1) * Real.cos θ := by positivity
        have hstep1 : 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
            (Real.sqrt (ht - c) / Real.sqrt (ht - Abar s)) /
            Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) ≤
            (2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1) / Real.sqrt 2 := by
          have hA_le : 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
              (Real.sqrt (ht - c) / Real.sqrt (ht - Abar s)) ≤
              2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1 :=
            mul_le_mul_of_nonneg_left hratio hnum_nonneg
          have hden_pos : 0 < Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) := hsq2
          have hstep_a := div_le_div_of_nonneg_right hA_le hden_pos.le
          have hstep_b := div_le_div_of_nonneg_left hnum_nonneg hsqrt_2 h2v
          have hstep_b' : 2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1 /
              Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) ≤
              2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1 / Real.sqrt 2 := by
            simpa only [mul_one] using hstep_b
          linarith
        have hconst : 2 * Real.sqrt (Rbar s - 1) / Real.sqrt 2 =
            Real.sqrt (2 * (Rbar s - 1)) := by
          have h2sqrt : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
            have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
            field_simp [hpos.ne']
            rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
          calc 2 * Real.sqrt (Rbar s - 1) / Real.sqrt 2
              = (2 / Real.sqrt 2) * Real.sqrt (Rbar s - 1) := by ring
            _ = Real.sqrt 2 * Real.sqrt (Rbar s - 1) := by rw [h2sqrt]
            _ = Real.sqrt (2 * (Rbar s - 1)) := by
                rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        have heq : (2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1) / Real.sqrt 2 =
            Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ := by
          calc (2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1) / Real.sqrt 2
              = (2 * Real.sqrt (Rbar s - 1) / Real.sqrt 2) * Real.cos θ := by ring
            _ = Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ := by rw [hconst]
        linarith
      linarith)
  have hJs_upper : Js c s < 2 := by
    rw [hJs_eq]
    have hval : (∫ θ in (0:ℝ)..(π / 2), Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ) =
        Real.sqrt (2 * (Rbar s - 1)) := by
      rw [intervalIntegral.integral_const_mul]
      have hc1 := integral_cos_zero_pi_div_two
      rw [hc1, mul_one]
    have hle : Js c s ≤ Real.sqrt (2 * (Rbar s - 1)) := by
      rw [hJs_eq]; rwa [hval] at hmonoJ
    have hlt : Real.sqrt (2 * (Rbar s - 1)) < 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)]
      have : Rbar s < (5:ℝ)/2 := hR
      nlinarith
    linarith
  linarith

lemma Pval_pos_at_left (s : ℝ) (hs : s ∈ Icc sLo sHi) :
    0 < Is (Abar s + 1 / 1000) s - Js (Abar s + 1 / 1000) s := by
  have hA := Abar_window_coarse hs
  have hR := Rbar_window_coarse hs
  have hRl := Rbar_window_lower hs
  have hopen := window_mem_open hs
  have hR1 : 1 < Rbar s := by linarith
  set c1 : ℝ := Abar s + 1 / 1000 with hc1def
  have hA1 : Abar s < c1 := by linarith
  have hc1 : c1 < -1 := by linarith [hA.2]
  have hIs_eq : Is c1 s = ∫ θ in (0:ℝ)..(π / 2), gIth c1 s θ :=
    Is_eq_theta c1 s hc1 hA1
  have hJs_eq : Js c1 s = ∫ θ in (0:ℝ)..(π / 2), gJth c1 s θ :=
    Js_eq_theta c1 s hA1 hc1 hR1
  -- lower bound on Is
  have hα : -1 - Abar s = 59 * 0 + (-1 - Abar s) := by ring
  have hulow : (58 : ℝ) < -1 - c1 := by
    rw [hc1def]; linarith [hA.1]
  have hAlim : 1 - Abar s < 62 := by linarith [hA.1]
  have hApos : 0 < 1 - Abar s := by linarith [hA.2]
  have hpi : (0:ℝ) ≤ π / 2 := by positivity
  have hcontI : ContinuousOn (fun θ : ℝ => gIth c1 s θ) (Icc 0 (π / 2)) :=
    continuousOn_gIth c1 s hA1 hc1
  have hcontF : ContinuousOn (fun θ : ℝ => 4 * (-1 - c1) * Real.sin θ ^ 2 / (1 - Abar s))
      (Icc 0 (π / 2)) := by fun_prop
  have hmonoI := intervalIntegral.integral_mono_on hpi (hcontF.intervalIntegrable_of_Icc (μ := volume) hpi)
    (hcontI.intervalIntegrable_of_Icc hpi)
    (f := fun θ : ℝ => 4 * (-1 - c1) * Real.sin θ ^ 2 / (1 - Abar s))
    (g := fun θ : ℝ => gIth c1 s θ)
    (by
      intro θ hθ
      have hu : 0 < -1 - c1 := by linarith
      have hX : 0 < (c1 + (-1 - c1) * Real.sin θ ^ 2) - Abar s := by
        have : 0 ≤ (-1 - c1) * Real.sin θ ^ 2 := by positivity
        linarith
      have hY : 0 < 2 + (-1 - c1) * Real.cos θ ^ 2 := by positivity
      have hsum : ((c1 + (-1 - c1) * Real.sin θ ^ 2) - Abar s) +
          (2 + (-1 - c1) * Real.cos θ ^ 2) = 1 - Abar s := by
        have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith
      have hsqrt_le : Real.sqrt (((c1 + (-1 - c1) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c1) * Real.cos θ ^ 2)) ≤ (1 - Abar s) / 2 := by
        have hsq : ((c1 + (-1 - c1) * Real.sin θ ^ 2) - Abar s) *
            (2 + (-1 - c1) * Real.cos θ ^ 2) ≤ ((1 - Abar s) / 2) ^ 2 := by
          nlinarith [sq_nonneg (((c1 + (-1 - c1) * Real.sin θ ^ 2) - Abar s) -
            (2 + (-1 - c1) * Real.cos θ ^ 2)), hsum, hX, hY]
        calc Real.sqrt (((c1 + (-1 - c1) * Real.sin θ ^ 2) - Abar s) *
              (2 + (-1 - c1) * Real.cos θ ^ 2))
            ≤ Real.sqrt (((1 - Abar s) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = (1 - Abar s) / 2 := by rw [Real.sqrt_sq (by positivity)]
      have hsqrt_pos : 0 < Real.sqrt (((c1 + (-1 - c1) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c1) * Real.cos θ ^ 2)) := Real.sqrt_pos.mpr (mul_pos hX hY)
      unfold gIth
      have hnum_nonneg : 0 ≤ 2 * (-1 - c1) * Real.sin θ ^ 2 := by positivity
      have hden_le : Real.sqrt (((c1 + (-1 - c1) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c1) * Real.cos θ ^ 2)) ≤ (1 - Abar s) / 2 := hsqrt_le
      have hden_pos : 0 < Real.sqrt (((c1 + (-1 - c1) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c1) * Real.cos θ ^ 2)) := hsqrt_pos
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 1 - Abar s) hden_pos]
      nlinarith [hden_le, hnum_nonneg, hApos, hden_pos])
  have hIs_lower : (2 : ℝ) < Is c1 s := by
    rw [hIs_eq]
    calc (2 : ℝ) < π * (-1 - c1) / (1 - Abar s) := by
          have hp : π > 3.14 := by linarith [pi_bounds.1]
          rw [lt_div_iff₀ hApos]
          nlinarith [hulow, hAlim, hp]
      _ = ∫ θ in (0:ℝ)..(π / 2), 4 * (-1 - c1) * Real.sin θ ^ 2 / (1 - Abar s) := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
          have hsin := integral_sin_sq_zero_pi_div_two
          rw [hsin]
          field_simp
      _ ≤ ∫ θ in (0:ℝ)..(π / 2), gIth c1 s θ := hmonoI
  -- upper bound on Js
  have hcontJ : ContinuousOn (fun θ : ℝ => gJth c1 s θ) (Icc 0 (π / 2)) :=
    continuousOn_gJth c1 s hA1 hc1 hR1
  have hcontG : ContinuousOn (fun θ : ℝ => Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ)
      (Icc 0 (π / 2)) := by fun_prop
  have hmonoJ := intervalIntegral.integral_mono_on hpi
    (hcontJ.intervalIntegrable_of_Icc (μ := volume) hpi) (hcontG.intervalIntegrable_of_Icc (μ := volume) hpi)
    (f := fun θ : ℝ => gJth c1 s θ)
    (g := fun θ : ℝ => Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ)
    (by
      intro θ hθ
      have hv : 0 < Rbar s - 1 := by linarith
      have hcos : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      set ht : ℝ := 1 + (Rbar s - 1) * Real.sin θ ^ 2 with htdef
      have hsin0 : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
      have htc : 0 < ht - c1 := by rw [htdef]; linarith [hc1]
      have htA : 0 < ht - Abar s := by rw [htdef]; linarith [hA1, hc1]
      have htc_lt : ht - c1 < ht - Abar s := by linarith
      have hratio : Real.sqrt (ht - c1) / Real.sqrt (ht - Abar s) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr htA)]
        exact Real.sqrt_le_sqrt htc_lt.le
      have h2v : Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) ≥ Real.sqrt 2 := by
        apply Real.sqrt_le_sqrt
        linarith
      have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h2pos : 0 < 2 + (Rbar s - 1) * Real.sin θ ^ 2 := by linarith
      unfold gJth
      change 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
          Real.sqrt (ht - c1) / Real.sqrt ((ht - Abar s) * (2 + (Rbar s - 1) * Real.sin θ ^ 2))
        ≤ Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ
      rw [Real.sqrt_mul htA.le]
      have hsqA : 0 < Real.sqrt (ht - Abar s) := Real.sqrt_pos.mpr htA
      have hsq2 : 0 < Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) := Real.sqrt_pos.mpr h2pos
      have hfact : 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
            Real.sqrt (ht - c1) / (Real.sqrt (ht - Abar s) *
              Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2)) =
          2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
            (Real.sqrt (ht - c1) / Real.sqrt (ht - Abar s)) /
            Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) := by
        field_simp [hsqA.ne', hsq2.ne']
      rw [hfact]
      have hcorr : 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
          (Real.sqrt (ht - c1) / Real.sqrt (ht - Abar s)) /
          Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) ≤
          Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ := by
        have hnum_nonneg : 0 ≤ 2 * Real.sqrt (Rbar s - 1) * Real.cos θ := by positivity
        have hstep1 : 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
            (Real.sqrt (ht - c1) / Real.sqrt (ht - Abar s)) /
            Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) ≤
            (2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1) / Real.sqrt 2 := by
          have hA_le : 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
              (Real.sqrt (ht - c1) / Real.sqrt (ht - Abar s)) ≤
              2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1 :=
            mul_le_mul_of_nonneg_left hratio hnum_nonneg
          have hden_pos : 0 < Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) := hsq2
          have hstep_a := div_le_div_of_nonneg_right hA_le hden_pos.le
          have hstep_b := div_le_div_of_nonneg_left hnum_nonneg hsqrt_2 h2v
          have hstep_b' : 2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1 /
              Real.sqrt (2 + (Rbar s - 1) * Real.sin θ ^ 2) ≤
              2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1 / Real.sqrt 2 := by
            simpa only [mul_one] using hstep_b
          linarith
        have hconst : 2 * Real.sqrt (Rbar s - 1) / Real.sqrt 2 =
            Real.sqrt (2 * (Rbar s - 1)) := by
          have h2sqrt : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
            have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
            field_simp [hpos.ne']
            rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
          calc 2 * Real.sqrt (Rbar s - 1) / Real.sqrt 2
              = (2 / Real.sqrt 2) * Real.sqrt (Rbar s - 1) := by ring
            _ = Real.sqrt 2 * Real.sqrt (Rbar s - 1) := by rw [h2sqrt]
            _ = Real.sqrt (2 * (Rbar s - 1)) := by
                rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        have heq : (2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1) / Real.sqrt 2 =
            Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ := by
          calc (2 * Real.sqrt (Rbar s - 1) * Real.cos θ * 1) / Real.sqrt 2
              = (2 * Real.sqrt (Rbar s - 1) / Real.sqrt 2) * Real.cos θ := by ring
            _ = Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ := by rw [hconst]
        linarith
      linarith)
  have hJs_upper : Js c1 s < 2 := by
    rw [hJs_eq]
    have hval : (∫ θ in (0:ℝ)..(π / 2), Real.sqrt (2 * (Rbar s - 1)) * Real.cos θ) =
        Real.sqrt (2 * (Rbar s - 1)) := by
      rw [intervalIntegral.integral_const_mul]
      have hc := integral_cos_zero_pi_div_two
      rw [hc, mul_one]
    have hle : Js c1 s ≤ Real.sqrt (2 * (Rbar s - 1)) := by
      rw [hJs_eq]; rwa [hval] at hmonoJ
    have hlt : Real.sqrt (2 * (Rbar s - 1)) < 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)]
      have : Rbar s < (5:ℝ)/2 := hR
      nlinarith
    linarith
  linarith

lemma Pval_neg_at_right (s : ℝ) (hs : s ∈ Icc sLo sHi) :
    Is (-1 - 1 / 1000) s - Js (-1 - 1 / 1000) s < 0 := by
  have hA := Abar_window_coarse hs
  have hR := Rbar_window_coarse hs
  have hRl := Rbar_window_lower hs
  have hopen := window_mem_open hs
  have hR1 : 1 < Rbar s := by linarith
  set c2 : ℝ := -1 - 1 / 1000 with hc2def
  have hc2val : c2 = (-1001 : ℝ) / 1000 := by rw [hc2def]; norm_num
  have hc2big : (-60 : ℝ) < c2 := by rw [hc2val]; norm_num
  have hA2 : Abar s < c2 := by linarith [hA.2, hc2big]
  have hc2 : c2 < -1 := by rw [hc2def]; norm_num
  have hIs_eq : Is c2 s = ∫ θ in (0:ℝ)..(π / 2), gIth c2 s θ :=
    Is_eq_theta c2 s hc2 hA2
  have hJs_eq : Js c2 s = ∫ θ in (0:ℝ)..(π / 2), gJth c2 s θ :=
    Js_eq_theta c2 s hA2 hc2 hR1
  have hpi : (0:ℝ) ≤ π / 2 := by positivity
  -- Is upper
  have hcontI : ContinuousOn (fun θ : ℝ => gIth c2 s θ) (Icc 0 (π / 2)) :=
    continuousOn_gIth c2 s hA2 hc2
  have hcontC : ContinuousOn (fun _ : ℝ => (1 : ℝ) / 100) (Icc 0 (π / 2)) := continuousOn_const
  have hmonoI := intervalIntegral.integral_mono_on hpi
    (hcontI.intervalIntegrable_of_Icc (μ := volume) hpi) (hcontC.intervalIntegrable_of_Icc (μ := volume) hpi)
    (f := fun θ : ℝ => gIth c2 s θ) (g := fun _ : ℝ => (1 : ℝ) / 100)
    (by
      intro θ hθ
      have hu : -1 - c2 = 1 / 1000 := by rw [hc2def]; norm_num
      have hX : (c2 + (-1 - c2) * Real.sin θ ^ 2) - Abar s > 58 := by
        have h0 : 0 ≤ (-1 - c2) * Real.sin θ ^ 2 := by positivity
        rw [hc2def] at *; linarith [hA.1]
      have hY : 2 + (-1 - c2) * Real.cos θ ^ 2 ≥ 2 := by
        have : 0 ≤ (-1 - c2) * Real.cos θ ^ 2 := by positivity
        linarith
      have hprod : ((c2 + (-1 - c2) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c2) * Real.cos θ ^ 2) ≥ 116 := by nlinarith
      have hsqrt : Real.sqrt (((c2 + (-1 - c2) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c2) * Real.cos θ ^ 2)) ≥ 10 := by
        have hpos : 0 ≤ ((c2 + (-1 - c2) * Real.sin θ ^ 2) - Abar s) *
            (2 + (-1 - c2) * Real.cos θ ^ 2) := by nlinarith
        have h100 : (100 : ℝ) ≤ ((c2 + (-1 - c2) * Real.sin θ ^ 2) - Abar s) *
            (2 + (-1 - c2) * Real.cos θ ^ 2) := by nlinarith
        calc Real.sqrt (((c2 + (-1 - c2) * Real.sin θ ^ 2) - Abar s) *
              (2 + (-1 - c2) * Real.cos θ ^ 2))
            ≥ Real.sqrt 100 := Real.sqrt_le_sqrt h100
          _ = 10 := by rw [show (100:ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      unfold gIth
      have hnum_le : 2 * (-1 - c2) * Real.sin θ ^ 2 ≤ 2 * (1 / 1000) := by
        rw [hu]; nlinarith [Real.sin_sq_le_one θ]
      have hsqrt_pos : 0 < Real.sqrt (((c2 + (-1 - c2) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c2) * Real.cos θ ^ 2)) := by
        apply Real.sqrt_pos.mpr; nlinarith
      rw [div_le_iff₀ hsqrt_pos]
      have hsqrt10 : (10:ℝ) ≤ Real.sqrt (((c2 + (-1 - c2) * Real.sin θ ^ 2) - Abar s) *
          (2 + (-1 - c2) * Real.cos θ ^ 2)) := hsqrt
      have hnum500 : 2 * (-1 - c2) * Real.sin θ ^ 2 ≤ (1 : ℝ) / 500 := by linarith [hnum_le]
      have hrhs : (1 : ℝ) / 100 * 10 ≤ (1 : ℝ) / 100 *
          Real.sqrt (((c2 + (-1 - c2) * Real.sin θ ^ 2) - Abar s) *
            (2 + (-1 - c2) * Real.cos θ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left hsqrt10 (by norm_num)
      linarith [hnum500, hrhs])
  have hIs_upper : Is c2 s < 1 / 10 := by
    rw [hIs_eq]
    have hle : (∫ θ in (0:ℝ)..(π / 2), gIth c2 s θ) < (1 : ℝ) / 10 := by
      have := hmonoI
      have hconst : (∫ _ in (0:ℝ)..(π / 2), (1 : ℝ) / 100) = π / 200 := by simp; ring
      rw [hconst] at this
      have hpi2 : π / 200 < (1 : ℝ) / 10 := by
        have : π < 20 := by linarith [pi_bounds.2]
        nlinarith
      linarith
    exact hle
  -- Js lower
  have hcontJ : ContinuousOn (fun θ : ℝ => gJth c2 s θ) (Icc 0 (π / 2)) :=
    continuousOn_gJth c2 s hA2 hc2 hR1
  have hcontG : ContinuousOn (fun θ : ℝ => (Real.sqrt 2 / 8) * Real.cos θ)
      (Icc 0 (π / 2)) := by fun_prop
  have hmonoJ := intervalIntegral.integral_mono_on hpi
    (hcontG.intervalIntegrable_of_Icc (μ := volume) hpi)
    (hcontJ.intervalIntegrable_of_Icc (μ := volume) hpi)
    (f := fun θ : ℝ => (Real.sqrt 2 / 8) * Real.cos θ)
    (g := fun θ : ℝ => gJth c2 s θ)
    (by
      intro θ hθ
      have hv : 1 < Rbar s - 1 := by linarith
      have hcos : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      set t : ℝ := 1 + (Rbar s - 1) * Real.sin θ ^ 2 with ht
      have ht_le : t ≤ Rbar s := by
        rw [ht]
        have : (Rbar s - 1) * Real.sin θ ^ 2 ≤ Rbar s - 1 := by
          nlinarith [Real.sin_sq_le_one θ, show 0 ≤ Rbar s - 1 by linarith]
        linarith
      have htA_le : t - Abar s ≤ 64 := by
        have : Rbar s - Abar s < 64 := by linarith [hR, hA.1]
        linarith
      have htA_pos : 0 < t - Abar s := by
        rw [ht]
        have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
        linarith [hA.2]
      have htc : t - c2 ≥ 2 := by
        rw [ht, hc2def]
        have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
        linarith
      have ht1 : t + 1 = 2 + (Rbar s - 1) * Real.sin θ ^ 2 := by rw [ht]; ring
      have ht1_le : t + 1 < 4 := by
        rw [ht1]
        have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
        have hv0 : 0 < Rbar s - 1 := by linarith
        have hleprod : (Rbar s - 1) * Real.sin θ ^ 2 ≤ Rbar s - 1 := by nlinarith [hsin, hv0]
        linarith [hR, hleprod]
      have ht1pos : 0 < t + 1 := by
        rw [ht]
        have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
        linarith
      have hprod_le : (t - Abar s) * (t + 1) ≤ 16 ^ 2 := by
        calc (t - Abar s) * (t + 1) ≤ 64 * 4 :=
              mul_le_mul htA_le ht1_le.le ht1pos.le (by norm_num)
          _ = 16 ^ 2 := by norm_num
      have hsqrt_le : Real.sqrt ((t - Abar s) * (t + 1)) ≤ 16 := by
        calc Real.sqrt ((t - Abar s) * (t + 1)) ≤ Real.sqrt (16 ^ 2) := Real.sqrt_le_sqrt hprod_le
          _ = 16 := Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 16)
      have hsqrt_ge2 : Real.sqrt 2 ≤ Real.sqrt (t - c2) := Real.sqrt_le_sqrt htc
      have hsqrt_pos : 0 < Real.sqrt ((t - Abar s) * (t + 1)) :=
        Real.sqrt_pos.mpr (mul_pos htA_pos ht1pos)
      have hnum_ge : 2 * Real.sqrt 2 * Real.cos θ ≤ 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
          Real.sqrt (t - c2) := by
        have h1 : Real.sqrt 2 ≤ Real.sqrt (Rbar s - 1) * Real.sqrt (t - c2) := by
          have hsqrv : 1 ≤ Real.sqrt (Rbar s - 1) := by
            have := Real.sqrt_le_sqrt hv.le; simpa using this
          have hsqr2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          nlinarith [hsqrv, hsqrt_ge2, Real.sqrt_nonneg (Rbar s - 1), Real.sqrt_nonneg (t - c2)]
        nlinarith [h1, hcos]
      unfold gJth
      rw [← ht]
      rw [show 2 + (Rbar s - 1) * Real.sin θ ^ 2 = t + 1 by rw [ht]; ring]
      rw [le_div_iff₀ hsqrt_pos]
      have hmul : (Real.sqrt 2 / 8) * Real.cos θ * Real.sqrt ((t - Abar s) * (t + 1)) ≤
          2 * Real.sqrt 2 * Real.cos θ := by
        have h1 : (Real.sqrt 2 / 8) * Real.cos θ * Real.sqrt ((t - Abar s) * (t + 1)) ≤
            (Real.sqrt 2 / 8) * Real.cos θ * 16 := by
          exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        have h2 : (Real.sqrt 2 / 8) * Real.cos θ * 16 = 2 * Real.sqrt 2 * Real.cos θ := by
          field_simp; ring
        linarith
      exact le_trans hmul hnum_ge)
  have hJs_lower : (1 : ℝ) / 10 < Js c2 s := by
    rw [hJs_eq]
    have hle := hmonoJ
    have hval : (∫ θ in (0:ℝ)..(π / 2), (Real.sqrt 2 / 8) * Real.cos θ) = Real.sqrt 2 / 8 := by
      rw [intervalIntegral.integral_const_mul, integral_cos_zero_pi_div_two, mul_one]
    rw [hval] at hle
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    nlinarith
  have hlt : Is c2 s < Js c2 s := lt_trans hIs_upper hJs_lower
  linarith

end CD005Scalar
