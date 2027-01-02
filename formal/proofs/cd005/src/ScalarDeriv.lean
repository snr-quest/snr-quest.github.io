import ParamDeriv
import Domain
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology

namespace CD005Scalar

/-! ## Explicit derivative integrands for the two period integrals -/

/-- The positive factor `Q_I(c,s,θ) = (t - A(s)) (2 + (-1-c) cos²θ)` under
the square root in `gIth`. -/
def QI (c s θ : ℝ) : ℝ :=
  ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
    (2 + (-1 - c) * Real.cos θ ^ 2)

/-- `c`-derivative of `QI`. -/
def QIc (c s θ : ℝ) : ℝ :=
  Real.cos θ ^ 2 * ((2 + (-1 - c) * Real.cos θ ^ 2) -
    ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s))

/-- Pointwise `c`-derivative integrand of `gIth`. -/
def gIc (c s θ : ℝ) : ℝ :=
  (-(2 * Real.sin θ ^ 2 * QI c s θ) - (-1 - c) * Real.sin θ ^ 2 * QIc c s θ) /
    (Real.sqrt (QI c s θ)) ^ 3

/-- Simplified `c`-derivative integrand of `gIth + 1/√QI` as a `θ`-derivative. -/
def Hderiv (c s θ : ℝ) : ℝ :=
  ((Real.cos θ ^ 2 - Real.sin θ ^ 2) * QI c s θ -
      (-1 - c) * Real.sin θ ^ 2 * Real.cos θ ^ 2 *
        ((2 + (-1 - c) * Real.cos θ ^ 2) -
          ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s))) / (Real.sqrt (QI c s θ)) ^ 3

/-- The derivative formula `I'(c) = -∫ dθ / sqrt(QI)` (integration by parts). -/
def gIp (c s θ : ℝ) : ℝ :=
  -1 / Real.sqrt (QI c s θ)

/-- The derivative formula `J'(c) = -√(R-1) ∫ cosθ / sqrt(QJ) dθ` where
`QJ = (t-c)(t-A)(t+1)`. -/
def QJ (c s θ : ℝ) : ℝ :=
  (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) *
    ((1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) *
      (2 + (Rbar s - 1) * Real.sin θ ^ 2))

def gJc (c s θ : ℝ) : ℝ :=
  -(Real.sqrt (Rbar s - 1) * Real.cos θ) / Real.sqrt (QJ c s θ)

lemma QI_pos {c s : ℝ} (hA : Abar s < c) (hc : c < -1) (θ : ℝ) : 0 < QI c s θ := by
  unfold QI
  have hu : 0 < -1 - c := by linarith
  have htA : 0 < (c + (-1 - c) * Real.sin θ ^ 2) - Abar s := by
    have : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := by positivity
    linarith
  have hfac : 0 < 2 + (-1 - c) * Real.cos θ ^ 2 := by positivity
  exact mul_pos htA hfac

lemma QJ_pos {c s : ℝ} (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) (θ : ℝ) :
    0 < QJ c s θ := by
  unfold QJ
  have hv : 0 < Rbar s - 1 := by linarith
  have h1 : 0 < 1 + (Rbar s - 1) * Real.sin θ ^ 2 - c := by
    have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
    linarith
  have h2 : 0 < 1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s := by
    have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
    linarith
  have h3 : 0 < 2 + (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
  exact mul_pos h1 (mul_pos h2 h3)

lemma hd_neg_one_sub (c : ℝ) : HasDerivAt (fun z : ℝ => -1 - z) (-1) c := by
  have h := (hasDerivAt_const c (-1 : ℝ)).sub (hasDerivAt_id c)
  convert h using 1
  all_goals first | (funext z; simp) | ring

lemma hd_two_neg_one_sub (c : ℝ) : HasDerivAt (fun z : ℝ => 2 * (-1 - z)) (-2) c := by
  have h := (hd_neg_one_sub c).const_mul (2 : ℝ)
  convert h using 1
  all_goals first | (funext z; simp) | ring

lemma hasDerivAt_QI (c s θ : ℝ) :
    HasDerivAt (fun z => QI c s z)
      (2 * (-1 - c) * Real.sin θ * Real.cos θ *
        ((2 + (-1 - c) * Real.cos θ ^ 2) -
          ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s))) θ := by
  unfold QI
  have hsin2 : HasDerivAt (fun z => Real.sin z ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    have h := (hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
    simpa [Function.comp_def] using h
  have hcos2 : HasDerivAt (fun z => Real.cos z ^ 2) (2 * Real.cos θ * (-Real.sin θ)) θ := by
    have h := (hasDerivAt_pow 2 (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    simpa [Function.comp_def] using h
  have ht : HasDerivAt (fun z => c + (-1 - c) * Real.sin z ^ 2)
      ((-1 - c) * (2 * Real.sin θ * Real.cos θ)) θ := by
    have h := (hsin2.const_mul (-1 - c)).const_add c
    convert h using 1
  have htA : HasDerivAt (fun z => (c + (-1 - c) * Real.sin z ^ 2) - Abar s)
      ((-1 - c) * (2 * Real.sin θ * Real.cos θ)) θ := ht.sub_const (Abar s)
  have hfac : HasDerivAt (fun z => 2 + (-1 - c) * Real.cos z ^ 2)
      ((-1 - c) * (2 * Real.cos θ * (-Real.sin θ))) θ := by
    have h := (hcos2.const_mul (-1 - c)).const_add 2
    convert h using 1
  have hmul := htA.mul hfac
  convert hmul using 1
  ring

lemma hasDerivAt_QI_c (c s θ : ℝ) :
    HasDerivAt (fun z => QI z s θ) (QIc c s θ) c := by
  unfold QI QIc
  have hl := hd_neg_one_sub c
  have ht : HasDerivAt (fun z => (z + (-1 - z) * Real.sin θ ^ 2) - Abar s)
      (1 - Real.sin θ ^ 2) c := by
    have h2 : HasDerivAt (fun z : ℝ => (-1 - z) * Real.sin θ ^ 2)
        (-(Real.sin θ ^ 2)) c := by
      have h := hl.mul_const (Real.sin θ ^ 2)
      convert h using 1
      all_goals first | ring
    have h3 := ((hasDerivAt_id c).add h2).sub_const (Abar s)
    convert h3 using 1
    funext z
    simp
  have hfac : HasDerivAt (fun z => 2 + (-1 - z) * Real.cos θ ^ 2)
      (-(Real.cos θ ^ 2)) c := by
    have h2 : HasDerivAt (fun z : ℝ => (-1 - z) * Real.cos θ ^ 2)
        (-(Real.cos θ ^ 2)) c := by
      have h := hl.mul_const (Real.cos θ ^ 2)
      convert h using 1
      all_goals first | ring
    have h := h2.const_add 2
    convert h using 1
  have hmul := ht.mul hfac
  convert hmul using 1
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [hsc]]
  ring

lemma hasDerivAt_gIth_c (c s θ : ℝ) (hA : Abar s < c) (hc : c < -1) :
    HasDerivAt (fun z => gIth z s θ) (gIc c s θ) c := by
  have hQ := QI_pos hA hc θ
  have hsqrt_ne : Real.sqrt (QI c s θ) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hnum : HasDerivAt (fun z : ℝ => 2 * (-1 - z) * Real.sin θ ^ 2)
      (-(2 * Real.sin θ ^ 2)) c := by
    have h := (hd_two_neg_one_sub c).mul_const (Real.sin θ ^ 2)
    convert h using 1
    all_goals first | ring
  have hden : HasDerivAt (fun z => Real.sqrt (QI z s θ))
      (QIc c s θ / (2 * Real.sqrt (QI c s θ))) c := by
    have h := (hasDerivAt_QI_c c s θ).sqrt hQ.ne'
    convert h using 1
    all_goals first | ring
  have hquot := hnum.div hden hsqrt_ne
  convert hquot using 1
  · funext z; rfl
  · unfold gIc
    have hsq : (Real.sqrt (QI c s θ)) ^ 2 = QI c s θ := Real.sq_sqrt hQ.le
    field_simp [hsqrt_ne]
    ring_nf
    nlinarith [hsq]

lemma hasDerivAt_gJth_c (c s θ : ℝ) (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) :
    HasDerivAt (fun z => gJth z s θ) (gJc c s θ) c := by
  set v : ℝ := Rbar s - 1 with hv
  set t : ℝ := 1 + v * Real.sin θ ^ 2 with ht
  have hvpos : 0 < v := by rw [hv]; linarith
  have htc_pos : 0 < t - c := by
    rw [ht]
    have hv0 : 0 ≤ v * Real.sin θ ^ 2 := by positivity
    linarith
  have htA_pos : 0 < t - Abar s := by
    rw [ht]
    have hv0 : 0 ≤ v * Real.sin θ ^ 2 := by positivity
    linarith
  have h2_pos : 0 < 2 + v * Real.sin θ ^ 2 := by positivity
  have hC_pos : 0 < (t - Abar s) * (2 + v * Real.sin θ ^ 2) := mul_pos htA_pos h2_pos
  have hsqrtC_ne : Real.sqrt ((t - Abar s) * (2 + v * Real.sin θ ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr hC_pos).ne'
  have hlin : HasDerivAt (fun z : ℝ => t - z) (-1) c := by
    have h := (hasDerivAt_id c).const_sub t
    convert h using 1
    all_goals first | (funext z; simp) | ring
  have hsqrt : HasDerivAt (fun z : ℝ => Real.sqrt (t - z)) (-1 / (2 * Real.sqrt (t - c))) c := by
    have h := hlin.sqrt htc_pos.ne'
    convert h using 1
    all_goals first | ring
  -- express gJth as K * sqrt (t - z)
  set K : ℝ := 2 * Real.sqrt v * Real.cos θ / Real.sqrt ((t - Abar s) * (2 + v * Real.sin θ ^ 2)) with hK
  have hprod := hsqrt.const_mul K
  have hfun : (fun z => gJth z s θ) = fun z => K * Real.sqrt (t - z) := by
    funext z
    unfold gJth
    rw [← hv, ← ht]
    change 2 * Real.sqrt v * Real.cos θ * Real.sqrt (t - z) /
        Real.sqrt ((t - Abar s) * (2 + v * Real.sin θ ^ 2)) = K * Real.sqrt (t - z)
    rw [hK]
    field_simp [hsqrtC_ne]
  rw [hfun]
  convert hprod using 1
  · -- derivative equality
    unfold gJc
    rw [← hv]
    change -(Real.sqrt v * Real.cos θ) /
        Real.sqrt (QJ c s θ) = K * (-1 / (2 * Real.sqrt (t - c)))
    rw [hK]
    have hQJ : QJ c s θ = (t - c) * ((t - Abar s) * (2 + v * Real.sin θ ^ 2)) := by
      unfold QJ; rw [← hv, ← ht]
    rw [hQJ]
    have hsqrtQJ : Real.sqrt ((t - c) * ((t - Abar s) * (2 + v * Real.sin θ ^ 2))) =
        Real.sqrt (t - c) * Real.sqrt ((t - Abar s) * (2 + v * Real.sin θ ^ 2)) := by
      rw [Real.sqrt_mul htc_pos.le]
    rw [hsqrtQJ]
    field_simp [hsqrtC_ne, (Real.sqrt_pos.mpr htc_pos).ne', htc_pos.ne']


lemma gIc_add_eq_Hderiv' (c s θ : ℝ) (hQ : 0 < QI c s θ) :
    gIc c s θ + 1 / Real.sqrt (QI c s θ) = Hderiv c s θ := by
  have hsqrt : Real.sqrt (QI c s θ) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hsq : (Real.sqrt (QI c s θ)) ^ 2 = QI c s θ := Real.sq_sqrt hQ.le
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  unfold gIc Hderiv QIc
  field_simp [hsqrt]
  ring_nf
  nlinarith [hsc, hsq]

lemma hasDerivAt_Hderiv' (c s θ : ℝ) (hQ : 0 < QI c s θ) :
    HasDerivAt (fun z => Real.sin z * Real.cos z / Real.sqrt (QI c s z))
      (Hderiv c s θ) θ := by
  have hQd := hasDerivAt_QI c s θ
  have hsqrt : HasDerivAt (fun z => Real.sqrt (QI c s z))
      ((2 * (-1 - c) * Real.sin θ * Real.cos θ *
        ((2 + (-1 - c) * Real.cos θ ^ 2) -
          ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s))) / (2 * Real.sqrt (QI c s θ))) θ := by
    have h := hQd.sqrt hQ.ne'
    convert h using 1
  have hsc : HasDerivAt (fun z => Real.sin z * Real.cos z)
      (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) θ := by
    have h1 := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
    convert h1 using 1
  have hdiv := hsc.div hsqrt (Real.sqrt_pos.mpr hQ).ne'
  convert hdiv using 1
  unfold Hderiv
  have hsq : (Real.sqrt (QI c s θ)) ^ 2 = QI c s θ := Real.sq_sqrt hQ.le
  have hsc' : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  field_simp [(Real.sqrt_pos.mpr hQ).ne']
  ring_nf
  nlinarith [hsq, hsc']

lemma continuous_QI (c s : ℝ) : Continuous (fun θ => QI c s θ) := by
  unfold QI; fun_prop

lemma continuous_QIc (c s : ℝ) : Continuous (fun θ => QIc c s θ) := by
  unfold QIc; fun_prop

lemma continuous_QJ (c s : ℝ) : Continuous (fun θ => QJ c s θ) := by
  unfold QJ; fun_prop

lemma continuousOn_gIc (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    ContinuousOn (fun θ => gIc c s θ) (Icc 0 (π / 2)) := by
  have hQI := continuous_QI c s
  have hQIc := continuous_QIc c s
  have hnum : Continuous (fun θ : ℝ => -(2 * Real.sin θ ^ 2 * QI c s θ) -
      (-1 - c) * Real.sin θ ^ 2 * QIc c s θ) := by fun_prop
  have hden : Continuous (fun θ : ℝ => (Real.sqrt (QI c s θ)) ^ 3) := by
    apply Continuous.pow
    simpa [Real.sqrt_eq_rpow] using hQI.sqrt
  have hne : ∀ θ : ℝ, (Real.sqrt (QI c s θ)) ^ 3 ≠ 0 := by
    intro θ; have := Real.sqrt_pos.mpr (QI_pos hA hc θ); positivity
  exact (hnum.div hden hne).continuousOn

lemma continuousOn_gJc (c s : ℝ) (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) :
    ContinuousOn (fun θ => gJc c s θ) (Icc 0 (π / 2)) := by
  have hnum : Continuous (fun θ : ℝ => -(Real.sqrt (Rbar s - 1) * Real.cos θ)) := by fun_prop
  have hden : Continuous (fun θ : ℝ => Real.sqrt (QJ c s θ)) :=
    (continuous_QJ c s).sqrt
  have hne : ∀ θ : ℝ, Real.sqrt (QJ c s θ) ≠ 0 := by
    intro θ; exact (Real.sqrt_pos.mpr (QJ_pos hA hc hR θ)).ne'
  unfold gJc
  exact (hnum.div hden hne).continuousOn

lemma continuousOn_H (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    ContinuousOn (fun θ => Real.sin θ * Real.cos θ / Real.sqrt (QI c s θ)) (Icc 0 (π / 2)) := by
  have hnum : Continuous (fun θ : ℝ => Real.sin θ * Real.cos θ) := by fun_prop
  have hden : Continuous (fun θ : ℝ => Real.sqrt (QI c s θ)) := (continuous_QI c s).sqrt
  have hne : ∀ θ : ℝ, Real.sqrt (QI c s θ) ≠ 0 := by
    intro θ; exact (Real.sqrt_pos.mpr (QI_pos hA hc θ)).ne'
  exact (hnum.div hden hne).continuousOn

lemma continuousOn_Hderiv (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    ContinuousOn (fun θ => Hderiv c s θ) (Icc 0 (π / 2)) := by
  have hQI := continuous_QI c s
  have hnum : Continuous (fun θ : ℝ => (Real.cos θ ^ 2 - Real.sin θ ^ 2) * QI c s θ -
      (-1 - c) * Real.sin θ ^ 2 * Real.cos θ ^ 2 *
        (2 + (-1 - c) * Real.cos θ ^ 2 - ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s))) := by
    fun_prop
  have hden : Continuous (fun θ : ℝ => (Real.sqrt (QI c s θ)) ^ 3) := by
    apply Continuous.pow
    exact hQI.sqrt
  have hne : ∀ θ : ℝ, (Real.sqrt (QI c s θ)) ^ 3 ≠ 0 := by
    intro θ; have := Real.sqrt_pos.mpr (QI_pos hA hc θ); positivity
  unfold Hderiv
  exact (hnum.div hden hne).continuousOn

lemma integral_gIc_eq_gIp (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    (∫ θ in (0:ℝ)..(π / 2), gIc c s θ) = ∫ θ in (0:ℝ)..(π / 2), gIp c s θ := by
  have hpi : (0:ℝ) ≤ π / 2 := by positivity
  have hQ : ∀ θ : ℝ, 0 < QI c s θ := fun θ => QI_pos hA hc θ
  have hcIc : ContinuousOn (fun θ => gIc c s θ) (Icc 0 (π / 2)) := continuousOn_gIc c s hA hc
  have hcH : ContinuousOn (fun θ => Real.sin θ * Real.cos θ / Real.sqrt (QI c s θ)) (Icc 0 (π / 2)) :=
    continuousOn_H c s hA hc
  have hderivH : ∀ θ ∈ Ioo (0:ℝ) (π / 2),
      HasDerivAt (fun z => Real.sin z * Real.cos z / Real.sqrt (QI c s z)) (Hderiv c s θ) θ := by
    intro θ hθ; exact hasDerivAt_Hderiv' c s θ (hQ θ)
  have hintH : IntervalIntegrable (fun θ => Hderiv c s θ) volume (0:ℝ) (π / 2) :=
    (continuousOn_Hderiv c s hA hc).intervalIntegrable_of_Icc hpi
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi hcH hderivH hintH
  have hval : (fun θ : ℝ => Real.sin θ * Real.cos θ / Real.sqrt (QI c s θ)) (π / 2) -
      (fun θ : ℝ => Real.sin θ * Real.cos θ / Real.sqrt (QI c s θ)) 0 = 0 := by
    simp [Real.cos_pi_div_two]
  have hcongr : (fun θ : ℝ => gIc c s θ + 1 / Real.sqrt (QI c s θ)) =
      fun θ => Hderiv c s θ := by
    funext θ; exact gIc_add_eq_Hderiv' c s θ (hQ θ)
  have hsum : (∫ θ in (0:ℝ)..(π / 2), (gIc c s θ + 1 / Real.sqrt (QI c s θ))) = 0 := by
    rw [hcongr, hFTC, hval]
  have hint1 : IntervalIntegrable (fun θ => gIc c s θ) volume (0:ℝ) (π / 2) :=
    hcIc.intervalIntegrable_of_Icc hpi
  have hint2 : IntervalIntegrable (fun θ => 1 / Real.sqrt (QI c s θ)) volume (0:ℝ) (π / 2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hpi
    have hden : Continuous (fun θ : ℝ => Real.sqrt (QI c s θ)) := (continuous_QI c s).sqrt
    have hne : ∀ θ : ℝ, Real.sqrt (QI c s θ) ≠ 0 := by
      intro θ; exact (Real.sqrt_pos.mpr (hQ θ)).ne'
    exact (continuousOn_const.div hden.continuousOn (fun θ _ => hne θ))
  have hsplit : (∫ θ in (0:ℝ)..(π / 2), (gIc c s θ + 1 / Real.sqrt (QI c s θ))) =
      (∫ θ in (0:ℝ)..(π / 2), gIc c s θ) + ∫ θ in (0:ℝ)..(π / 2), 1 / Real.sqrt (QI c s θ) :=
    intervalIntegral.integral_add hint1 hint2
  have hneg : (∫ θ in (0:ℝ)..(π / 2), gIc c s θ) =
      -∫ θ in (0:ℝ)..(π / 2), 1 / Real.sqrt (QI c s θ) := by
    rw [hsplit] at hsum
    linarith
  rw [hneg]
  have hgIp : (fun θ : ℝ => gIp c s θ) = fun θ => -(1 / Real.sqrt (QI c s θ)) := by
    funext θ; unfold gIp; ring
  rw [hgIp, intervalIntegral.integral_neg]


lemma continuous_QI_pair (s : ℝ) : Continuous (fun p : ℝ × ℝ => QI p.1 s p.2) := by
  unfold QI; fun_prop

lemma continuous_QIc_pair (s : ℝ) : Continuous (fun p : ℝ × ℝ => QIc p.1 s p.2) := by
  unfold QIc; fun_prop

lemma continuous_QJ_pair (s : ℝ) : Continuous (fun p : ℝ × ℝ => QJ p.1 s p.2) := by
  unfold QJ; fun_prop

lemma continuousOn_gIc_pair (s : ℝ) (c δ : ℝ) (hδ : 0 < δ)
    (hdom : ∀ x ∈ Icc (c - δ) (c + δ), Abar s < x ∧ x < -1) :
    ContinuousOn (fun p : ℝ × ℝ => gIc p.1 s p.2) (Icc (c - δ) (c + δ) ×ˢ Icc 0 (π / 2)) := by
  have hQI := continuous_QI_pair s
  have hQIc := continuous_QIc_pair s
  have hnum : Continuous (fun p : ℝ × ℝ => -(2 * Real.sin p.2 ^ 2 * QI p.1 s p.2) -
      (-1 - p.1) * Real.sin p.2 ^ 2 * QIc p.1 s p.2) := by fun_prop
  have hden : Continuous (fun p : ℝ × ℝ => (Real.sqrt (QI p.1 s p.2)) ^ 3) := by
    apply Continuous.pow
    exact hQI.sqrt
  have hne : ∀ p ∈ Icc (c - δ) (c + δ) ×ˢ Icc 0 (π / 2),
      (Real.sqrt (QI p.1 s p.2)) ^ 3 ≠ 0 := by
    intro p hp
    have hd := hdom p.1 hp.1
    have := Real.sqrt_pos.mpr (QI_pos hd.1 hd.2 p.2)
    positivity
  unfold gIc
  exact hnum.continuousOn.div hden.continuousOn hne

lemma continuousOn_gJc_pair (s : ℝ) (c δ : ℝ) (hδ : 0 < δ)
    (hdom : ∀ x ∈ Icc (c - δ) (c + δ), Abar s < x ∧ x < -1) (hR : 1 < Rbar s) :
    ContinuousOn (fun p : ℝ × ℝ => gJc p.1 s p.2) (Icc (c - δ) (c + δ) ×ˢ Icc 0 (π / 2)) := by
  have hnum : Continuous (fun p : ℝ × ℝ => -(Real.sqrt (Rbar s - 1) * Real.cos p.2)) := by fun_prop
  have hden : Continuous (fun p : ℝ × ℝ => Real.sqrt (QJ p.1 s p.2)) :=
    (continuous_QJ_pair s).sqrt
  have hne : ∀ p ∈ Icc (c - δ) (c + δ) ×ˢ Icc 0 (π / 2),
      Real.sqrt (QJ p.1 s p.2) ≠ 0 := by
    intro p hp
    have hd := hdom p.1 hp.1
    exact (Real.sqrt_pos.mpr (QJ_pos hd.1 hd.2 hR p.2)).ne'
  unfold gJc
  exact hnum.continuousOn.div hden.continuousOn hne

lemma continuousOn_gIth (x s : ℝ) (hA : Abar s < x) (hc : x < -1) :
    ContinuousOn (fun θ => gIth x s θ) (Icc 0 (π / 2)) := by
  have hnum : Continuous (fun θ : ℝ => 2 * (-1 - x) * Real.sin θ ^ 2) := by fun_prop
  have hden : Continuous (fun θ : ℝ => Real.sqrt (QI x s θ)) := (continuous_QI x s).sqrt
  have hne : ∀ θ : ℝ, Real.sqrt (QI x s θ) ≠ 0 := by
    intro θ; exact (Real.sqrt_pos.mpr (QI_pos hA hc θ)).ne'
  have hcont : Continuous (fun θ : ℝ => (2 * (-1 - x) * Real.sin θ ^ 2) / Real.sqrt (QI x s θ)) :=
    hnum.div hden hne
  exact hcont.continuousOn

lemma continuousOn_gJth (x s : ℝ) (hA : Abar s < x) (hc : x < -1) (hR : 1 < Rbar s) :
    ContinuousOn (fun θ => gJth x s θ) (Icc 0 (π / 2)) := by
  have hnum : Continuous (fun θ : ℝ => 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
      Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - x)) := by
    have hc1 : Continuous (fun θ : ℝ => 2 * Real.sqrt (Rbar s - 1) * Real.cos θ) := by
      exact continuous_const.mul Real.continuous_cos
    have hc2 : Continuous (fun θ : ℝ => Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - x)) := by
      apply Continuous.sqrt
      fun_prop
    exact hc1.mul hc2
  have hden : Continuous (fun θ : ℝ => Real.sqrt (((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
      (2 + (Rbar s - 1) * Real.sin θ ^ 2))) := by
    apply Continuous.sqrt
    fun_prop
  have hne : ∀ θ : ℝ, Real.sqrt (((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
      (2 + (Rbar s - 1) * Real.sin θ ^ 2)) ≠ 0 := by
    intro θ
    have hQ := QJ_pos hA hc hR θ
    have hQeq : ((1 + (Rbar s - 1) * Real.sin θ ^ 2 - x) *
        (((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
          (2 + (Rbar s - 1) * Real.sin θ ^ 2))) = QJ x s θ := rfl
    have hpos : 0 < ((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
        (2 + (Rbar s - 1) * Real.sin θ ^ 2) := by
      have h1 : 0 < 1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s := by
        have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
        linarith
      have h2 : 0 < 2 + (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
      exact mul_pos h1 h2
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hcont : Continuous (fun θ : ℝ => (2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
      Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - x)) /
      Real.sqrt (((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
        (2 + (Rbar s - 1) * Real.sin θ ^ 2))) := hnum.div hden hne
  exact hcont.continuousOn

lemma hasDerivAt_Is (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    HasDerivAt (fun z => Is z s) (∫ θ in (0:ℝ)..(π / 2), gIp c s θ) c := by
  set δ : ℝ := min ((c - Abar s) / 2) ((-1 - c) / 2) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]; exact lt_min (by linarith) (by linarith)
  have hdom : ∀ x ∈ Icc (c - δ) (c + δ), Abar s < x ∧ x < -1 := by
    intro x hx
    have hd1 : δ ≤ (c - Abar s) / 2 := min_le_left _ _
    have hd2 : δ ≤ (-1 - c) / 2 := min_le_right _ _
    constructor <;> linarith [hx.1, hx.2]
  have hFcont : ∀ x ∈ Icc (c - δ) (c + δ),
      ContinuousOn (fun θ => gIth x s θ) (Icc 0 (π / 2)) := by
    intro x hx; exact continuousOn_gIth x s (hdom x hx).1 (hdom x hx).2
  have hderiv : ∀ x ∈ Icc (c - δ) (c + δ), ∀ θ ∈ Icc (0:ℝ) (π / 2),
      HasDerivAt (fun z => gIth z s θ) (gIc x s θ) x := by
    intro x hx θ _
    exact hasDerivAt_gIth_c x s θ (hdom x hx).1 (hdom x hx).2
  have hpair_cont : ContinuousOn (fun p : ℝ × ℝ => gIc p.1 s p.2)
      (Icc (c - δ) (c + δ) ×ˢ Icc 0 (π / 2)) :=
    continuousOn_gIc_pair s c δ hδ hdom
  have hcompact : IsCompact (Icc (c - δ) (c + δ) ×ˢ Icc (0:ℝ) (π / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hpair_cont
  have hbound : ∀ x ∈ Icc (c - δ) (c + δ), ∀ θ ∈ Icc (0:ℝ) (π / 2),
      |gIc x s θ| ≤ M := by
    intro x hx θ hθ
    have := hM (x, θ) ⟨hx, hθ⟩
    simpa [Real.norm_eq_abs] using this
  have hd := hasDerivAt_intervalIntegral (a := (0:ℝ)) (b := π / 2) (c := c) (δ := δ) (M := M)
    (by positivity) hδ hFcont hderiv hbound
  -- replace `∫ gIc` by `∫ gIp`
  rw [integral_gIc_eq_gIp c s hA hc] at hd
  -- replace `Is z s` by the theta integral near c
  have hev : (fun z => Is z s) =ᶠ[𝓝 c] fun z => ∫ θ in (0:ℝ)..(π / 2), gIth z s θ := by
    have hmem : Ioo (c - δ) (c + δ) ∈ 𝓝 c := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with x hx
    have hxmem : x ∈ Icc (c - δ) (c + δ) := ⟨hx.1.le, hx.2.le⟩
    exact Is_eq_theta x s (hdom x hxmem).2 (hdom x hxmem).1
  exact hd.congr_of_eventuallyEq hev

lemma hasDerivAt_Js (c s : ℝ) (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) :
    HasDerivAt (fun z => Js z s) (∫ θ in (0:ℝ)..(π / 2), gJc c s θ) c := by
  set δ : ℝ := min ((c - Abar s) / 2) ((-1 - c) / 2) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]; exact lt_min (by linarith) (by linarith)
  have hdom : ∀ x ∈ Icc (c - δ) (c + δ), Abar s < x ∧ x < -1 := by
    intro x hx
    have hd1 : δ ≤ (c - Abar s) / 2 := min_le_left _ _
    have hd2 : δ ≤ (-1 - c) / 2 := min_le_right _ _
    constructor <;> linarith [hx.1, hx.2]
  have hFcont : ∀ x ∈ Icc (c - δ) (c + δ),
      ContinuousOn (fun θ => gJth x s θ) (Icc 0 (π / 2)) := by
    intro x hx; exact continuousOn_gJth x s (hdom x hx).1 (hdom x hx).2 hR
  have hderiv : ∀ x ∈ Icc (c - δ) (c + δ), ∀ θ ∈ Icc (0:ℝ) (π / 2),
      HasDerivAt (fun z => gJth z s θ) (gJc x s θ) x := by
    intro x hx θ _
    exact hasDerivAt_gJth_c x s θ (hdom x hx).1 (hdom x hx).2 hR
  have hpair_cont : ContinuousOn (fun p : ℝ × ℝ => gJc p.1 s p.2)
      (Icc (c - δ) (c + δ) ×ˢ Icc 0 (π / 2)) :=
    continuousOn_gJc_pair s c δ hδ hdom hR
  have hcompact : IsCompact (Icc (c - δ) (c + δ) ×ˢ Icc (0:ℝ) (π / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hpair_cont
  have hbound : ∀ x ∈ Icc (c - δ) (c + δ), ∀ θ ∈ Icc (0:ℝ) (π / 2),
      |gJc x s θ| ≤ M := by
    intro x hx θ hθ
    have := hM (x, θ) ⟨hx, hθ⟩
    simpa [Real.norm_eq_abs] using this
  have hd := hasDerivAt_intervalIntegral (a := (0:ℝ)) (b := π / 2) (c := c) (δ := δ) (M := M)
    (by positivity) hδ hFcont hderiv hbound
  have hev : (fun z => Js z s) =ᶠ[𝓝 c] fun z => ∫ θ in (0:ℝ)..(π / 2), gJth z s θ := by
    have hmem : Ioo (c - δ) (c + δ) ∈ 𝓝 c := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with x hx
    have hxmem : x ∈ Icc (c - δ) (c + δ) := ⟨hx.1.le, hx.2.le⟩
    exact Js_eq_theta x s (hdom x hxmem).1 (hdom x hxmem).2 hR
  exact hd.congr_of_eventuallyEq hev

end CD005Scalar

