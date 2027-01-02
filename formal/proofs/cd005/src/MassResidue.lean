import CondenserJump
import CondenserConcrete
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- On a finite ordered interval, multiplication by `z/(z-x)` converges to
one in the integral sense as `z → ∞`. -/
lemma tendsto_interval_integral_mul_div {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    Tendsto (fun z : ℝ => ∫ x in a..b, f x * (z / (z - x))) atTop
      (𝓝 (∫ x in a..b, f x)) := by
  have hf' : IntegrableOn f (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf
  let B : ℝ := 2 * (|a| + |b| + 1)
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc a b)) (l := atTop)
    (F := fun z x => f x * (z / (z - x))) (f := f)
    (bound := fun x => 2 * ‖f x‖)
    (by
      apply Eventually.of_forall
      intro z
      exact hf'.aestronglyMeasurable.mul
        (measurable_const.div (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop B] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hB : 0 < B := by dsimp [B]; positivity
      have hzpos : 0 < z := hB.trans_le hz
      have hlow : -(|a| + |b|) ≤ x := by
        have ha' := neg_abs_le a
        have hb' := abs_nonneg b
        linarith [hx.1]
      have hupp : x ≤ |a| + |b| := by
        have hb' := le_abs_self b
        have ha' := abs_nonneg a
        linarith [hx.2]
      have hxabs : |x| ≤ |a| + |b| := abs_le.mpr ⟨hlow, hupp⟩
      have hzx : z / 2 ≤ z - x := by
        have hxle : x ≤ |a| + |b| := (le_abs_self x).trans hxabs
        dsimp [B] at hz
        linarith
      have hzxpos : 0 < z - x := by linarith
      have hratio : ‖z / (z - x)‖ ≤ 2 := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hzpos, abs_of_pos hzxpos]
        apply (div_le_iff₀ hzxpos).mpr
        linarith
      rw [norm_mul]
      calc
        ‖f x‖ * ‖z / (z - x)‖ ≤ ‖f x‖ * 2 :=
          mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
        _ = 2 * ‖f x‖ := by ring)
    (by exact hf'.norm.const_mul 2)
    (by
      apply ae_of_all
      intro x
      have hsmall : Tendsto (fun z : ℝ => x / z) atTop (𝓝 0) :=
        Filter.Tendsto.const_div_atTop tendsto_id x
      have hden : Tendsto (fun z : ℝ => 1 - x / z) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hsmall
      have hinv : Tendsto (fun z : ℝ => (1 - x / z)⁻¹) atTop (𝓝 1) := by
        simpa using hden.inv₀ (by norm_num : (1 - 0 : ℝ) ≠ 0)
      have hfac : Tendsto (fun z : ℝ => z / (z - x)) atTop (𝓝 1) := by
        apply hinv.congr'
        filter_upwards [eventually_ge_atTop (max 1 (x + 1))] with z hz
        have hz0 : z ≠ 0 := by
          have := le_max_left (1 : ℝ) (x + 1)
          linarith
        have hzx : z - x ≠ 0 := by
          have := le_max_right (1 : ℝ) (x + 1)
          linarith
        field_simp [hz0, hzx]
      simpa using hfac.const_mul (f x))
  simpa only [← intervalIntegral.integral_of_le hab] using h

lemma tendsto_cauchyTransform_mass {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Tendsto (fun z : ℝ => z * cauchyTransform A c z) atTop
      (𝓝 (condenserMass A c)) := by
  have hleft := tendsto_interval_integral_mul_div (f := muDens A c) hAc.le
    (intervalIntegrable_muDens_left (x := A) (y := c) hAc hc1 le_rfl le_rfl hAc.le)
  have hright := tendsto_interval_integral_mul_div (f := muDens A c)
    (show (-1 : ℝ) ≤ 1 by norm_num)
    (intervalIntegrable_muDens_right (x := -1) (y := 1) hAc hc1 le_rfl le_rfl (by norm_num))
  have hadd := hleft.add hright
  have heq : (fun z : ℝ => z * cauchyTransform A c z) =
      (fun z : ℝ => (∫ x in A..c, muDens A c x * (z / (z - x))) +
        ∫ x in (-1 : ℝ)..1, muDens A c x * (z / (z - x))) := by
    funext z
    rw [cauchyTransform, mul_add, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    apply congrArg₂ (· + ·) <;>
      apply intervalIntegral.integral_congr <;> intro x hx <;> ring
  rw [heq]
  simpa only [condenserMass, leftPlateMass, rightPlateMass, leftCdf, rightCdf] using hadd

lemma tendsto_algebraic_cauchy {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Tendsto (fun z : ℝ => z * ((z - c) / Real.sqrt (Q A c z))) atTop (𝓝 1) := by
  let F : ℝ → ℝ := fun z =>
    (1 - A / z) * ((1 - c / z) * (1 - 1 / z ^ 2))
  have hA : Tendsto (fun z : ℝ => A / z) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop tendsto_id A
  have hc : Tendsto (fun z : ℝ => c / z) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop tendsto_id c
  have hi : Tendsto (fun z : ℝ => 1 / z) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop tendsto_id 1
  have hi2 : Tendsto (fun z : ℝ => 1 / z ^ 2) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow, zero_pow (by norm_num : 2 ≠ 0)] using hi.pow 2
  have hF : Tendsto F atTop (𝓝 1) := by
    have h₁ : Tendsto (fun z : ℝ => 1 - A / z) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hA
    have h₂ : Tendsto (fun z : ℝ => 1 - c / z) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hc
    have h₃ : Tendsto (fun z : ℝ => 1 - 1 / z ^ 2) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hi2
    simpa [F] using h₁.mul (h₂.mul h₃)
  have hsqrt : Tendsto (fun z => Real.sqrt (F z)) atTop (𝓝 1) := by
    simpa using hF.sqrt
  have hnum : Tendsto (fun z : ℝ => 1 - c / z) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hc
  have hdiv : Tendsto (fun z => (1 - c / z) / Real.sqrt (F z)) atTop (𝓝 1) := by
    convert hnum.div hsqrt (by norm_num : (1 : ℝ) ≠ 0) using 1
    norm_num
  apply hdiv.congr'
  let B : ℝ := |A| + |c| + 2
  filter_upwards [eventually_ge_atTop B] with z hz
  have hzA : A < z := by
    have h := le_abs_self A
    have h' : 0 < |c| + 2 := by positivity
    dsimp [B] at hz
    linarith
  have hzc : c < z := by
    have h := le_abs_self c
    have h' : 0 < |A| + 2 := by positivity
    dsimp [B] at hz
    linarith
  have hz1 : 1 < z := by
    have hA' := abs_nonneg A
    have hc' := abs_nonneg c
    dsimp [B] at hz
    linarith
  have hzpos : 0 < z := by linarith
  have hQ : 0 < Q A c z := Q_pos_on_right_exterior hAc hc1 hz1
  have hFfact : F z = Q A c z / z ^ 4 := by
    dsimp [F, Q]
    field_simp [hzpos.ne']
  have hsqrtQ : Real.sqrt (F z) = Real.sqrt (Q A c z) / z ^ 2 := by
    rw [hFfact, Real.sqrt_div hQ.le]
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity : 0 ≤ z ^ 2)]
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero _ hzpos.ne'
  rw [hsqrtQ]
  field_simp [hzpos.ne', hz2, (Real.sqrt_ne_zero'.mpr hQ)]

lemma condenserMass_eq_one_of_cauchy_right {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (h : ∀ z : ℝ, 1 < z → cauchyTransform A c z = (z - c) / Real.sqrt (Q A c z)) :
    condenserMass A c = 1 := by
  have hmass := tendsto_cauchyTransform_mass hAc hc1
  have halg := tendsto_algebraic_cauchy hAc hc1
  have heq : (fun z : ℝ => z * cauchyTransform A c z) =ᶠ[atTop]
      (fun z : ℝ => z * ((z - c) / Real.sqrt (Q A c z))) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
    have hz1 : 1 < z := by linarith
    rw [h z hz1]
  exact tendsto_nhds_unique (hmass.congr' heq) halg

lemma condenserMass_eq_one_of_identity {A c : ℝ} (h : CauchyTransformIdentity A c) :
    condenserMass A c = 1 :=
  condenserMass_eq_one_of_cauchy_right h.1 h.2.1 h.2.2.1

#print axioms CD005Condenser.tendsto_interval_integral_mul_div
#print axioms CD005Condenser.tendsto_cauchyTransform_mass
#print axioms CD005Condenser.tendsto_algebraic_cauchy
#print axioms CD005Condenser.condenserMass_eq_one_of_cauchy_right
#print axioms CD005Condenser.condenserMass_eq_one_of_identity

end CD005Condenser
