import Elementary
import ScalarArith
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Scalar

/-- The smooth `θ`-integrand representing `Is c s` on `[0, π/2]`
(`t = c + (-1-c) sin² θ`). -/
def gIth (c s θ : ℝ) : ℝ :=
  2 * (-1 - c) * Real.sin θ ^ 2 /
    Real.sqrt (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
      (2 + (-1 - c) * Real.cos θ ^ 2))

/-- The smooth `θ`-integrand representing `Js c s` on `[0, π/2]`
(`t = 1 + (R-1) sin² θ`). -/
def gJth (c s θ : ℝ) : ℝ :=
  2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
      Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) /
    Real.sqrt (((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
      (2 + (Rbar s - 1) * Real.sin θ ^ 2))

/-- Change of variables `t = c + (-1-c) sin² θ` for the left period `Is`. -/
lemma Is_eq_theta (c s : ℝ) (hc : c < -1) (hA : Abar s < c) :
    Is c s = ∫ θ in (0:ℝ)..(π / 2), gIth c s θ := by
  set u : ℝ := -1 - c with hu
  have hu_pos : 0 < u := by rw [hu]; linarith
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun z : ℝ => c + u * Real.sin z ^ 2)
      (2 * u * Real.sin θ * Real.cos θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun z : ℝ => Real.sin z ^ 2)
        (2 * Real.sin θ * Real.cos θ) θ := by
      have h := (hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
      simpa [Function.comp_def] using h
    have h2 := h1.const_mul u
    have h3 := h2.const_add c
    have hd : u * (2 * Real.sin θ * Real.cos θ) = 2 * u * Real.sin θ * Real.cos θ := by ring
    rw [hd] at h3
    exact h3
  have hcont : ContinuousOn (fun z : ℝ => c + u * Real.sin z ^ 2) (Set.uIcc 0 (π / 2)) := by
    have hc1 : Continuous (fun z : ℝ => c + u * Real.sin z ^ 2) := by fun_prop
    exact hc1.continuousOn
  have hnonneg : ∀ θ ∈ Set.Ioo (min (0:ℝ) (π / 2)) (max 0 (π / 2)),
      0 ≤ 2 * u * Real.sin θ * Real.cos θ := by
    intro θ hθ
    rw [min_eq_left (by linarith [Real.pi_pos]), max_eq_right (by linarith [Real.pi_pos])] at hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hπ : 0 < π := Real.pi_pos
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hπ], hθ.2⟩
    have hp := mul_pos (mul_pos hu_pos hsin) hcos
    linarith
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (0:ℝ)) (b := π / 2) (f := fun z : ℝ => c + u * Real.sin z ^ 2)
      (f' := fun z : ℝ => 2 * u * Real.sin z * Real.cos z)
      (g := fun t : ℝ => Real.sqrt (t - c) / Real.sqrt ((t - Abar s) * (t ^ 2 - 1)))
      hcont (fun θ _ => hderiv θ) hnonneg
  have hf0 : c + u * Real.sin 0 ^ 2 = c := by simp [Real.sin_zero]
  have hfpi : c + u * Real.sin (π / 2) ^ 2 = -1 := by
    rw [Real.sin_pi_div_two, hu]; ring
  rw [hf0, hfpi] at hsub
  have hpoint : ∀ θ : ℝ, 0 < θ → θ < π / 2 →
      (Real.sqrt ((c + u * Real.sin θ ^ 2) - c) /
          Real.sqrt (((c + u * Real.sin θ ^ 2) - Abar s) *
            ((c + u * Real.sin θ ^ 2) ^ 2 - 1))) *
          (2 * u * Real.sin θ * Real.cos θ) = gIth c s θ := by
    intro θ hθ0 hθ2
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ2, Real.pi_pos])
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
    have hsq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hS2 : (0:ℝ) ≤ Real.sin θ ^ 2 := by positivity
    have hC2 : (0:ℝ) ≤ Real.cos θ ^ 2 := by positivity
    -- t = -1 - u cos^2
    have ht_id : c + u * Real.sin θ ^ 2 = -1 - u * Real.cos θ ^ 2 := by
      rw [hu]; nlinarith
    have htA_pos : 0 < c + u * Real.sin θ ^ 2 - Abar s := by
      have : 0 ≤ u * Real.sin θ ^ 2 := by positivity
      linarith
    have htwo_pos : 0 < 2 + u * Real.cos θ ^ 2 := by positivity
    have ht2 : (c + u * Real.sin θ ^ 2) ^ 2 - 1 =
        u * Real.cos θ ^ 2 * (2 + u * Real.cos θ ^ 2) := by
      have h1 : c + u * Real.sin θ ^ 2 + 1 = -(u * Real.cos θ ^ 2) := by linarith
      have h2 : c + u * Real.sin θ ^ 2 - 1 = -(2 + u * Real.cos θ ^ 2) := by linarith
      nlinarith
    have hsqrt1 : Real.sqrt ((c + u * Real.sin θ ^ 2) - c) = Real.sqrt u * Real.sin θ := by
      have h : (c + u * Real.sin θ ^ 2) - c = u * Real.sin θ ^ 2 := by ring
      rw [h, Real.sqrt_mul hu_pos.le, Real.sqrt_sq_eq_abs, abs_of_nonneg hsin.le]
    have hsqrt2 : Real.sqrt ((c + u * Real.sin θ ^ 2) ^ 2 - 1) =
        Real.sqrt u * Real.cos θ * Real.sqrt (2 + u * Real.cos θ ^ 2) := by
      rw [ht2]
      have hsplit : u * Real.cos θ ^ 2 * (2 + u * Real.cos θ ^ 2) =
          u * (Real.cos θ ^ 2 * (2 + u * Real.cos θ ^ 2)) := by ring
      rw [hsplit, Real.sqrt_mul hu_pos.le,
        Real.sqrt_mul hC2, Real.sqrt_sq_eq_abs, abs_of_nonneg hcos.le]
      ring_nf
    have hsqrtden : Real.sqrt (((c + u * Real.sin θ ^ 2) - Abar s) *
        ((c + u * Real.sin θ ^ 2) ^ 2 - 1)) =
        Real.sqrt ((c + u * Real.sin θ ^ 2) - Abar s) *
          (Real.sqrt u * Real.cos θ * Real.sqrt (2 + u * Real.cos θ ^ 2)) := by
      rw [Real.sqrt_mul htA_pos.le, hsqrt2]
    rw [hsqrtden, hsqrt1]
    unfold gIth
    rw [show (-1 - c) = u from hu.symm, Real.sqrt_mul htA_pos.le]
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hsd : Real.sqrt ((c + u * Real.sin θ ^ 2) - Abar s) ≠ 0 :=
      (Real.sqrt_pos.mpr htA_pos).ne'
    have hsc : Real.sqrt (2 + u * Real.cos θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr htwo_pos).ne'
    have key : (Real.sqrt u * Real.sin θ /
        (Real.sqrt ((c + u * Real.sin θ ^ 2) - Abar s) *
          (Real.sqrt u * Real.cos θ * Real.sqrt (2 + u * Real.cos θ ^ 2)))) *
        (2 * u * Real.sin θ * Real.cos θ) =
        (2 * u * Real.sin θ ^ 2) /
          (Real.sqrt ((c + u * Real.sin θ ^ 2) - Abar s) *
            Real.sqrt (2 + u * Real.cos θ ^ 2)) := by
      field_simp [hsu, hsd, hsc, hcos.ne']
    exact key
  unfold Is
  rw [← hsub]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ θ : ℝ ∂(volume : MeasureTheory.Measure ℝ), θ ≠ π / 2 := by
    rw [MeasureTheory.ae_iff]
    have hset : {θ : ℝ | ¬ θ ≠ π / 2} = {π / 2} := by ext θ; simp
    rw [hset]
    exact MeasureTheory.measure_singleton _
  filter_upwards [hne] with θ hθ hmem
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : (0:ℝ) ≤ π / 2)] at hmem
  have hθpos : 0 < θ := hmem.1
  have hθlt : θ < π / 2 := lt_of_le_of_ne hmem.2 hθ
  exact hpoint θ hθpos hθlt

/-- Change of variables `t = 1 + (R-1) sin² θ` for the right period `Js`. -/
lemma Js_eq_theta (c s : ℝ) (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) :
    Js c s = ∫ θ in (0:ℝ)..(π / 2), gJth c s θ := by
  set R : ℝ := Rbar s with hRdef
  set v : ℝ := R - 1 with hv
  have hv_pos : 0 < v := by rw [hv]; linarith
  have hA1 : Abar s < 1 := by linarith
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun z : ℝ => 1 + v * Real.sin z ^ 2)
      (2 * v * Real.sin θ * Real.cos θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun z : ℝ => Real.sin z ^ 2)
        (2 * Real.sin θ * Real.cos θ) θ := by
      have h := (hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
      simpa [Function.comp_def] using h
    have h2 := h1.const_mul v
    have h3 := h2.const_add 1
    have hd : v * (2 * Real.sin θ * Real.cos θ) = 2 * v * Real.sin θ * Real.cos θ := by ring
    rw [hd] at h3
    exact h3
  have hcont : ContinuousOn (fun z : ℝ => 1 + v * Real.sin z ^ 2) (Set.uIcc 0 (π / 2)) := by
    have hc1 : Continuous (fun z : ℝ => 1 + v * Real.sin z ^ 2) := by fun_prop
    exact hc1.continuousOn
  have hnonneg : ∀ θ ∈ Set.Ioo (min (0:ℝ) (π / 2)) (max 0 (π / 2)),
      0 ≤ 2 * v * Real.sin θ * Real.cos θ := by
    intro θ hθ
    rw [min_eq_left (by linarith [Real.pi_pos]), max_eq_right (by linarith [Real.pi_pos])] at hθ
    have hπ : 0 < π := Real.pi_pos
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, hπ])
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hπ], hθ.2⟩
    have hp := mul_pos (mul_pos hv_pos hsin) hcos
    linarith
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (0:ℝ)) (b := π / 2) (f := fun z : ℝ => 1 + v * Real.sin z ^ 2)
      (f' := fun z : ℝ => 2 * v * Real.sin z * Real.cos z)
      (g := fun t : ℝ => Real.sqrt (t - c) / Real.sqrt ((t - Abar s) * (t ^ 2 - 1)))
      hcont (fun θ _ => hderiv θ) hnonneg
  have hf0 : 1 + v * Real.sin 0 ^ 2 = 1 := by simp [Real.sin_zero]
  have hfpi : 1 + v * Real.sin (π / 2) ^ 2 = R := by
    rw [Real.sin_pi_div_two, hv]; ring
  rw [hf0, hfpi] at hsub
  have hpoint : ∀ θ : ℝ, 0 < θ → θ < π / 2 →
      (Real.sqrt ((1 + v * Real.sin θ ^ 2) - c) /
          Real.sqrt (((1 + v * Real.sin θ ^ 2) - Abar s) *
            ((1 + v * Real.sin θ ^ 2) ^ 2 - 1))) *
          (2 * v * Real.sin θ * Real.cos θ) = gJth c s θ := by
    intro θ hθ0 hθ2
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ2, Real.pi_pos])
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
    have hS2 : (0:ℝ) ≤ Real.sin θ ^ 2 := by positivity
    have htc_pos : 0 < 1 + v * Real.sin θ ^ 2 - c := by
      have : 0 ≤ v * Real.sin θ ^ 2 := by positivity
      linarith
    have htA_pos : 0 < 1 + v * Real.sin θ ^ 2 - Abar s := by
      have : 0 ≤ v * Real.sin θ ^ 2 := by positivity
      linarith
    have ht1_pos : 0 < 1 + v * Real.sin θ ^ 2 + 1 := by
      have : 0 ≤ v * Real.sin θ ^ 2 := by positivity
      linarith
    have htwo_pos : 0 < 2 + v * Real.sin θ ^ 2 := by positivity
    have ht2 : (1 + v * Real.sin θ ^ 2) ^ 2 - 1 =
        v * Real.sin θ ^ 2 * (2 + v * Real.sin θ ^ 2) := by
      have h1 : 1 + v * Real.sin θ ^ 2 - 1 = v * Real.sin θ ^ 2 := by ring
      have h2 : 1 + v * Real.sin θ ^ 2 + 1 = 2 + v * Real.sin θ ^ 2 := by ring
      nlinarith
    have hsqrt1 : Real.sqrt ((1 + v * Real.sin θ ^ 2) - c) =
        Real.sqrt (1 + v * Real.sin θ ^ 2 - c) := rfl
    have hsqrt2 : Real.sqrt ((1 + v * Real.sin θ ^ 2) ^ 2 - 1) =
        Real.sqrt v * Real.sin θ * Real.sqrt (2 + v * Real.sin θ ^ 2) := by
      rw [ht2]
      have hsplit : v * Real.sin θ ^ 2 * (2 + v * Real.sin θ ^ 2) =
          v * (Real.sin θ ^ 2 * (2 + v * Real.sin θ ^ 2)) := by ring
      rw [hsplit, Real.sqrt_mul hv_pos.le, Real.sqrt_mul hS2,
        Real.sqrt_sq_eq_abs, abs_of_nonneg hsin.le]
      ring_nf
    have hsqrtden : Real.sqrt (((1 + v * Real.sin θ ^ 2) - Abar s) *
        ((1 + v * Real.sin θ ^ 2) ^ 2 - 1)) =
        Real.sqrt ((1 + v * Real.sin θ ^ 2) - Abar s) *
          (Real.sqrt v * Real.sin θ * Real.sqrt (2 + v * Real.sin θ ^ 2)) := by
      rw [Real.sqrt_mul htA_pos.le, hsqrt2]
    rw [hsqrtden]
    unfold gJth
    rw [show R - 1 = v from hv.symm]
    rw [show (1 + v * Real.sin θ ^ 2) - Abar s = 1 + v * Real.sin θ ^ 2 - Abar s from rfl]
    rw [show (2 + v * Real.sin θ ^ 2) = 1 + v * Real.sin θ ^ 2 + 1 from by ring]
    rw [Real.sqrt_mul htA_pos.le]
    have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
    have hsd : Real.sqrt ((1 + v * Real.sin θ ^ 2) - Abar s) ≠ 0 :=
      (Real.sqrt_pos.mpr htA_pos).ne'
    have hsc : Real.sqrt (1 + v * Real.sin θ ^ 2 + 1) ≠ 0 :=
      (Real.sqrt_pos.mpr ht1_pos).ne'
    have hsu : Real.sqrt (1 + v * Real.sin θ ^ 2 - c) ≠ 0 :=
      (Real.sqrt_pos.mpr htc_pos).ne'
    have key : (Real.sqrt (1 + v * Real.sin θ ^ 2 - c) /
        (Real.sqrt ((1 + v * Real.sin θ ^ 2) - Abar s) *
          (Real.sqrt v * Real.sin θ * Real.sqrt (1 + v * Real.sin θ ^ 2 + 1)))) *
        (2 * v * Real.sin θ * Real.cos θ) =
        2 * Real.sqrt v * Real.cos θ * Real.sqrt (1 + v * Real.sin θ ^ 2 - c) /
          (Real.sqrt ((1 + v * Real.sin θ ^ 2) - Abar s) *
            Real.sqrt (1 + v * Real.sin θ ^ 2 + 1)) := by
      field_simp [hsv, hsd, hsc, hsu, hsin.ne']
      rw [Real.sq_sqrt hv_pos.le]
    exact key
  unfold Js
  rw [← hsub]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ θ : ℝ ∂(volume : MeasureTheory.Measure ℝ), θ ≠ π / 2 := by
    rw [MeasureTheory.ae_iff]
    have hset : {θ : ℝ | ¬ θ ≠ π / 2} = {π / 2} := by ext θ; simp
    rw [hset]
    exact MeasureTheory.measure_singleton _
  filter_upwards [hne] with θ hθ hmem
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : (0:ℝ) ≤ π / 2)] at hmem
  have hθpos : 0 < θ := hmem.1
  have hθlt : θ < π / 2 := lt_of_le_of_ne hmem.2 hθ
  exact hpoint θ hθpos hθlt

end CD005Scalar
