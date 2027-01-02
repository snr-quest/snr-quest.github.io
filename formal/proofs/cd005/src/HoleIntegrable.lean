import HoleBounds
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma hasDerivAt_two_sqrt_sub {p x : ℝ} (hx : p < x) :
    HasDerivAt (fun t : ℝ => 2 * Real.sqrt (t - p))
      (1 / Real.sqrt (x - p)) x := by
  have hsub : HasDerivAt (fun t : ℝ => t - p) 1 x := (hasDerivAt_id x).sub_const p
  have hsq := (Real.hasDerivAt_sqrt (x := x - p) (ne_of_gt (sub_pos.mpr hx))).comp x hsub
  have hmul := hsq.const_mul (2 : ℝ)
  have hv : 2 * (1 / (2 * Real.sqrt (x - p)) * 1) = 1 / Real.sqrt (x - p) := by
    field_simp [(Real.sqrt_pos.mpr (sub_pos.mpr hx)).ne']
  rw [hv] at hmul
  simpa [Function.comp_def, mul_comm] using hmul

lemma hasDerivAt_neg_two_sqrt_sub_right {q x : ℝ} (hx : x < q) :
    HasDerivAt (fun t : ℝ => -2 * Real.sqrt (q - t))
      (1 / Real.sqrt (q - x)) x := by
  have hsub : HasDerivAt (fun t : ℝ => q - t) (-1) x := by
    have := (hasDerivAt_id x).const_sub q
    simpa using this
  have hsq := (Real.hasDerivAt_sqrt (x := q - x) (ne_of_gt (sub_pos.mpr hx))).comp x hsub
  have hmul := hsq.const_mul (-2 : ℝ)
  have hv : -2 * (1 / (2 * Real.sqrt (q - x)) * -1) = 1 / Real.sqrt (q - x) := by
    field_simp [(Real.sqrt_pos.mpr (sub_pos.mpr hx)).ne']
  rw [hv] at hmul
  simpa [Function.comp_def] using hmul

lemma intervalIntegrable_inv_sqrt_sub {p q : ℝ} (hpq : p < q) :
    IntervalIntegrable (fun x : ℝ => (Real.sqrt (x - p))⁻¹) volume p q := by
  have hcont : ContinuousOn (fun t : ℝ => 2 * Real.sqrt (t - p)) (Set.uIcc p q) := by
    apply Continuous.continuousOn
    exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))
  have hderiv : ∀ x ∈ Set.Ioo (min p q) (max p q),
      HasDerivAt (fun t : ℝ => 2 * Real.sqrt (t - p))
        (1 / Real.sqrt (x - p)) x := by
    intro x hx
    rw [min_eq_left (le_of_lt hpq), max_eq_right (le_of_lt hpq)] at hx
    exact hasDerivAt_two_sqrt_sub hx.1
  have hpos : ∀ x ∈ Set.Ioo (min p q) (max p q),
      0 ≤ 1 / Real.sqrt (x - p) := by
    intro x hx
    rw [min_eq_left (le_of_lt hpq), max_eq_right (le_of_lt hpq)] at hx
    positivity
  have h := intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont hderiv hpos
  simpa [one_div] using h

lemma intervalIntegrable_inv_sqrt_sub_right {p q : ℝ} (hpq : p < q) :
    IntervalIntegrable (fun x : ℝ => (Real.sqrt (q - x))⁻¹) volume p q := by
  have hcont : ContinuousOn (fun t : ℝ => -2 * Real.sqrt (q - t)) (Set.uIcc p q) := by
    apply Continuous.continuousOn
    exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
  have hderiv : ∀ x ∈ Set.Ioo (min p q) (max p q),
      HasDerivAt (fun t : ℝ => -2 * Real.sqrt (q - t))
        (1 / Real.sqrt (q - x)) x := by
    intro x hx
    rw [min_eq_left (le_of_lt hpq), max_eq_right (le_of_lt hpq)] at hx
    exact hasDerivAt_neg_two_sqrt_sub_right hx.2
  have hpos : ∀ x ∈ Set.Ioo (min p q) (max p q),
      0 ≤ 1 / Real.sqrt (q - x) := by
    intro x hx
    rw [min_eq_left (le_of_lt hpq), max_eq_right (le_of_lt hpq)] at hx
    positivity
  have h := intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont hderiv hpos
  simpa [one_div] using h

lemma sqrt_add_le_sqrt_add {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt (A + B) ≤ Real.sqrt A + Real.sqrt B := by
  have hsum_nonneg : 0 ≤ Real.sqrt A + Real.sqrt B := by positivity
  have hsq : A + B ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have h1 := Real.sq_sqrt hA
    have h2 := Real.sq_sqrt hB
    have h1n := Real.sqrt_nonneg A
    have h2n := Real.sqrt_nonneg B
    nlinarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hsum_nonneg] at h

lemma inv_sqrt_mul_le_inv_sqrt_mul_sum {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (Real.sqrt A * Real.sqrt B)⁻¹ ≤
      (Real.sqrt (A + B))⁻¹ * ((Real.sqrt A)⁻¹ + (Real.sqrt B)⁻¹) := by
  let sa := Real.sqrt A
  let sb := Real.sqrt B
  let sab := Real.sqrt (A + B)
  have hsa : 0 < sa := Real.sqrt_pos.mpr hA
  have hsb : 0 < sb := Real.sqrt_pos.mpr hB
  have hsab : 0 < sab := Real.sqrt_pos.mpr (by linarith)
  have hsumpos : 0 < sa + sb := by positivity
  have hle : sab ≤ sa + sb := sqrt_add_le_sqrt_add (le_of_lt hA) (le_of_lt hB)
  have hDpos : 0 < sab * sa * sb := by positivity
  have hDle : sab * sa * sb ≤ (sa + sb) * sa * sb := by
    gcongr
  calc
    (Real.sqrt A * Real.sqrt B)⁻¹ = (sa + sb) / ((sa + sb) * sa * sb) := by
      dsimp [sa, sb]
      field_simp [hsa.ne', hsb.ne', hsumpos.ne']
    _ ≤ (sa + sb) / (sab * sa * sb) := by
      exact div_le_div_of_nonneg_left (le_of_lt hsumpos) hDpos hDle
    _ = (Real.sqrt (A + B))⁻¹ * ((Real.sqrt A)⁻¹ + (Real.sqrt B)⁻¹) := by
      dsimp [sa, sb, sab]
      field_simp [hsab.ne', hsa.ne', hsb.ne']
      ring

end CD005Cauchy
