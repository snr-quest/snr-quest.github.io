import LogPotential
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- Total condenser mass, split over its two plates. -/
def totalMass (A c : ℝ) : ℝ :=
  (∫ t in A..c, muDens A c t) + (∫ t in (-1 : ℝ)..1, muDens A c t)

lemma cauchyKernel_intervalIntegrable_of {A c p q z : ℝ}
    (hmu : IntervalIntegrable (muDens A c) volume p q)
    (hz : ∀ t ∈ Set.uIcc p q, z - t ≠ 0) :
    IntervalIntegrable (fun t => muDens A c t / (z - t)) volume p q := by
  have hsub : ContinuousOn (fun t : ℝ => z - t) (Set.uIcc p q) :=
    continuousOn_const.sub continuousOn_id
  have hcont : ContinuousOn (fun t : ℝ => 1 / (z - t)) (Set.uIcc p q) := by
    have hi := hsub.inv₀ hz
    rw [Pi.inv_def] at hi
    simpa only [one_div] using hi
  have hmul := hmu.continuousOn_mul hcont
  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hmul

lemma tendsto_ratio_atTop (t : ℝ) :
    Tendsto (fun z : ℝ => z / (z - t)) atTop (𝓝 1) := by
  have ht0 : Tendsto (fun z : ℝ => t / z) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul t
    simpa only [div_eq_mul_inv, zero_mul, mul_zero, one_mul] using h
  have hden : Tendsto (fun z : ℝ => 1 - t / z) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ht0
    simpa using h
  have hinv : Tendsto (fun z : ℝ => (1 - t / z)⁻¹) atTop (𝓝 1) := by
    have h := hden.inv₀ one_ne_zero
    simpa using h
  apply hinv.congr'
  filter_upwards [eventually_gt_atTop (max 0 t)] with z hz
  have hz0 : 0 < z := lt_of_le_of_lt (le_max_left 0 t) hz
  have hzt : t < z := lt_of_le_of_lt (le_max_right 0 t) hz
  have hz0' : z ≠ 0 := ne_of_gt hz0
  have hzt' : z - t ≠ 0 := by linarith
  field_simp [hz0', hzt']

/-- The scaled Cauchy integral on any plate lying to the left of `1`. -/
lemma tendsto_scaled_cauchy_plate {A c p q M : ℝ}
    (_hAc : A < c) (_hc1 : c < -1) (hpq : p < q) (hq : q ≤ 1)
    (hM : 1 ≤ M) (hplate : ∀ t ∈ Set.uIoc p q, |t| ≤ M)
    (hmu : IntervalIntegrable (muDens A c) volume p q) :
    Tendsto (fun z : ℝ => z * (∫ t in p..q, muDens A c t / (z - t)))
      atTop (𝓝 (∫ t in p..q, muDens A c t)) := by
  let F : ℝ → ℝ → ℝ := fun z t => z * (muDens A c t / (z - t))
  let bound : ℝ → ℝ := fun t => 2 * muDens A c t
  have hF_meas : ∀ᶠ z : ℝ in atTop,
      AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc p q)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
    have hzne : ∀ t ∈ Set.uIcc p q, z - t ≠ 0 := by
      intro t ht
      have htq : t ≤ q := by
        rw [Set.uIcc_of_le hpq.le] at ht
        exact ht.2
      linarith
    have hi := cauchyKernel_intervalIntegrable_of hmu hzne
    have hiz := hi.const_mul z
    exact (intervalIntegrable_iff.mp hiz).aestronglyMeasurable
  have h_bound : ∀ᶠ z : ℝ in atTop,
      ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc p q → ‖F z t‖ ≤ bound t := by
    filter_upwards [eventually_ge_atTop (2 * M)] with z hz
    filter_upwards [] with t
    intro ht
    have htM := hplate t ht
    have ht_le : t ≤ M := (le_abs_self t).trans htM
    have hzM : 2 * M ≤ z := hz
    have hzt : 0 < z - t := by linarith
    have hz0 : 0 < z := by linarith
    have hratio : z / (z - t) ≤ 2 := by
      apply (div_le_iff₀ hzt).2
      linarith
    have hnon : 0 ≤ muDens A c t * (z / (z - t)) :=
      mul_nonneg (muDens_nonneg_core A c t) (div_nonneg hz0.le hzt.le)
    have heq : F z t = muDens A c t * (z / (z - t)) := by
      dsimp [F]
      ring
    rw [heq, Real.norm_of_nonneg hnon]
    calc
      muDens A c t * (z / (z - t)) ≤ muDens A c t * 2 :=
        mul_le_mul_of_nonneg_left hratio (muDens_nonneg_core A c t)
      _ = bound t := by dsimp [bound]; ring
  have hbound_int : IntervalIntegrable bound volume p q := by
    have h := hmu.const_mul 2
    exact h
  have h_lim : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc p q →
      Tendsto (fun z => F z t) atTop (𝓝 (muDens A c t)) := by
    filter_upwards [] with t
    intro ht
    have hratio := tendsto_ratio_atTop t
    have hlim := Tendsto.const_mul (muDens A c t) hratio
    have heq : (fun z => F z t) = fun z => muDens A c t * (z / (z - t)) := by
      funext z
      dsimp [F]
      ring
    rw [heq]
    simpa using hlim
  simpa only [F, intervalIntegral.integral_const_mul] using
    (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      bound hF_meas h_bound hbound_int h_lim)

lemma tendsto_scaled_cauchyTransform {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Tendsto (fun z : ℝ => z * cauchyTransform A c z) atTop (𝓝 (totalMass A c)) := by
  have hM : (1 : ℝ) ≤ max (-A) 1 := le_max_right _ _
  have hL := tendsto_scaled_cauchy_plate (p := A) (q := c) (M := max (-A) 1)
    hAc hc1 hAc (by linarith) hM
    (by
      intro t ht
      rw [Set.uIoc_of_le hAc.le] at ht
      rw [abs_of_neg (by linarith [ht.2, hc1])]
      exact (by linarith [ht.1] : -t ≤ -A).trans (le_max_left _ _))
    (muDens_intervalIntegrable_left hAc hc1)
  have hR := tendsto_scaled_cauchy_plate (p := (-1 : ℝ)) (q := 1) (M := max (-A) 1)
    hAc hc1 (by norm_num) (by norm_num) hM
    (by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      exact (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩).trans (le_max_right _ _))
    (muDens_intervalIntegrable_right hAc hc1)
  have h := hL.add hR
  have heq : (fun z : ℝ => z * cauchyTransform A c z) = fun z =>
      z * (∫ t in A..c, muDens A c t / (z - t)) +
        z * (∫ t in (-1 : ℝ)..1, muDens A c t / (z - t)) := by
    funext z
    dsimp [cauchyTransform]
    ring
  rw [heq]
  simpa only [totalMass] using h

lemma tendsto_scaled_slope {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Tendsto (fun z : ℝ => z * slope A c z) atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun z => (1 - A / z) * (1 - c / z) * (1 - 1 / (z * z))
  have hinv : Tendsto (fun z : ℝ => 1 / z) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hA0 : Tendsto (fun z : ℝ => A / z) atTop (𝓝 0) := by
    have h := hinv.const_mul A
    simpa only [div_eq_mul_inv, zero_mul, mul_zero, one_mul] using h
  have hc0 : Tendsto (fun z : ℝ => c / z) atTop (𝓝 0) := by
    have h := hinv.const_mul c
    simpa only [div_eq_mul_inv, zero_mul, mul_zero, one_mul] using h
  have hzz0 : Tendsto (fun z : ℝ => 1 / (z * z)) atTop (𝓝 0) := by
    have h := hinv.mul hinv
    simpa only [one_div, mul_inv_rev, zero_mul] using h
  have hA : Tendsto (fun z : ℝ => 1 - A / z) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hA0
  have hc : Tendsto (fun z : ℝ => 1 - c / z) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hc0
  have hone : Tendsto (fun z : ℝ => 1 - 1 / (z * z)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hzz0
  have hf : Tendsto f atTop (𝓝 1) := by
    have h := (hA.mul hc).mul hone
    simpa only [f, one_mul, mul_one] using h
  have hsqrt : Tendsto (fun z => Real.sqrt (f z)) atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hf
    simpa only [Function.comp_def, Real.sqrt_one] using h
  have hright : Tendsto (fun z : ℝ => (1 - c / z) / Real.sqrt (f z)) atTop (𝓝 1) := by
    have h := hc.div hsqrt one_ne_zero
    simpa only [Pi.div_def, div_one] using h
  apply hright.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hz0 : 0 < z := by linarith
  have hQ : 0 < Q A c z := Q_pos_on_right_exterior hAc hc1 hz
  have hfactor : Q A c z = (z ^ 2) ^ 2 * f z := by
    dsimp [Q, f]
    field_simp
  have hfpos : 0 < f z := by
    have hprod : 0 < (z ^ 2) ^ 2 * f z := by rwa [← hfactor]
    exact (mul_pos_iff_of_pos_left (pow_pos (sq_pos_of_pos hz0) 2)).mp hprod
  have hroot : Real.sqrt (Q A c z) = z ^ 2 * Real.sqrt (f z) := by
    rw [hfactor, Real.sqrt_mul (sq_nonneg (z ^ 2)), Real.sqrt_sq (sq_nonneg z)]
  have hsroot : 0 < Real.sqrt (f z) := Real.sqrt_pos.mpr hfpos
  dsimp [slope]
  rw [hroot]
  field_simp [hz0.ne', hsroot.ne']

/-- Plemelj inversion forces the condenser density to have total mass one. -/
theorem totalMass_eq_one_of_cauchyTransformIdentity {A c : ℝ}
    (h : CauchyTransformIdentity A c) : totalMass A c = 1 := by
  have hmass := tendsto_scaled_cauchyTransform h.1 h.2.1
  have halg : Tendsto (fun z : ℝ => z * cauchyTransform A c z) atTop (𝓝 1) := by
    apply (tendsto_scaled_slope h.1 h.2.1).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
    rw [h.2.2.1 z hz]
    rfl
  exact tendsto_nhds_unique hmass halg

end CD005Condenser

#print axioms CD005Condenser.tendsto_scaled_cauchy_plate
#print axioms CD005Condenser.tendsto_scaled_slope
#print axioms CD005Condenser.totalMass_eq_one_of_cauchyTransformIdentity
