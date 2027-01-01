import CondenserMeasure
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

lemma muDens_nonneg_core (A c t : ℝ) : 0 ≤ muDens A c t := by
  dsimp [muDens]
  positivity

/-- Integrability of a logarithmic kernel against a plate density. -/
lemma logKernel_intervalIntegrable {A c p q w : ℝ}
    (hmu : IntervalIntegrable (muDens A c) volume p q)
    (hw : ∀ t ∈ Set.uIcc p q, w - t ≠ 0) :
    IntervalIntegrable (fun t => muDens A c t * Real.log |w - t|) volume p q := by
  have hsub : ContinuousOn (fun t : ℝ => w - t) (Set.uIcc p q) :=
    continuousOn_const.sub continuousOn_id
  have hlog : ContinuousOn (fun t : ℝ => Real.log |w - t|) (Set.uIcc p q) := by
    simpa only [Real.log_abs] using hsub.log hw
  have hmul := hmu.continuousOn_mul hlog
  simpa only [mul_comm] using hmul

/-- Differentiation under one plate's logarithmic-potential integral. -/
lemma hasDerivAt_logKernel_integral {A c p q z d : ℝ} {s : Set ℝ}
    (hmu : IntervalIntegrable (muDens A c) volume p q)
    (hd : 0 < d) (hs : s ∈ 𝓝 z)
    (hbound : ∀ t ∈ Set.uIcc p q, ∀ w ∈ s, d ≤ |w - t|) :
    IntervalIntegrable (fun t => muDens A c t / (z - t)) volume p q ∧
      HasDerivAt (fun w => ∫ t in p..q, muDens A c t * Real.log |w - t|)
        (∫ t in p..q, muDens A c t / (z - t)) z := by
  have hzs : z ∈ s := mem_of_mem_nhds hs
  have hne : ∀ t ∈ Set.uIcc p q, z - t ≠ 0 := by
    intro t ht
    exact abs_pos.mp (hd.trans_le (hbound t ht z hzs))
  have hcauchy : IntervalIntegrable (fun t => muDens A c t / (z - t)) volume p q := by
    have hsub : ContinuousOn (fun t : ℝ => z - t) (Set.uIcc p q) :=
      continuousOn_const.sub continuousOn_id
    have hcont : ContinuousOn (fun t : ℝ => 1 / (z - t)) (Set.uIcc p q) := by
      have hi := hsub.inv₀ hne
      rw [Pi.inv_def] at hi
      simpa only [one_div] using hi
    have hmul := hmu.continuousOn_mul hcont
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hmul
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (fun t => muDens A c t * Real.log |w - t|)
        (volume.restrict (Set.uIoc p q)) := by
    filter_upwards [hs] with w hw
    have hne' : ∀ t ∈ Set.uIcc p q, w - t ≠ 0 := by
      intro t ht
      exact abs_pos.mp (hd.trans_le (hbound t ht w hw))
    exact (intervalIntegrable_iff.mp (logKernel_intervalIntegrable hmu hne')).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun t => muDens A c t / (z - t))
      (volume.restrict (Set.uIoc p q)) :=
    (intervalIntegrable_iff.mp hcauchy).aestronglyMeasurable
  have h_bound : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc p q → ∀ w ∈ s,
      ‖muDens A c t / (w - t)‖ ≤ muDens A c t / d := by
    filter_upwards [] with t
    intro ht w hw
    have hdt := hbound t (Set.uIoc_subset_uIcc ht) w hw
    rw [norm_div, Real.norm_of_nonneg (muDens_nonneg_core A c t), Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (muDens_nonneg_core A c t) hd hdt
  have hbound_int : IntervalIntegrable (fun t => muDens A c t / d) volume p q := by
    have h := hmu.const_mul (1 / d)
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm, mul_one] using h
  have h_diff : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc p q → ∀ w ∈ s,
      HasDerivAt (fun w => muDens A c t * Real.log |w - t|)
        (muDens A c t / (w - t)) w := by
    filter_upwards [] with t
    intro ht w hw
    have hdt := hbound t (Set.uIoc_subset_uIcc ht) w hw
    have hne' : w - t ≠ 0 := abs_pos.mp (hd.trans_le hdt)
    have hlog := ((hasDerivAt_id w).sub_const t).log hne'
    have hlogabs : HasDerivAt (fun w => Real.log |w - t|) (1 / (w - t)) w := by
      simpa only [id_eq, Real.log_abs, one_div] using hlog
    simpa only [one_div, div_eq_mul_inv, one_mul] using
      (HasDerivAt.const_mul (muDens A c t) hlogabs)
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas (logKernel_intervalIntegrable hmu hne) hF'_meas
    h_bound hbound_int h_diff

/-- The genuine logarithmic potential of the two-plate condenser density. -/
def logPotential (A c z : ℝ) : ℝ :=
  (∫ t in A..c, muDens A c t * Real.log |z - t|) +
    (∫ t in (-1 : ℝ)..1, muDens A c t * Real.log |z - t|)

lemma hasDerivAt_logPotential_exterior_right {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hz : 1 < z) :
    HasDerivAt (logPotential A c) (cauchyTransform A c z) z := by
  let d : ℝ := (z - 1) / 2
  let s : Set ℝ := Set.Ioi ((1 + z) / 2)
  have hd : 0 < d := by dsimp [d]; linarith
  have hs : s ∈ 𝓝 z := by
    apply Ioi_mem_nhds
    linarith
  have hL := hasDerivAt_logKernel_integral
    (muDens_intervalIntegrable_left hAc hc1) hd hs
    (by
      intro t ht w hw
      rw [Set.uIcc_of_le hAc.le] at ht
      have hw' : (1 + z) / 2 < w := hw
      have hpos : 0 < w - t := by dsimp [d] at *; linarith [ht.2, hc1]
      rw [abs_of_pos hpos]
      dsimp [d]
      linarith [ht.2, hc1])
  have hR := hasDerivAt_logKernel_integral
    (muDens_intervalIntegrable_right hAc hc1) hd hs
    (by
      intro t ht w hw
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hw' : (1 + z) / 2 < w := hw
      have hpos : 0 < w - t := by dsimp [d] at *; linarith [ht.2]
      rw [abs_of_pos hpos]
      dsimp [d]
      linarith [ht.2])
  exact hL.2.add hR.2

lemma hasDerivAt_logPotential_gap {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hzc : c < z) (hz1 : z < -1) :
    HasDerivAt (logPotential A c) (cauchyTransform A c z) z := by
  let dL : ℝ := (z - c) / 2
  let sL : Set ℝ := Set.Ioi ((c + z) / 2)
  let dR : ℝ := (-1 - z) / 2
  let sR : Set ℝ := Set.Iio ((-1 + z) / 2)
  have hdL : 0 < dL := by dsimp [dL]; linarith
  have hsL : sL ∈ 𝓝 z := by
    apply Ioi_mem_nhds
    linarith
  have hdR : 0 < dR := by dsimp [dR]; linarith
  have hsR : sR ∈ 𝓝 z := by
    apply Iio_mem_nhds
    linarith
  have hL := hasDerivAt_logKernel_integral
    (muDens_intervalIntegrable_left hAc hc1) hdL hsL
    (by
      intro t ht w hw
      rw [Set.uIcc_of_le hAc.le] at ht
      have hw' : (c + z) / 2 < w := hw
      have hpos : 0 < w - t := by dsimp [dL] at *; linarith [ht.2]
      rw [abs_of_pos hpos]
      dsimp [dL]
      linarith [ht.2])
  have hR := hasDerivAt_logKernel_integral
    (muDens_intervalIntegrable_right hAc hc1) hdR hsR
    (by
      intro t ht w hw
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hw' : w < (-1 + z) / 2 := hw
      have hneg : w - t < 0 := by dsimp [dR] at *; linarith [ht.1]
      rw [abs_of_neg hneg]
      dsimp [dR]
      linarith [ht.1])
  exact hL.2.add hR.2

/-- Off the cuts, Plemelj inversion identifies the logarithmic-potential
derivative with the algebraic condenser slope. -/
theorem hasDerivAt_logPotential_slope_exterior_right {A c z : ℝ}
    (h : CauchyTransformIdentity A c) (hz : 1 < z) :
    HasDerivAt (logPotential A c) (slope A c z) z := by
  have hd := hasDerivAt_logPotential_exterior_right h.1 h.2.1 hz
  rwa [h.2.2.1 z hz] at hd

theorem hasDerivAt_logPotential_slope_gap {A c z : ℝ}
    (h : CauchyTransformIdentity A c) (hzc : c < z) (hz1 : z < -1) :
    HasDerivAt (logPotential A c) (-slope A c z) z := by
  have hd := hasDerivAt_logPotential_gap h.1 h.2.1 hzc hz1
  rwa [h.2.2.2 z hzc hz1] at hd


lemma hasDerivAt_algebraicPotential_exterior_right {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hz : 1 < z) :
    HasDerivAt (algebraicPotential A c) (slope A c z) z := by
  exact hasDerivAt_algebraicPotential_right (R := z + 1) hAc hc1
    (by linarith) ⟨hz, by linarith⟩

/-- On the right exterior, the genuine and algebraic potentials differ by a
constant as soon as their Cauchy transforms are identified. -/
theorem logPotential_sub_algebraicPotential_const_right {A c x y : ℝ}
    (h : CauchyTransformIdentity A c) (hx : 1 < x) (hy : 1 < y) :
    logPotential A c x - algebraicPotential A c x =
      logPotential A c y - algebraicPotential A c y := by
  apply IsOpen.is_const_of_deriv_eq_zero
    (f := fun w : ℝ => logPotential A c w - algebraicPotential A c w)
    isOpen_Ioi (convex_Ioi 1).isPreconnected
  · intro z hz
    exact ((hasDerivAt_logPotential_slope_exterior_right h hz).sub
      (hasDerivAt_algebraicPotential_exterior_right h.1 h.2.1 hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    have hd := (hasDerivAt_logPotential_slope_exterior_right h hz).sub
      (hasDerivAt_algebraicPotential_exterior_right h.1 h.2.1 hz)
    rw [sub_self] at hd
    exact hd.deriv
  · exact hx
  · exact hy

/-- The same rigidity on the central gap. -/
theorem logPotential_sub_algebraicPotential_const_gap {A c x y : ℝ}
    (h : CauchyTransformIdentity A c) (hxc : c < x) (hx1 : x < -1)
    (hyc : c < y) (hy1 : y < -1) :
    logPotential A c x - algebraicPotential A c x =
      logPotential A c y - algebraicPotential A c y := by
  apply IsOpen.is_const_of_deriv_eq_zero
    (f := fun w : ℝ => logPotential A c w - algebraicPotential A c w)
    isOpen_Ioo (convex_Ioo c (-1)).isPreconnected
  · intro z hz
    exact ((hasDerivAt_logPotential_slope_gap h hz.1 hz.2).sub
      (hasDerivAt_algebraicPotential_gap h.1 h.2.1 hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    have hd := (hasDerivAt_logPotential_slope_gap h hz.1 hz.2).sub
      (hasDerivAt_algebraicPotential_gap h.1 h.2.1 hz)
    rw [neg_sub_neg, sub_self] at hd
    exact hd.deriv
  · exact ⟨hxc, hx1⟩
  · exact ⟨hyc, hy1⟩


/-- Minimal remaining analytic inputs for the genuine logarithmic potential.
All off-cut derivatives and integrability fields are already proved; only
closed-interval continuity and plate constancy remain as arguments. -/
theorem potentialSpec_logPotential {A c R : ℝ}
    (h : CauchyTransformIdentity A c) (hR1 : 1 < R)
    (hcont_right : ContinuousOn (logPotential A c) (Set.Icc (1 : ℝ) R))
    (hcont_gap : ContinuousOn (logPotential A c) (Set.Icc c (-1 : ℝ)))
    (hplate_right : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      logPotential A c t = logPotential A c 1)
    (hplate_left : ∀ t ∈ Set.Icc A c,
      logPotential A c t = logPotential A c c) :
    PotentialSpec A c R (logPotential A c) where
  hAc := h.1
  hc1 := h.2.1
  hR1 := hR1
  hderiv_right := by
    intro z hz
    simpa [slope] using hasDerivAt_logPotential_slope_exterior_right h hz.1
  hderiv_gap := by
    intro z hz
    simpa [slope] using hasDerivAt_logPotential_slope_gap h hz.1 hz.2
  hcont_right := hcont_right
  hcont_gap := hcont_gap
  hint_right := slope_intervalIntegrable_right h.1 h.2.1 hR1
  hint_gap := (slope_intervalIntegrable_gap h.1 h.2.1).neg
  hplate_right := hplate_right
  hplate_left := hplate_left

theorem logPotential_R_sub_one {A c R : ℝ}
    (h : CauchyTransformIdentity A c) (hR1 : 1 < R)
    (hcont_right : ContinuousOn (logPotential A c) (Set.Icc (1 : ℝ) R))
    (hcont_gap : ContinuousOn (logPotential A c) (Set.Icc c (-1 : ℝ)))
    (hplate_right : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      logPotential A c t = logPotential A c 1)
    (hplate_left : ∀ t ∈ Set.Icc A c,
      logPotential A c t = logPotential A c c) :
    logPotential A c R - logPotential A c 1 = Jint A R c :=
  potential_R_sub_plate_right
    (potentialSpec_logPotential h hR1 hcont_right hcont_gap hplate_right hplate_left)

theorem logPotential_c_sub_neg_one {A c R : ℝ}
    (h : CauchyTransformIdentity A c) (hR1 : 1 < R)
    (hcont_right : ContinuousOn (logPotential A c) (Set.Icc (1 : ℝ) R))
    (hcont_gap : ContinuousOn (logPotential A c) (Set.Icc c (-1 : ℝ)))
    (hplate_right : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      logPotential A c t = logPotential A c 1)
    (hplate_left : ∀ t ∈ Set.Icc A c,
      logPotential A c t = logPotential A c c) :
    logPotential A c c - logPotential A c (-1) = Iint A c :=
  potential_plate_left_sub_plate_right
    (potentialSpec_logPotential h hR1 hcont_right hcont_gap hplate_right hplate_left)

end CD005Condenser

#print axioms CD005Condenser.hasDerivAt_logKernel_integral
#print axioms CD005Condenser.hasDerivAt_logPotential_exterior_right
#print axioms CD005Condenser.hasDerivAt_logPotential_gap
#print axioms CD005Condenser.logPotential_sub_algebraicPotential_const_right
#print axioms CD005Condenser.logPotential_sub_algebraicPotential_const_gap
#print axioms CD005Condenser.potentialSpec_logPotential
