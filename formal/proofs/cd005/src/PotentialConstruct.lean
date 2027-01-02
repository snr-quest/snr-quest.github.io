import CondenserPotential
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- The algebraic off-plate slope of the condenser potential. -/
def slope (A c t : ℝ) : ℝ := (t - c) / Real.sqrt (Q A c t)

lemma continuousAt_slope_of_Q_pos {A c x : ℝ} (hx : 0 < Q A c x) :
    ContinuousAt (slope A c) x := by
  have hQ : ContinuousAt (Q A c) x := by
    change ContinuousAt (fun t : ℝ => (t - A) * (t - c) * (t * t - 1)) x
    fun_prop
  exact (continuousAt_id.sub continuousAt_const).div
    (Real.continuous_sqrt.continuousAt.comp hQ)
    (Real.sqrt_ne_zero'.mpr hx)

lemma continuousOn_slope_of_Q_pos {A c : ℝ} {s : Set ℝ}
    (hs : ∀ x ∈ s, 0 < Q A c x) : ContinuousOn (slope A c) s := by
  intro x hx
  exact (continuousAt_slope_of_Q_pos (hs x hx)).continuousWithinAt

/-- Comparison on the open interval suffices for interval integrability. -/
lemma intervalIntegrable_of_bound {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hf : ContinuousOn f (Set.Ioo a b))
    (hbound : ∀ x ∈ Set.Ioo a b, ‖f x‖ ≤ g x) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le hab] at hg ⊢
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hg ⊢
  exact hg.mono' (hf.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono hbound)

/-- The right-endpoint inverse-square-root kernel is interval integrable. -/
lemma intervalIntegrable_inv_sqrt_sub_core (a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun x => 1 / Real.sqrt (x - a)) volume a b := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := fun x => 2 * Real.sqrt (x - a))
  · exact (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))).continuousOn
  · intro x hx
    have hax : a < x := by simpa [min_eq_left hab] using hx.1
    have hxa : x - a ≠ 0 := by linarith
    convert HasDerivAt.const_mul 2
      (((hasDerivAt_id x).sub_const a).sqrt hxa) using 1 <;>
      simp only [id_eq] ; ring
  · intro x hx
    have hax : a < x := by simpa [min_eq_left hab] using hx.1
    have hs : 0 < Real.sqrt (x - a) := Real.sqrt_pos.mpr (by linarith)
    positivity

/-- The left-endpoint inverse-square-root kernel is interval integrable. -/
lemma intervalIntegrable_inv_sqrt_sub_core_rev (b a : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun x => 1 / Real.sqrt (b - x)) volume a b := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := fun x => -2 * Real.sqrt (b - x))
  · exact (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).continuousOn
  · intro x hx
    have hxb : x < b := by simpa [max_eq_right hab] using hx.2
    have hxb' : b - x ≠ 0 := by linarith
    convert HasDerivAt.const_mul (-2)
      (((hasDerivAt_id x).const_sub b).sqrt hxb') using 1 <;>
      simp only [id_eq] ; ring
  · intro x hx
    have hxb : x < b := by simpa [max_eq_right hab] using hx.2
    have hs : 0 < Real.sqrt (b - x) := Real.sqrt_pos.mpr (by linarith)
    positivity

/-- Pointwise cancellation of the zero at `c` in the algebraic slope. -/
lemma slope_eq_sqrt {A c t : ℝ} (hAt : 0 < t - A) (htc : 0 < t - c)
    (ht2 : 0 < t * t - 1) :
    slope A c t = Real.sqrt (t - c) / Real.sqrt ((t - A) * (t * t - 1)) := by
  have hsA : 0 < Real.sqrt (t - A) := Real.sqrt_pos.mpr hAt
  have hsc : 0 < Real.sqrt (t - c) := Real.sqrt_pos.mpr htc
  have hs2 : 0 < Real.sqrt (t * t - 1) := Real.sqrt_pos.mpr ht2
  have hsqc : Real.sqrt (t - c) * Real.sqrt (t - c) = t - c :=
    Real.mul_self_sqrt htc.le
  dsimp [slope]
  rw [sqrt_Q_eq_sqrt_mul_sqrt hAt.le htc.le ht2.le]
  calc
    (t - c) / (Real.sqrt (t - A) * Real.sqrt (t - c) * Real.sqrt (t * t - 1)) =
        (Real.sqrt (t - c) * Real.sqrt (t - c)) /
          (Real.sqrt (t - A) * Real.sqrt (t - c) * Real.sqrt (t * t - 1)) := by
            rw [hsqc]
    _ = Real.sqrt (t - c) / Real.sqrt ((t - A) * (t * t - 1)) := by
          rw [Real.sqrt_mul hAt.le]
          field_simp [hsA.ne', hsc.ne', hs2.ne']

lemma slope_le_right {A c R t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (_hR1 : 1 < R) (ht : t ∈ Set.Ioo (1 : ℝ) R) :
    ‖slope A c t‖ ≤
      (Real.sqrt (R - c) / (Real.sqrt (1 - A) * Real.sqrt 2)) *
        (1 / Real.sqrt (t - 1)) := by
  have h1t : 1 < t := ht.1
  have htR : t < R := ht.2
  have hAt : 0 < t - A := by linarith
  have htc : 0 < t - c := by linarith
  have ht2 : 0 < t * t - 1 := by nlinarith
  have hQ : 0 < Q A c t := Q_pos_on_right_exterior hAc hc1 h1t
  have hslope : 0 ≤ slope A c t := by
    dsimp [slope]
    positivity
  rw [Real.norm_of_nonneg hslope, slope_eq_sqrt hAt htc ht2]
  have hD : Real.sqrt ((t - A) * (t * t - 1)) =
      Real.sqrt (t - A) * Real.sqrt (t - 1) * Real.sqrt (t + 1) := by
    rw [show t * t - 1 = (t - 1) * (t + 1) by ring,
      Real.sqrt_mul hAt.le, Real.sqrt_mul (by linarith : 0 ≤ t - 1)]
    ring
  rw [hD]
  have hN : Real.sqrt (t - c) ≤ Real.sqrt (R - c) :=
    Real.sqrt_le_sqrt (by linarith)
  have hA : Real.sqrt (1 - A) ≤ Real.sqrt (t - A) :=
    Real.sqrt_le_sqrt (by linarith)
  have hp : Real.sqrt 2 ≤ Real.sqrt (t + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hs1A : 0 < Real.sqrt (1 - A) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hden0 : 0 < Real.sqrt (1 - A) * Real.sqrt 2 := mul_pos hs1A hs2
  have hden : Real.sqrt (1 - A) * Real.sqrt 2 ≤
      Real.sqrt (t - A) * Real.sqrt (t + 1) :=
    mul_le_mul hA hp (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hbase : Real.sqrt (t - c) / (Real.sqrt (t - A) * Real.sqrt (t + 1)) ≤
      Real.sqrt (R - c) / (Real.sqrt (1 - A) * Real.sqrt 2) :=
    div_le_div₀ (Real.sqrt_nonneg _) hN hden0 hden
  calc
    Real.sqrt (t - c) /
        (Real.sqrt (t - A) * Real.sqrt (t - 1) * Real.sqrt (t + 1)) =
      (Real.sqrt (t - c) / (Real.sqrt (t - A) * Real.sqrt (t + 1))) /
        Real.sqrt (t - 1) := by ring
    _ ≤ (Real.sqrt (R - c) / (Real.sqrt (1 - A) * Real.sqrt 2)) /
        Real.sqrt (t - 1) :=
      div_le_div_of_nonneg_right hbase (Real.sqrt_nonneg _)
    _ = (Real.sqrt (R - c) / (Real.sqrt (1 - A) * Real.sqrt 2)) *
        (1 / Real.sqrt (t - 1)) := by ring

lemma slope_intervalIntegrable_right {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) : IntervalIntegrable (slope A c) volume 1 R := by
  apply intervalIntegrable_of_bound hR1.le
    ((intervalIntegrable_inv_sqrt_sub_core 1 R hR1.le).const_mul
      (Real.sqrt (R - c) / (Real.sqrt (1 - A) * Real.sqrt 2)))
  · apply continuousOn_slope_of_Q_pos
    intro t ht
    exact Q_pos_on_right_exterior hAc hc1 ht.1
  · intro t ht
    exact slope_le_right hAc hc1 hR1 ht

lemma slope_le_gap {A c t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (ht : t ∈ Set.Ioo c (-1 : ℝ)) :
    ‖slope A c t‖ ≤
      (Real.sqrt (-1 - c) / (Real.sqrt (c - A) * Real.sqrt 2)) *
        (1 / Real.sqrt (-1 - t)) := by
  have hct : c < t := ht.1
  have ht1 : t < -1 := ht.2
  have hAt : 0 < t - A := by linarith
  have htc : 0 < t - c := by linarith
  have ht2 : 0 < t * t - 1 := by nlinarith
  have hQ : 0 < Q A c t := Q_pos_on_gap hAc hc1 hct ht1
  have hslope : 0 ≤ slope A c t := by
    dsimp [slope]
    positivity
  rw [Real.norm_of_nonneg hslope, slope_eq_sqrt hAt htc ht2]
  have hD : Real.sqrt ((t - A) * (t * t - 1)) =
      Real.sqrt (t - A) * Real.sqrt (-1 - t) * Real.sqrt (1 - t) := by
    rw [show t * t - 1 = (1 - t) * (-1 - t) by ring,
      Real.sqrt_mul hAt.le, Real.sqrt_mul (by linarith : 0 ≤ 1 - t)]
    ring
  rw [hD]
  have hN : Real.sqrt (t - c) ≤ Real.sqrt (-1 - c) :=
    Real.sqrt_le_sqrt (by linarith)
  have hA : Real.sqrt (c - A) ≤ Real.sqrt (t - A) :=
    Real.sqrt_le_sqrt (by linarith)
  have hp : Real.sqrt 2 ≤ Real.sqrt (1 - t) :=
    Real.sqrt_le_sqrt (by linarith)
  have hscA : 0 < Real.sqrt (c - A) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hden0 : 0 < Real.sqrt (c - A) * Real.sqrt 2 := mul_pos hscA hs2
  have hden : Real.sqrt (c - A) * Real.sqrt 2 ≤
      Real.sqrt (t - A) * Real.sqrt (1 - t) :=
    mul_le_mul hA hp (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hbase : Real.sqrt (t - c) / (Real.sqrt (t - A) * Real.sqrt (1 - t)) ≤
      Real.sqrt (-1 - c) / (Real.sqrt (c - A) * Real.sqrt 2) :=
    div_le_div₀ (Real.sqrt_nonneg _) hN hden0 hden
  calc
    Real.sqrt (t - c) /
        (Real.sqrt (t - A) * Real.sqrt (-1 - t) * Real.sqrt (1 - t)) =
      (Real.sqrt (t - c) / (Real.sqrt (t - A) * Real.sqrt (1 - t))) /
        Real.sqrt (-1 - t) := by ring
    _ ≤ (Real.sqrt (-1 - c) / (Real.sqrt (c - A) * Real.sqrt 2)) /
        Real.sqrt (-1 - t) :=
      div_le_div_of_nonneg_right hbase (Real.sqrt_nonneg _)
    _ = (Real.sqrt (-1 - c) / (Real.sqrt (c - A) * Real.sqrt 2)) *
        (1 / Real.sqrt (-1 - t)) := by ring

lemma slope_intervalIntegrable_gap {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    IntervalIntegrable (slope A c) volume c (-1) := by
  apply intervalIntegrable_of_bound hc1.le
    ((intervalIntegrable_inv_sqrt_sub_core_rev (-1) c hc1.le).const_mul
      (Real.sqrt (-1 - c) / (Real.sqrt (c - A) * Real.sqrt 2)))
  · apply continuousOn_slope_of_Q_pos
    intro t ht
    exact Q_pos_on_gap hAc hc1 ht.1 ht.2
  · intro t ht
    exact slope_le_gap hAc hc1 ht


/-- A primitive of the algebraic slope, extended constantly over the plates. -/
def algebraicPotential (A c z : ℝ) : ℝ :=
  if 1 ≤ z then ∫ t in (1 : ℝ)..z, slope A c t
  else if -1 ≤ z then 0
  else if c ≤ z then ∫ t in (-1 : ℝ)..z, -slope A c t
  else ∫ t in (-1 : ℝ)..c, -slope A c t

lemma hasDerivAt_algebraicPotential_right {A c R z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) (hz : z ∈ Set.Ioo (1 : ℝ) R) :
    HasDerivAt (algebraicPotential A c) (slope A c z) z := by
  have hcon : ContinuousOn (slope A c) (Set.Ioo (1 : ℝ) R) := by
    apply continuousOn_slope_of_Q_pos
    intro t ht
    exact Q_pos_on_right_exterior hAc hc1 ht.1
  have hint : IntervalIntegrable (slope A c) volume 1 z := by
    apply (slope_intervalIntegrable_right hAc hc1 hR1).mono_set
    apply Set.uIcc_subset_uIcc
    · exact Set.left_mem_uIcc
    · rw [Set.uIcc_of_le hR1.le]
      exact ⟨hz.1.le, hz.2.le⟩
  have hder := intervalIntegral.integral_hasDerivAt_right hint
    (hcon.stronglyMeasurableAtFilter isOpen_Ioo z hz)
    (isOpen_Ioo.continuousOn_iff.mp hcon hz)
  apply hder.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hz.1] with w hw
  simp [algebraicPotential, hw.le]

lemma hasDerivAt_algebraicPotential_gap {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hz : z ∈ Set.Ioo c (-1 : ℝ)) :
    HasDerivAt (algebraicPotential A c) (-slope A c z) z := by
  have hcon : ContinuousOn (fun t => -slope A c t) (Set.Ioo c (-1 : ℝ)) := by
    apply ContinuousOn.neg
    apply continuousOn_slope_of_Q_pos
    intro t ht
    exact Q_pos_on_gap hAc hc1 ht.1 ht.2
  have hint : IntervalIntegrable (fun t => -slope A c t) volume (-1) z := by
    apply (slope_intervalIntegrable_gap hAc hc1).neg.mono_set
    apply Set.uIcc_subset_uIcc
    · exact Set.right_mem_uIcc
    · rw [Set.uIcc_of_le hc1.le]
      exact ⟨hz.1.le, hz.2.le⟩
  have hder := intervalIntegral.integral_hasDerivAt_right hint
    (hcon.stronglyMeasurableAtFilter isOpen_Ioo z hz)
    (isOpen_Ioo.continuousOn_iff.mp hcon hz)
  apply hder.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hz.2, lt_mem_nhds hz.1] with w hw1 hwc
  have hw1' : w < 1 := by linarith
  simp [algebraicPotential, not_le_of_gt hw1', not_le_of_gt hw1, hwc.le]

lemma continuousOn_algebraicPotential_right {A c R : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    ContinuousOn (algebraicPotential A c) (Set.Icc (1 : ℝ) R) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (a := (1 : ℝ)) (slope_intervalIntegrable_right hAc hc1 hR1)
    Set.left_mem_uIcc
  rw [Set.uIcc_of_le hR1.le] at hprim
  apply hprim.congr
  intro z hz
  simp [algebraicPotential, hz.1]

lemma continuousOn_algebraicPotential_gap {A c : ℝ}
    (hAc : A < c) (hc1 : c < -1) :
    ContinuousOn (algebraicPotential A c) (Set.Icc c (-1 : ℝ)) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (a := (-1 : ℝ)) (slope_intervalIntegrable_gap hAc hc1).neg
    Set.right_mem_uIcc
  rw [Set.uIcc_of_le hc1.le] at hprim
  apply hprim.congr
  intro z hz
  by_cases hm1 : -1 ≤ z
  · have hzeq : z = -1 := le_antisymm hz.2 hm1
    subst z
    simp [algebraicPotential]
  · have h1 : ¬1 ≤ z := by linarith [hz.2]
    simp [algebraicPotential, h1, hm1, hz.1]

/-- The algebraic primitive discharges the complete real potential interface. -/
theorem potentialSpec_algebraicPotential {A c R : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    PotentialSpec A c R (algebraicPotential A c) where
  hAc := hAc
  hc1 := hc1
  hR1 := hR1
  hderiv_right := by
    intro z hz
    simpa [slope] using hasDerivAt_algebraicPotential_right hAc hc1 hR1 hz
  hderiv_gap := by
    intro z hz
    simpa [slope] using hasDerivAt_algebraicPotential_gap hAc hc1 hz
  hcont_right := continuousOn_algebraicPotential_right hAc hc1 hR1
  hcont_gap := continuousOn_algebraicPotential_gap hAc hc1
  hint_right := slope_intervalIntegrable_right hAc hc1 hR1
  hint_gap := (slope_intervalIntegrable_gap hAc hc1).neg
  hplate_right := by
    intro t ht
    have hp1 : algebraicPotential A c 1 = 0 := by simp [algebraicPotential]
    have hpt : algebraicPotential A c t = 0 := by
      by_cases h1 : 1 ≤ t
      · have hteq : t = 1 := le_antisymm ht.2 h1
        subst t
        exact hp1
      · simp [algebraicPotential, h1, ht.1]
    rw [hpt, hp1]
  hplate_left := by
    intro t ht
    by_cases hct : c ≤ t
    · have hteq : t = c := le_antisymm ht.2 hct
      subst t
      rfl
    · have h1 : ¬1 ≤ t := by linarith [ht.2, hc1]
      have hm1 : ¬-1 ≤ t := by linarith [ht.2, hc1]
      have hc1' : ¬1 ≤ c := by linarith
      have hcm1 : ¬-1 ≤ c := by linarith
      simp [algebraicPotential, h1, hm1, hct, hc1', hcm1]

/-- Unconditional potential differences for the constructed primitive. -/
theorem algebraicPotential_R_sub_one {A c R : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    algebraicPotential A c R - algebraicPotential A c 1 = Jint A R c :=
  potential_R_sub_plate_right (potentialSpec_algebraicPotential hAc hc1 hR1)

theorem algebraicPotential_c_sub_neg_one {A c R : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    algebraicPotential A c c - algebraicPotential A c (-1) = Iint A c :=
  potential_plate_left_sub_plate_right (potentialSpec_algebraicPotential hAc hc1 hR1)

end CD005Condenser

#print axioms CD005Condenser.slope_intervalIntegrable_right
#print axioms CD005Condenser.slope_intervalIntegrable_gap
#print axioms CD005Condenser.potentialSpec_algebraicPotential
#print axioms CD005Condenser.algebraicPotential_R_sub_one
