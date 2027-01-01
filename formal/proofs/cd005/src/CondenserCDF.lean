import SqrtIntegral
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- Integrability by a measurable, almost-everywhere nonnegative dominating function. -/
lemma intervalIntegrable_of_measurable_of_nonneg_le {f g : ℝ → ℝ} {x y : ℝ}
    (hxy : x ≤ y) (hf : Measurable f) (hg : IntervalIntegrable g volume x y)
    (h : ∀ t ∈ Set.Ioc x y, 0 ≤ f t ∧ f t ≤ g t) :
    IntervalIntegrable f volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy] at hg ⊢
  apply Integrable.mono' hg hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (h t ht).1]
  exact (h t ht).2

lemma measurable_muDens (A c : ℝ) : Measurable (muDens A c) := by
  unfold muDens Q
  fun_prop

/-- Explicit positive scale for the left-plate endpoint estimate. -/
def leftDensityScale (A c : ℝ) : ℝ :=
  Real.sqrt (c - A) / (π * Real.sqrt (c * c - 1))

/-- Explicit positive scale for the right-plate endpoint estimate. -/
def rightDensityScale (A c : ℝ) : ℝ :=
  Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A))

lemma leftDensityScale_nonneg (A c : ℝ) : 0 ≤ leftDensityScale A c := by
  unfold leftDensityScale; positivity

lemma rightDensityScale_nonneg (A c : ℝ) : 0 ≤ rightDensityScale A c := by
  unfold rightDensityScale; positivity

lemma neg_Q_left_factor (A c t : ℝ) :
    -Q A c t = (t - A) * (c - t) * (t * t - 1) := by
  dsimp [Q]; ring

lemma neg_Q_right_factor (A c t : ℝ) :
    -Q A c t = (t - A) * (t - c) * (1 - t * t) := by
  dsimp [Q]; ring

/-- On the left plate the factor `c-t` cancels one square-root factor. -/
lemma muDens_eq_left {A c t : ℝ} (_hAc : A < c) (hc1 : c < -1)
    (ht : t ∈ Set.Ioo A c) :
    muDens A c t = Real.sqrt (c - t) /
      (π * Real.sqrt ((t - A) * (t * t - 1))) := by
  have hA : 0 ≤ t - A := by linarith [ht.1]
  have hc : 0 ≤ c - t := by linarith [ht.2]
  have h2 : 0 ≤ t * t - 1 := by
    have hpos : 0 < (c - t) * (-(t + c)) :=
      mul_pos (sub_pos.mpr ht.2) (by linarith [ht.2, hc1])
    nlinarith
  have habs : |t - c| = c - t := by
    rw [abs_of_neg (by linarith [ht.2])]; ring
  rw [muDens, habs, neg_Q_left_factor, Real.sqrt_mul (mul_nonneg hA hc),
    Real.sqrt_mul hA, Real.sqrt_mul hA]
  calc
    (c - t) / (π * (Real.sqrt (t - A) * Real.sqrt (c - t) * Real.sqrt (t * t - 1))) =
        (Real.sqrt (c - t) * Real.sqrt (c - t)) /
          (π * (Real.sqrt (t - A) * Real.sqrt (c - t) * Real.sqrt (t * t - 1))) := by
      rw [Real.mul_self_sqrt hc]
    _ = Real.sqrt (c - t) /
          (π * (Real.sqrt (t - A) * Real.sqrt (t * t - 1))) := by
      have hπ : π ≠ 0 := Real.pi_pos.ne'
      have hA' : Real.sqrt (t - A) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith [ht.1])
      have hc' : Real.sqrt (c - t) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith [ht.2])
      have h2' : Real.sqrt (t * t - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by
        have : 0 < t * t - 1 := by
          have hpos : 0 < (c - t) * (-(t + c)) :=
            mul_pos (sub_pos.mpr ht.2) (by linarith [ht.2, hc1])
          nlinarith
        exact this)
      field_simp

/-- On the right plate the factor `t-c` cancels one square-root factor. -/
lemma muDens_eq_right {A c t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    muDens A c t = Real.sqrt (t - c) /
      (π * Real.sqrt ((t - A) * (1 - t * t))) := by
  have hA : 0 ≤ t - A := by linarith [ht.1, hc1, hAc]
  have hc : 0 ≤ t - c := by linarith [ht.1, hc1]
  have h2 : 0 ≤ 1 - t * t := by nlinarith [ht.1, ht.2]
  have habs : |t - c| = t - c := abs_of_pos (by linarith [ht.1, hc1])
  rw [muDens, habs, neg_Q_right_factor, Real.sqrt_mul (mul_nonneg hA hc),
    Real.sqrt_mul hA, Real.sqrt_mul hA]
  calc
    (t - c) / (π * (Real.sqrt (t - A) * Real.sqrt (t - c) * Real.sqrt (1 - t * t))) =
        (Real.sqrt (t - c) * Real.sqrt (t - c)) /
          (π * (Real.sqrt (t - A) * Real.sqrt (t - c) * Real.sqrt (1 - t * t))) := by
      rw [Real.mul_self_sqrt hc]
    _ = Real.sqrt (t - c) /
          (π * (Real.sqrt (t - A) * Real.sqrt (1 - t * t))) := by
      have hπ : π ≠ 0 := Real.pi_pos.ne'
      have hA' : Real.sqrt (t - A) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith [ht.1, hc1, hAc])
      have hc' : Real.sqrt (t - c) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith [ht.1, hc1])
      have h2' : Real.sqrt (1 - t * t) ≠ 0 := Real.sqrt_ne_zero'.mpr (by nlinarith [ht.1, ht.2])
      field_simp

lemma muDens_le_left {A c t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (ht : t ∈ Set.Ioc A c) :
    muDens A c t ≤ leftDensityScale A c / Real.sqrt (t - A) := by
  by_cases htc : t = c
  · subst t
    have hμ : muDens A c c = 0 := by simp [muDens, Q]
    rw [hμ]
    exact div_nonneg (leftDensityScale_nonneg _ _) (Real.sqrt_nonneg _)
  have ht' : t ∈ Set.Ioo A c := ⟨ht.1, lt_of_le_of_ne ht.2 htc⟩
  rw [muDens_eq_left hAc hc1 ht']
  unfold leftDensityScale
  rw [div_div]
  have hnum : Real.sqrt (c - t) ≤ Real.sqrt (c - A) :=
    Real.sqrt_le_sqrt (by linarith [ht.1])
  have h2 : c * c - 1 ≤ t * t - 1 := by
    have hpos : 0 < (c - t) * (-(t + c)) :=
      mul_pos (sub_pos.mpr ht'.2) (by linarith [ht'.2, hc1])
    nlinarith
  have hprod : Real.sqrt (t - A) * Real.sqrt (c * c - 1) ≤
      Real.sqrt ((t - A) * (t * t - 1)) := by
    rw [Real.sqrt_mul (by linarith [ht.1] : 0 ≤ t - A)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
  calc
    Real.sqrt (c - t) / (π * Real.sqrt ((t - A) * (t * t - 1))) ≤
        Real.sqrt (c - A) / (π * Real.sqrt ((t - A) * (t * t - 1))) := by
      gcongr
    _ ≤ Real.sqrt (c - A) /
          (π * (Real.sqrt (t - A) * Real.sqrt (c * c - 1))) := by
      have hπ : 0 ≤ π := Real.pi_pos.le
      have hden : 0 < Real.sqrt (t - A) * Real.sqrt (c * c - 1) := by
        apply mul_pos
        · exact Real.sqrt_pos.mpr (by linarith [ht.1])
        · exact Real.sqrt_pos.mpr (by nlinarith [hc1])
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (mul_pos Real.pi_pos hden) (mul_le_mul_of_nonneg_left hprod Real.pi_pos.le)
    _ = Real.sqrt (c - A) / (π * Real.sqrt (c * c - 1) * Real.sqrt (t - A)) := by ring

lemma muDens_le_right {A c t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (ht : t ∈ Set.Ioc (-1 : ℝ) 1) :
    muDens A c t ≤ rightDensityScale A c / Real.sqrt (1 - t * t) := by
  by_cases ht1 : t = 1
  · subst t
    simp [muDens, Q, rightDensityScale]
  have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  rw [muDens_eq_right hAc hc1 ht']
  unfold rightDensityScale
  rw [div_div]
  have hnum : Real.sqrt (t - c) ≤ Real.sqrt (1 - c) :=
    Real.sqrt_le_sqrt (by linarith [ht.2])
  have hprod : Real.sqrt (-1 - A) * Real.sqrt (1 - t * t) ≤
      Real.sqrt ((t - A) * (1 - t * t)) := by
    rw [Real.sqrt_mul (by linarith [ht.1, hc1, hAc] : 0 ≤ t - A)]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by linarith [ht.1])) (Real.sqrt_nonneg _)
  calc
    Real.sqrt (t - c) / (π * Real.sqrt ((t - A) * (1 - t * t))) ≤
        Real.sqrt (1 - c) / (π * Real.sqrt ((t - A) * (1 - t * t))) := by
      gcongr
    _ ≤ Real.sqrt (1 - c) /
          (π * (Real.sqrt (-1 - A) * Real.sqrt (1 - t * t))) := by
      have hden : 0 < Real.sqrt (-1 - A) * Real.sqrt (1 - t * t) := by
        apply mul_pos
        · exact Real.sqrt_pos.mpr (by linarith [hAc, hc1])
        · exact Real.sqrt_pos.mpr (by nlinarith [ht'.1, ht'.2])
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (mul_pos Real.pi_pos hden) (mul_le_mul_of_nonneg_left hprod Real.pi_pos.le)
    _ = Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A) * Real.sqrt (1 - t * t)) := by ring

lemma muDens_nonneg (A c t : ℝ) : 0 ≤ muDens A c t := by
  unfold muDens
  exact div_nonneg (abs_nonneg _) (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))

lemma intervalIntegrable_muDens_left {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : A ≤ x) (hy : y ≤ c) (hxy : x ≤ y) :
    IntervalIntegrable (muDens A c) volume x y := by
  apply intervalIntegrable_of_measurable_of_nonneg_le hxy (measurable_muDens A c)
    ((intervalIntegrable_inv_sqrt_sub hx hxy).const_mul (leftDensityScale A c))
  intro t ht
  have ht' : t ∈ Set.Ioc A c := ⟨hx.trans_lt ht.1, ht.2.trans hy⟩
  exact ⟨muDens_nonneg A c t, by simpa [div_eq_mul_inv] using muDens_le_left hAc hc1 ht'⟩

lemma intervalIntegrable_muDens_right {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : -1 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    IntervalIntegrable (muDens A c) volume x y := by
  apply intervalIntegrable_of_measurable_of_nonneg_le hxy (measurable_muDens A c)
    ((intervalIntegrable_inv_sqrt_one_sub_sq hx hy hxy).const_mul (rightDensityScale A c))
  intro t ht
  have ht' : t ∈ Set.Ioc (-1 : ℝ) 1 := ⟨hx.trans_lt ht.1, ht.2.trans hy⟩
  exact ⟨muDens_nonneg A c t, by simpa [div_eq_mul_inv, pow_two] using muDens_le_right hAc hc1 ht'⟩

/-- Hölder-1/2 mass bound on every left-plate subinterval. -/
lemma integral_muDens_left_le {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : A ≤ x) (hy : y ≤ c) (hxy : x ≤ y) :
    (∫ t in x..y, muDens A c t) ≤
      2 * leftDensityScale A c * Real.sqrt (y - x) := by
  have hmu := intervalIntegrable_muDens_left hAc hc1 hx hy hxy
  have hdom := (intervalIntegrable_inv_sqrt_sub hx hxy).const_mul (leftDensityScale A c)
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo hxy hmu hdom
    (fun t ht => by
      have ht' : t ∈ Set.Ioc A c := ⟨hx.trans_lt ht.1, ht.2.le.trans hy⟩
      simpa [div_eq_mul_inv] using muDens_le_left hAc hc1 ht')
  rw [intervalIntegral.integral_const_mul] at hm
  have hsqrt := integral_inv_sqrt_sub_le hx hxy
  have hmul := mul_le_mul_of_nonneg_left hsqrt (leftDensityScale_nonneg A c)
  calc
    (∫ t in x..y, muDens A c t) ≤
        leftDensityScale A c * ∫ t in x..y, 1 / Real.sqrt (t - A) := hm
    _ ≤ leftDensityScale A c * (2 * Real.sqrt (y - x)) := hmul
    _ = 2 * leftDensityScale A c * Real.sqrt (y - x) := by ring

/-- Hölder-1/2 mass bound on every right-plate subinterval. -/
lemma integral_muDens_right_le {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : -1 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    (∫ t in x..y, muDens A c t) ≤
      4 * rightDensityScale A c * Real.sqrt (y - x) := by
  have hmu := intervalIntegrable_muDens_right hAc hc1 hx hy hxy
  have hdom := (intervalIntegrable_inv_sqrt_one_sub_sq hx hy hxy).const_mul
    (rightDensityScale A c)
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo hxy hmu hdom
    (fun t ht => by
      have ht' : t ∈ Set.Ioc (-1 : ℝ) 1 := ⟨hx.trans_lt ht.1, ht.2.le.trans hy⟩
      simpa [div_eq_mul_inv, pow_two] using muDens_le_right hAc hc1 ht')
  rw [intervalIntegral.integral_const_mul] at hm
  have hsqrt := integral_inv_sqrt_one_sub_sq_le hx hy hxy
  have hmul := mul_le_mul_of_nonneg_left hsqrt (rightDensityScale_nonneg A c)
  calc
    (∫ t in x..y, muDens A c t) ≤
        rightDensityScale A c * ∫ t in x..y, 1 / Real.sqrt (1 - t ^ 2) := hm
    _ ≤ rightDensityScale A c * (4 * Real.sqrt (y - x)) := hmul
    _ = 4 * rightDensityScale A c * Real.sqrt (y - x) := by ring

lemma continuousAt_muDens_left {A c t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (ht : t ∈ Set.Ioo A c) : ContinuousAt (muDens A c) t := by
  have hQ : Q A c t < 0 := Q_neg_on_left_plate hAc hc1 ht.1 ht.2
  have hden : π * Real.sqrt (-Q A c t) ≠ 0 :=
    mul_ne_zero Real.pi_pos.ne' (Real.sqrt_ne_zero'.mpr (by linarith))
  have hQcont : ContinuousAt (fun x : ℝ => Q A c x) t := by
    unfold Q; fun_prop
  change ContinuousAt (fun x : ℝ => |x - c| / (π * Real.sqrt (-Q A c x))) t
  exact (continuousAt_id.sub continuousAt_const).abs.div
    (continuousAt_const.mul hQcont.neg.sqrt) hden

lemma continuousAt_muDens_right {A c t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : ContinuousAt (muDens A c) t := by
  have hQ : Q A c t < 0 := Q_neg_on_right_plate hAc hc1 ht.1 ht.2
  have hden : π * Real.sqrt (-Q A c t) ≠ 0 :=
    mul_ne_zero Real.pi_pos.ne' (Real.sqrt_ne_zero'.mpr (by linarith))
  have hQcont : ContinuousAt (fun x : ℝ => Q A c x) t := by
    unfold Q; fun_prop
  change ContinuousAt (fun x : ℝ => |x - c| / (π * Real.sqrt (-Q A c x))) t
  exact (continuousAt_id.sub continuousAt_const).abs.div
    (continuousAt_const.mul hQcont.neg.sqrt) hden

/-- Unnormalised cumulative mass on the left plate. -/
def leftCdf (A c x : ℝ) : ℝ := ∫ t in A..x, muDens A c t

/-- Unnormalised cumulative mass on the right plate. -/
def rightCdf (A c x : ℝ) : ℝ := ∫ t in (-1 : ℝ)..x, muDens A c t

lemma continuousOn_leftCdf {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    ContinuousOn (leftCdf A c) (Set.Icc A c) := by
  have hInt : IntervalIntegrable (muDens A c) volume A c :=
    intervalIntegrable_muDens_left (x := A) (y := c) hAc hc1 le_rfl le_rfl hAc.le
  have hInt' : IntegrableOn (muDens A c) (Set.uIcc A c) volume := by
    rw [Set.uIcc_of_le hAc.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hAc.le).mp hInt
  unfold leftCdf
  simpa only [Set.uIcc_of_le hAc.le] using
    (intervalIntegral.continuousOn_primitive_interval (a := A) (b := c) hInt')

lemma continuousOn_rightCdf {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    ContinuousOn (rightCdf A c) (Set.Icc (-1 : ℝ) 1) := by
  have hInt : IntervalIntegrable (muDens A c) volume (-1 : ℝ) 1 :=
    intervalIntegrable_muDens_right (x := -1) (y := 1) hAc hc1 le_rfl le_rfl (by norm_num)
  have hInt' : IntegrableOn (muDens A c) (Set.uIcc (-1 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hInt
  unfold rightCdf
  simpa only [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
    (intervalIntegral.continuousOn_primitive_interval (a := -1) (b := 1) hInt')

lemma hasDerivAt_leftCdf {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Ioo A c) : HasDerivAt (leftCdf A c) (muDens A c x) x := by
  unfold leftCdf
  exact
    (intervalIntegral.integral_hasDerivAt_right (a := A) (b := x)
      (intervalIntegrable_muDens_left (x := A) (y := x) hAc hc1 le_rfl hx.2.le hx.1.le)
      (measurable_muDens A c).stronglyMeasurable.stronglyMeasurableAtFilter
      (continuousAt_muDens_left hAc hc1 hx))

lemma hasDerivAt_rightCdf {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : HasDerivAt (rightCdf A c) (muDens A c x) x := by
  unfold rightCdf
  exact
    (intervalIntegral.integral_hasDerivAt_right (a := -1) (b := x)
      (intervalIntegrable_muDens_right (x := -1) (y := x) hAc hc1 le_rfl hx.2.le hx.1.le)
      (measurable_muDens A c).stronglyMeasurable.stronglyMeasurableAtFilter
      (continuousAt_muDens_right hAc hc1 hx))

lemma strictMonoOn_leftCdf {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    StrictMonoOn (leftCdf A c) (Set.Icc A c) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc A c)
    (continuousOn_leftCdf hAc hc1)
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_leftCdf hAc hc1 hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact muDens_pos_left hAc hc1 hx.1 hx.2

lemma strictMonoOn_rightCdf {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    StrictMonoOn (rightCdf A c) (Set.Icc (-1 : ℝ) 1) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (-1 : ℝ) 1)
    (continuousOn_rightCdf hAc hc1)
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_rightCdf hAc hc1 hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact muDens_pos_right hAc hc1 hx.1 hx.2

lemma leftCdf_sub_leftCdf {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Icc A c) (hy : y ∈ Set.Icc A c) (hxy : x ≤ y) :
    leftCdf A c y - leftCdf A c x = ∫ t in x..y, muDens A c t := by
  have hAx : IntervalIntegrable (muDens A c) volume A x :=
    intervalIntegrable_muDens_left (x := A) (y := x) hAc hc1 le_rfl hx.2 hx.1
  have hxy' : IntervalIntegrable (muDens A c) volume x y :=
    intervalIntegrable_muDens_left hAc hc1 hx.1 hy.2 hxy
  have hadd := intervalIntegral.integral_add_adjacent_intervals hAx hxy'
  dsimp [leftCdf]
  linarith

lemma rightCdf_sub_rightCdf {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hxy : x ≤ y) :
    rightCdf A c y - rightCdf A c x = ∫ t in x..y, muDens A c t := by
  have hAx : IntervalIntegrable (muDens A c) volume (-1 : ℝ) x :=
    intervalIntegrable_muDens_right (x := -1) (y := x) hAc hc1 le_rfl hx.2 hx.1
  have hxy' : IntervalIntegrable (muDens A c) volume x y :=
    intervalIntegrable_muDens_right hAc hc1 hx.1 hy.2 hxy
  have hadd := intervalIntegral.integral_add_adjacent_intervals hAx hxy'
  dsimp [rightCdf]
  linarith

lemma abs_leftCdf_sub_le_of_le {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Icc A c) (hy : y ∈ Set.Icc A c) (hxy : x ≤ y) :
    |leftCdf A c x - leftCdf A c y| ≤
      2 * leftDensityScale A c * Real.sqrt |x - y| := by
  have hdiff := leftCdf_sub_leftCdf hAc hc1 hx hy hxy
  have hmass := integral_muDens_left_le hAc hc1 hx.1 hy.2 hxy
  have hnonneg : 0 ≤ ∫ t in x..y, muDens A c t :=
    intervalIntegral.integral_nonneg hxy (fun t _ => muDens_nonneg A c t)
  have habs : |x - y| = y - x := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  rw [show leftCdf A c x - leftCdf A c y = -(leftCdf A c y - leftCdf A c x) by ring,
    hdiff, abs_neg, abs_of_nonneg hnonneg, habs]
  exact hmass

lemma abs_rightCdf_sub_le_of_le {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hxy : x ≤ y) :
    |rightCdf A c x - rightCdf A c y| ≤
      4 * rightDensityScale A c * Real.sqrt |x - y| := by
  have hdiff := rightCdf_sub_rightCdf hAc hc1 hx hy hxy
  have hmass := integral_muDens_right_le hAc hc1 hx.1 hy.2 hxy
  have hnonneg : 0 ≤ ∫ t in x..y, muDens A c t :=
    intervalIntegral.integral_nonneg hxy (fun t _ => muDens_nonneg A c t)
  have habs : |x - y| = y - x := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  rw [show rightCdf A c x - rightCdf A c y = -(rightCdf A c y - rightCdf A c x) by ring,
    hdiff, abs_neg, abs_of_nonneg hnonneg, habs]
  exact hmass

lemma abs_leftCdf_sub_le {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Icc A c) (hy : y ∈ Set.Icc A c) :
    |leftCdf A c x - leftCdf A c y| ≤
      2 * leftDensityScale A c * Real.sqrt |x - y| := by
  rcases le_total x y with hxy | hyx
  · exact abs_leftCdf_sub_le_of_le hAc hc1 hx hy hxy
  · simpa only [abs_sub_comm] using abs_leftCdf_sub_le_of_le hAc hc1 hy hx hyx

lemma abs_rightCdf_sub_le {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |rightCdf A c x - rightCdf A c y| ≤
      4 * rightDensityScale A c * Real.sqrt |x - y| := by
  rcases le_total x y with hxy | hyx
  · exact abs_rightCdf_sub_le_of_le hAc hc1 hx hy hxy
  · simpa only [abs_sub_comm] using abs_rightCdf_sub_le_of_le hAc hc1 hy hx hyx

#print axioms CD005Condenser.muDens_eq_left
#print axioms CD005Condenser.muDens_eq_right
#print axioms CD005Condenser.muDens_le_left
#print axioms CD005Condenser.muDens_le_right
#print axioms CD005Condenser.integral_muDens_left_le
#print axioms CD005Condenser.integral_muDens_right_le

end CD005Condenser
