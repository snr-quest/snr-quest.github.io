import CondenserBasic
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- The antiderivative used for the inverse-square-root endpoint singularity. -/
lemma hasDerivAt_two_sqrt_sub (A x : ℝ) (hx : A < x) :
    HasDerivAt (fun t : ℝ => 2 * Real.sqrt (t - A)) (1 / Real.sqrt (x - A)) x := by
  have h := ((hasDerivAt_id x).sub_const A).sqrt (sub_ne_zero.mpr hx.ne')
  convert h.const_mul (2 : ℝ) using 1
  · dsimp [id]
  · field_simp [Real.sqrt_ne_zero'.mpr (sub_pos.mpr hx)]
    dsimp [id]

lemma continuousOn_two_sqrt_sub (A x y : ℝ) :
    ContinuousOn (fun t : ℝ => 2 * Real.sqrt (t - A)) (Set.Icc x y) := by
  fun_prop

lemma intervalIntegrable_inv_sqrt_sub {A x y : ℝ} (hAx : A ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (t - A)) volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  apply intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun t : ℝ => 2 * Real.sqrt (t - A))
  · exact continuousOn_two_sqrt_sub A x y
  · intro t ht
    exact hasDerivAt_two_sqrt_sub A t (hAx.trans_lt ht.1)
  · intro t ht
    have : 0 < Real.sqrt (t - A) := Real.sqrt_pos.mpr (sub_pos.mpr (hAx.trans_lt ht.1))
    positivity

lemma integral_inv_sqrt_sub {A x y : ℝ} (hAx : A ≤ x) (hxy : x ≤ y) :
    (∫ t in x..y, 1 / Real.sqrt (t - A)) =
      2 * (Real.sqrt (y - A) - Real.sqrt (x - A)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (continuousOn_two_sqrt_sub A x y)
    (fun t ht => hasDerivAt_two_sqrt_sub A t (hAx.trans_lt ht.1))
    (intervalIntegrable_inv_sqrt_sub hAx hxy)]
  ring

/-- The reflected endpoint singularity at `B`. -/
lemma hasDerivAt_neg_two_sqrt_sub (B x : ℝ) (hx : x < B) :
    HasDerivAt (fun t : ℝ => -2 * Real.sqrt (B - t)) (1 / Real.sqrt (B - x)) x := by
  have h := ((hasDerivAt_const x B).sub (hasDerivAt_id x)).sqrt
    (sub_ne_zero.mpr hx.ne')
  convert h.const_mul (-2 : ℝ) using 1
  · dsimp [id]
  · field_simp [Real.sqrt_ne_zero'.mpr (sub_pos.mpr hx)]
    dsimp [id]
    ring_nf

lemma continuousOn_neg_two_sqrt_sub (B x y : ℝ) :
    ContinuousOn (fun t : ℝ => -2 * Real.sqrt (B - t)) (Set.Icc x y) := by
  fun_prop

lemma intervalIntegrable_inv_sqrt_sub_right {B x y : ℝ} (hyB : y ≤ B) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (B - t)) volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  apply intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun t : ℝ => -2 * Real.sqrt (B - t))
  · exact continuousOn_neg_two_sqrt_sub B x y
  · intro t ht
    exact hasDerivAt_neg_two_sqrt_sub B t (ht.2.trans_le hyB)
  · intro t ht
    have : 0 < Real.sqrt (B - t) := Real.sqrt_pos.mpr (sub_pos.mpr (ht.2.trans_le hyB))
    positivity

lemma integral_inv_sqrt_sub_right {B x y : ℝ} (hyB : y ≤ B) (hxy : x ≤ y) :
    (∫ t in x..y, 1 / Real.sqrt (B - t)) =
      2 * (Real.sqrt (B - x) - Real.sqrt (B - y)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (continuousOn_neg_two_sqrt_sub B x y)
    (fun t ht => hasDerivAt_neg_two_sqrt_sub B t (ht.2.trans_le hyB))
    (intervalIntegrable_inv_sqrt_sub_right hyB hxy)]
  ring

/-- Square root is Hölder-1/2 on a ray, with constant one. -/
lemma sqrt_sub_sqrt_le_sqrt_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt b - Real.sqrt a ≤ Real.sqrt (b - a) := by
  have hsum : 0 ≤ Real.sqrt a + Real.sqrt (b - a) := by positivity
  have hsq : b ≤ (Real.sqrt a + Real.sqrt (b - a)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt (sub_nonneg.mpr hab)]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg (b - a),
      Real.mul_self_sqrt ha, Real.mul_self_sqrt (sub_nonneg.mpr hab)]
  have h := (Real.sqrt_le_iff).mpr ⟨hsum, hsq⟩
  linarith

lemma integral_inv_sqrt_sub_le {A x y : ℝ} (hAx : A ≤ x) (hxy : x ≤ y) :
    (∫ t in x..y, 1 / Real.sqrt (t - A)) ≤ 2 * Real.sqrt (y - x) := by
  rw [integral_inv_sqrt_sub hAx hxy]
  have h := sqrt_sub_sqrt_le_sqrt_sub (sub_nonneg.mpr hAx) (sub_le_sub_right hxy A)
  have heq : y - A - (x - A) = y - x := by ring
  rw [heq] at h
  linarith

lemma integral_inv_sqrt_sub_right_le {B x y : ℝ} (hyB : y ≤ B) (hxy : x ≤ y) :
    (∫ t in x..y, 1 / Real.sqrt (B - t)) ≤ 2 * Real.sqrt (y - x) := by
  rw [integral_inv_sqrt_sub_right hyB hxy]
  have h := sqrt_sub_sqrt_le_sqrt_sub (sub_nonneg.mpr hyB) (sub_le_sub_left hxy B)
  have heq : B - x - (B - y) = y - x := by ring
  rw [heq] at h
  linarith

/-- The arcsine kernel is dominated by the sum of its two endpoint kernels. -/
lemma inv_sqrt_one_sub_sq_le_endpoints {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    1 / Real.sqrt (1 - t ^ 2) ≤
      1 / Real.sqrt (1 - t) + 1 / Real.sqrt (1 + t) := by
  by_cases hleft : t = -1
  · subst t; norm_num
  by_cases hright : t = 1
  · subst t; norm_num
  have htleft : -1 < t := lt_of_le_of_ne ht.1 (Ne.symm hleft)
  have htright : t < 1 := lt_of_le_of_ne ht.2 hright
  have hp1 : 0 < 1 - t := sub_pos.mpr htright
  have hp2 : 0 < 1 + t := by linarith
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
  rcases le_total 0 t with ht0 | ht0
  · have hfactor : 1 - t ≤ (1 - t) * (1 + t) := by nlinarith
    have hs := Real.sqrt_le_sqrt hfactor
    have hd := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp1) hs
    exact hd.trans (le_add_of_nonneg_right (by positivity))
  · have hfactor : 1 + t ≤ (1 - t) * (1 + t) := by nlinarith
    have hs := Real.sqrt_le_sqrt hfactor
    have hd := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp2) hs
    exact hd.trans (le_add_of_nonneg_left (by positivity))

lemma intervalIntegrable_inv_sqrt_one_sub_sq {x y : ℝ}
    (hx : -1 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2)) volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  apply intervalIntegral.integrableOn_deriv_of_nonneg (g := Real.arcsin)
  · exact Real.continuous_arcsin.continuousOn
  · intro t ht
    apply Real.hasDerivAt_arcsin <;> linarith [ht.1, ht.2]
  · intro t ht
    positivity

lemma intervalIntegrable_inv_sqrt_one_add {x y : ℝ}
    (hx : -1 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 + t)) volume x y := by
  simpa [sub_neg_eq_add, add_comm] using
    (intervalIntegrable_inv_sqrt_sub (A := -1) (x := x) (y := y) hx hxy)

lemma integral_inv_sqrt_one_add_le {x y : ℝ}
    (hx : -1 ≤ x) (hxy : x ≤ y) :
    (∫ t in x..y, 1 / Real.sqrt (1 + t)) ≤ 2 * Real.sqrt (y - x) := by
  have h := integral_inv_sqrt_sub_le (A := -1) (x := x) (y := y) hx hxy
  simpa [sub_neg_eq_add, add_comm] using h

/-- A uniform Hölder-1/2 bound for every subinterval of `[-1,1]`. -/
lemma integral_inv_sqrt_one_sub_sq_le {x y : ℝ}
    (hx : -1 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    (∫ t in x..y, 1 / Real.sqrt (1 - t ^ 2)) ≤ 4 * Real.sqrt (y - x) := by
  have hleft : IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 - t)) volume x y :=
    intervalIntegrable_inv_sqrt_sub_right (B := 1) (by linarith) hxy
  have hright : IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 + t)) volume x y :=
    intervalIntegrable_inv_sqrt_one_add hx hxy
  have hmid := intervalIntegrable_inv_sqrt_one_sub_sq hx hy hxy
  have hsum := hleft.add hright
  have hmono := intervalIntegral.integral_mono_on hxy hmid hsum
    (fun t ht => inv_sqrt_one_sub_sq_le_endpoints ⟨hx.trans ht.1, ht.2.trans hy⟩)
  have hle1 := integral_inv_sqrt_sub_right_le (B := 1) (x := x) (y := y) (by linarith) hxy
  have hle2 := integral_inv_sqrt_one_add_le hx hxy
  rw [intervalIntegral.integral_add hleft hright] at hmono
  linarith

#print axioms CD005Condenser.integral_inv_sqrt_sub
#print axioms CD005Condenser.integral_inv_sqrt_sub_right
#print axioms CD005Condenser.integral_inv_sqrt_one_sub_sq_le

end CD005Condenser
