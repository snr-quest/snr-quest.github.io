import CondenserAnalytic
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma continuous_sq_add (c0 d : ℝ) :
    Continuous (fun x : ℝ => (x - c0) ^ 2 + d ^ 2) := by
  exact ((continuous_id.sub continuous_const).pow 2).add continuous_const

lemma integral_lin_div_sq_add (c0 d a b : ℝ) (hd : d ≠ 0) :
    (∫ x in a..b, (x - c0) / ((x - c0) ^ 2 + d ^ 2)) =
      (1 / 2) * (Real.log ((b - c0) ^ 2 + d ^ 2) -
        Real.log ((a - c0) ^ 2 + d ^ 2)) := by
  have hpos : ∀ x : ℝ, 0 < (x - c0) ^ 2 + d ^ 2 := by
    intro x
    have : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    nlinarith [sq_nonneg (x - c0)]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ =>
      (1 / 2) * Real.log ((y - c0) ^ 2 + d ^ 2))
      ((x - c0) / ((x - c0) ^ 2 + d ^ 2)) x := by
    intro x _
    have hinner : HasDerivAt (fun y : ℝ => (y - c0) ^ 2 + d ^ 2)
        (2 * (x - c0)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y - c0) 1 x := (hasDerivAt_id x).sub_const c0
      have h2 := h1.pow 2
      have h3 := h2.add_const (d ^ 2)
      convert h3 using 1
      norm_num
    have hlog := hinner.log (hpos x).ne'
    have hmul := hlog.const_mul (1 / 2)
    have hv : (1 / 2) * (2 * (x - c0) / ((x - c0) ^ 2 + d ^ 2)) =
        (x - c0) / ((x - c0) ^ 2 + d ^ 2) := by
      field_simp [(hpos x).ne']
    rw [hv] at hmul
    exact hmul
  have hint : IntervalIntegrable (fun x : ℝ =>
      (x - c0) / ((x - c0) ^ 2 + d ^ 2)) volume a b := by
    apply Continuous.intervalIntegrable
    apply Continuous.div
    · exact continuous_id.sub continuous_const
    · exact continuous_sq_add c0 d
    · intro x; exact (hpos x).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma integral_const_div_sq_add (c0 c d a b : ℝ) (hd : d ≠ 0) :
    (∫ x in a..b, c / ((x - c0) ^ 2 + d ^ 2)) =
      (c / d) * (Real.arctan ((b - c0) / d) - Real.arctan ((a - c0) / d)) := by
  have hpos : ∀ x : ℝ, 0 < (x - c0) ^ 2 + d ^ 2 := by
    intro x
    have : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    nlinarith [sq_nonneg (x - c0)]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ =>
      (c / d) * Real.arctan ((y - c0) / d))
      (c / ((x - c0) ^ 2 + d ^ 2)) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ => (y - c0) / d) (1 / d) x := by
      have h1 : HasDerivAt (fun y : ℝ => y - c0) 1 x := (hasDerivAt_id x).sub_const c0
      have h2 := h1.div_const d
      convert h2 using 1
    have hat := hlin.arctan
    have hmul := hat.const_mul (c / d)
    have hv : (c / d) * (1 / (1 + ((x - c0) / d) ^ 2) * (1 / d)) =
        c / ((x - c0) ^ 2 + d ^ 2) := by
      field_simp [hd, (hpos x).ne']
      ring
    rw [hv] at hmul
    exact hmul
  have hint : IntervalIntegrable (fun x : ℝ =>
      c / ((x - c0) ^ 2 + d ^ 2)) volume a b := by
    apply Continuous.intervalIntegrable
    apply Continuous.div continuous_const (continuous_sq_add c0 d)
    intro x; exact (hpos x).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma arctan_div_add_arctan_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.arctan (v / u) + Real.arctan (u / v) = π / 2 := by
  have h : v / u = (u / v)⁻¹ := by field_simp
  rw [h, Real.arctan_inv_of_pos (div_pos hu hv)]
  ring

/-- Horizontal slice integral of the Cauchy kernel `1/(w - z)` for real `z`
and nonzero height `y`. -/
lemma horizontal_kernel_integral (x0 x1 z y : ℝ) (hz : y ≠ 0) :
    (∫ x in x0..x1, ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹) =
      ((1 / 2) * (Real.log ((x1 - z) ^ 2 + y ^ 2) -
        Real.log ((x0 - z) ^ 2 + y ^ 2)) : ℝ) +
      (-(Real.arctan ((x1 - z) / y) -
        Real.arctan ((x0 - z) / y)) : ℝ) * Complex.I := by
  let a := x0 - z
  let b := x1 - z
  have hpos : ∀ x : ℝ, 0 < (x - z) ^ 2 + y ^ 2 := by
    intro x
    have : 0 < y ^ 2 := sq_pos_of_ne_zero hz
    nlinarith [sq_nonneg (x - z)]
  have hcont : Continuous (fun x : ℝ =>
      ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹) := by
    apply Continuous.inv₀ _ _
    · fun_prop
    · intro x
      have hre : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).re = x - z := by simp
      have him : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).im = y := by
        simp [Complex.add_im, Complex.mul_im]
      intro hzero
      have h0 : (x - z) ^ 2 + y ^ 2 = 0 := by
        have hns : (x - z) * (x - z) + y * y = 0 := by
          have h0 := congrArg Complex.normSq hzero
          rw [Complex.normSq_apply, Complex.normSq_apply] at h0
          simp only [hre, him, Complex.zero_re, Complex.zero_im] at h0
          simpa using h0
        nlinarith
      exact (hpos x).ne' h0
  have hint : IntervalIntegrable (fun x : ℝ =>
      ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹) volume x0 x1 :=
    hcont.intervalIntegrable x0 x1
  apply Complex.ext
  · have hre_int : (∫ x in x0..x1,
        ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).re =
        ∫ x in x0..x1, (((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [hre_int]
    have hre_eq : ∀ x : ℝ,
        (((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).re =
          (x - z) / ((x - z) ^ 2 + y ^ 2) := by
      intro x
      rw [Complex.inv_re, Complex.normSq_apply]
      have hre : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).re = x - z := by simp
      have him : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).im = y := by
        simp [Complex.add_im, Complex.mul_im]
      rw [hre, him]
      ring_nf
    simp_rw [hre_eq]
    rw [integral_lin_div_sq_add z y x0 x1 hz]
    simp
  · have him_int : (∫ x in x0..x1,
        ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).im =
        ∫ x in x0..x1, (((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).im := by
      simpa using (Complex.imCLM.intervalIntegral_comp_comm hint).symm
    rw [him_int]
    have him_eq : ∀ x : ℝ,
        (((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).im =
          (-y) / ((x - z) ^ 2 + y ^ 2) := by
      intro x
      rw [Complex.inv_im, Complex.normSq_apply]
      have hre : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).re = x - z := by simp
      have him : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).im = y := by
        simp [Complex.add_im, Complex.mul_im]
      rw [hre, him]
      ring_nf
    simp_rw [him_eq]
    rw [integral_const_div_sq_add z (-y) y x0 x1 hz]
    have hratio : (-y) / y = -1 := by field_simp [hz]
    rw [hratio]
    simp

/-- Vertical slice integral `∫ i/(x + iy - z) dy` of the Cauchy kernel. -/
lemma vertical_kernel_integral (x y0 y1 z : ℝ) (hx : x ≠ z) :
    (∫ y in y0..y1, Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹) =
      ((1 / 2) * (Real.log ((x - z) ^ 2 + y1 ^ 2) -
        Real.log ((x - z) ^ 2 + y0 ^ 2)) : ℝ) +
      (Real.arctan (y1 / (x - z)) - Real.arctan (y0 / (x - z)) : ℝ) * Complex.I := by
  let a := x - z
  have ha : a ≠ 0 := sub_ne_zero.mpr hx
  have hpos : ∀ y : ℝ, 0 < a ^ 2 + y ^ 2 := by
    intro y
    have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg y]
  have hcont : Continuous (fun y : ℝ =>
      Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹) := by
    apply Continuous.mul continuous_const
    apply Continuous.inv₀ _ _
    · fun_prop
    · intro y
      have him : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).im = y := by
        simp [Complex.add_im, Complex.mul_im]
      have hre : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).re = a := by
        simp [a, Complex.add_re, Complex.mul_re]
      intro hzero
      have h0 : a ^ 2 + y ^ 2 = 0 := by
        have hns : a * a + y * y = 0 := by
          have h0 := congrArg Complex.normSq hzero
          rw [Complex.normSq_apply, Complex.normSq_apply] at h0
          simp only [hre, him, Complex.zero_re, Complex.zero_im] at h0
          simpa using h0
        nlinarith
      exact (hpos y).ne' h0
  have hint : IntervalIntegrable (fun y : ℝ =>
      Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹) volume y0 y1 :=
    hcont.intervalIntegrable y0 y1
  apply Complex.ext
  · have hre_int : (∫ y in y0..y1,
        Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).re =
        ∫ y in y0..y1, (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [hre_int]
    have hre_eq : ∀ y : ℝ,
        (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).re =
          y / (a ^ 2 + y ^ 2) := by
      intro y
      rw [Complex.mul_re, Complex.inv_re, Complex.normSq_apply]
      have him : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).im = y := by
        simp [Complex.add_im, Complex.mul_im]
      have hre : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).re = a := by
        simp [a, Complex.add_re, Complex.mul_re]
      rw [hre, him]
      simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul]
      simp [Complex.normSq_apply]
      ring
    simp_rw [hre_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero]
    have h := integral_lin_div_sq_add 0 a y0 y1 ha
    simp only [sub_zero] at h
    simpa [a, add_comm] using h
  · have him_int : (∫ y in y0..y1,
        Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).im =
        ∫ y in y0..y1, (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).im := by
      simpa using (Complex.imCLM.intervalIntegral_comp_comm hint).symm
    rw [him_int]
    have him_eq : ∀ y : ℝ,
        (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹).im =
          a / (a ^ 2 + y ^ 2) := by
      intro y
      rw [Complex.mul_im, Complex.inv_im, Complex.inv_re, Complex.normSq_apply]
      have him : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).im = y := by
        simp [Complex.add_im, Complex.mul_im]
      have hre : ((x : ℂ) + (y : ℂ) * Complex.I - (z : ℂ)).re = a := by
        simp [a, Complex.add_re, Complex.mul_re]
      rw [hre, him]
      simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul]
      ring
    simp_rw [him_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, mul_zero, zero_add, mul_one, add_zero]
    have h := integral_const_div_sq_add 0 a a y0 y1 ha
    simp only [sub_zero] at h
    have hratio : a / a = 1 := div_self ha
    rw [hratio] at h
    simpa [a, add_comm] using h

/-- Boundary integral of `1/(w - z)` over the rectangle with real limits
`x0 < z < x1` and imaginary limits `y0 < 0 < y1` is `2πi`. -/
theorem rect_kernel_integral {x0 x1 z y0 y1 : ℝ}
    (hx0 : x0 < z) (hx1 : z < x1) (hy0 : y0 < 0) (hy1 : 0 < y1) :
    (((∫ x in x0..x1, ((x : ℂ) + (y0 : ℂ) * Complex.I - (z : ℂ))⁻¹) -
        ∫ x in x0..x1, ((x : ℂ) + (y1 : ℂ) * Complex.I - (z : ℂ))⁻¹) +
      Complex.I • ∫ y in y0..y1, ((x1 : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹) -
      Complex.I • ∫ y in y0..y1, ((x0 : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹
      = 2 * π * Complex.I := by
  have hy0ne : y0 ≠ 0 := ne_of_lt hy0
  have hy1ne : y1 ≠ 0 := ne_of_gt hy1
  have hx0ne : x0 ≠ z := ne_of_lt hx0
  have hx1ne : x1 ≠ z := ne_of_gt hx1
  have hv0 : Complex.I • (∫ y in y0..y1, ((x0 : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹) =
      ∫ y in y0..y1, Complex.I * ((x0 : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹ := by
    rw [smul_eq_mul, intervalIntegral.integral_const_mul]
  have hv1 : Complex.I • (∫ y in y0..y1, ((x1 : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹) =
      ∫ y in y0..y1, Complex.I * ((x1 : ℂ) + (y : ℂ) * Complex.I - (z : ℂ))⁻¹ := by
    rw [smul_eq_mul, intervalIntegral.integral_const_mul]
  rw [hv0, hv1, horizontal_kernel_integral x0 x1 z y0 hy0ne,
    horizontal_kernel_integral x0 x1 z y1 hy1ne,
    vertical_kernel_integral x1 y0 y1 z hx1ne,
    vertical_kernel_integral x0 y0 y1 z hx0ne]
  set α : ℝ := z - x0 with hα
  set β : ℝ := x1 - z with hβ
  set h : ℝ := -y0 with hh
  set k : ℝ := y1 with hk
  have hαpos : 0 < α := by dsimp [α]; linarith
  have hβpos : 0 < β := by dsimp [β]; linarith
  have hhpos : 0 < h := by dsimp [h]; linarith
  have hkpos : 0 < k := by dsimp [k]; linarith
  have hx0z : x0 - z = -α := by dsimp [α]; ring
  have hx1z : x1 - z = β := by dsimp [β]
  have hy0' : y0 = -h := by dsimp [h]; ring
  simp only [hx0z, hy0']
  rw [show (2 : ℂ) * π * Complex.I = ((0 : ℝ) : ℂ) + ((2 * π : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      zero_mul]
    ring_nf
  · simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, zero_add,
      mul_one, add_zero]
    have hp1 : Real.arctan (β / h) + Real.arctan (h / β) = π / 2 :=
      arctan_div_add_arctan_div hhpos hβpos
    have hp2 : Real.arctan (α / h) + Real.arctan (h / α) = π / 2 :=
      arctan_div_add_arctan_div hhpos hαpos
    have hp3 : Real.arctan (β / k) + Real.arctan (k / β) = π / 2 :=
      arctan_div_add_arctan_div hkpos hβpos
    have hp4 : Real.arctan (α / k) + Real.arctan (k / α) = π / 2 :=
      arctan_div_add_arctan_div hkpos hαpos
    have hneg1 : Real.arctan (β / (-h)) = - Real.arctan (β / h) := by
      rw [show β / (-h) = -(β / h) by ring, Real.arctan_neg]
    have hneg2 : Real.arctan ((-α) / (-h)) = Real.arctan (α / h) := by congr 1; field_simp
    have hneg3 : Real.arctan (β / k) = Real.arctan (β / k) := rfl
    have hneg4 : Real.arctan ((-α) / k) = - Real.arctan (α / k) := by
      rw [show (-α) / k = -(α / k) by ring, Real.arctan_neg]
    have hneg5 : Real.arctan (k / (-α)) = - Real.arctan (k / α) := by
      rw [show k / (-α) = -(k / α) by ring, Real.arctan_neg]
    have hneg6 : Real.arctan ((-h) / β) = - Real.arctan (h / β) := by
      rw [show (-h) / β = -(h / β) by ring, Real.arctan_neg]
    have hneg7 : Real.arctan ((-h) / (-α)) = Real.arctan (h / α) := by congr 1; field_simp
    rw [hneg1, hneg2, hneg4, hneg5, hneg6, hneg7]
    linarith [hp1, hp2, hp3, hp4]

end CD005Cauchy
