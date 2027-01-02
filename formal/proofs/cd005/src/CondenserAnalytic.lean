import CauchyCore
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma hasDerivAt_complex_sqrt' {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt z)) z := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp [Complex.mem_slitPlane_iff] at hz
  have hsne : Complex.sqrt z ≠ 0 := sqrt_ne_zero' hz0
  have hd := Complex.hasStrictDerivAt_cpow_const (x := z) (c := (2⁻¹ : ℂ)) hz
  have hval : (2⁻¹ : ℂ) * z ^ ((2⁻¹ : ℂ) - 1) = 1 / (2 * Complex.sqrt z) := by
    have hpow : z ^ ((2⁻¹ : ℂ) - 1) = (Complex.sqrt z)⁻¹ := by
      have h1 : z ^ ((2⁻¹ : ℂ) - 1) * Complex.sqrt z = 1 := by
        dsimp [Complex.sqrt]
        rw [← Complex.cpow_add _ _ hz0]
        norm_num
      calc
        z ^ ((2⁻¹ : ℂ) - 1) = (z ^ ((2⁻¹ : ℂ) - 1) * Complex.sqrt z) /
            Complex.sqrt z := by field_simp [hsne]
        _ = 1 / Complex.sqrt z := by rw [h1]
        _ = (Complex.sqrt z)⁻¹ := by rw [one_div]
    rw [hpow]
    have hhalf : (2⁻¹ : ℂ) = 1 / 2 := by norm_num
    rw [hhalf]
    field_simp [hsne]
  rw [← hval]
  exact hd.hasDerivAt

lemma differentiableAt_complex_sqrt' {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ Complex.sqrt z :=
  (hasDerivAt_complex_sqrt' hz).differentiableAt

lemma differentiableAt_sqrt_sub (r : ℝ) {w : ℂ}
    (h : w - (r : ℂ) ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun v : ℂ => Complex.sqrt (v - (r : ℂ))) w :=
  (differentiableAt_complex_sqrt' h).comp w (differentiableAt_id.sub_const (r : ℂ))

lemma differentiableAt_sqrt_mul (r s : ℝ) {w : ℂ}
    (h : (w - (r : ℂ)) * (w - (s : ℂ)) ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun v : ℂ => Complex.sqrt ((v - (r : ℂ)) * (v - (s : ℂ)))) w :=
  (differentiableAt_complex_sqrt' h).comp w
    ((differentiableAt_id.sub_const (r : ℂ)).mul (differentiableAt_id.sub_const (s : ℂ)))

lemma im_sub_real_ne {z : ℂ} {r : ℝ} (hz : z.im ≠ 0) :
    (z - (r : ℂ)).im ≠ 0 := by
  simpa using hz

lemma differentiableAt_Y_of_im_ne {A c : ℝ} {w : ℂ} (hw : w.im ≠ 0) :
    DifferentiableAt ℂ (Y A c) w := by
  have hA : w - (A : ℂ) ∈ Complex.slitPlane := Or.inr (im_sub_real_ne hw)
  have hc : w - (c : ℂ) ∈ Complex.slitPlane := Or.inr (im_sub_real_ne hw)
  have h1 : w - (1 : ℂ) ∈ Complex.slitPlane := Or.inr (im_sub_real_ne hw)
  have hm1 : w - (-1 : ℂ) ∈ Complex.slitPlane := Or.inr (im_sub_real_ne hw)
  have dA := differentiableAt_sqrt_sub A hA
  have dc := differentiableAt_sqrt_sub c hc
  have d1 := differentiableAt_sqrt_sub 1 h1
  have dm1 := differentiableAt_sqrt_sub (-1) hm1
  exact ((dA.mul dc).mul d1).mul dm1

lemma differentiableAt_sqrt_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.sqrt z :=
  differentiableAt_complex_sqrt' (Or.inl hz)

lemma differentiableAt_Y_right {A c : ℝ} {w : ℂ} (hAc : A < c) (hc1 : c < -1)
    (hw : 1 < w.re) : DifferentiableAt ℂ (Y A c) w := by
  have hA : 0 < (w - (A : ℂ)).re := by simp; linarith
  have hc : 0 < (w - (c : ℂ)).re := by simp; linarith
  have h1 : 0 < (w - (1 : ℂ)).re := by simp; linarith
  have hm1 : 0 < (w - (-1 : ℂ)).re := by simp; linarith
  have dA := differentiableAt_sqrt_sub A (Or.inl hA)
  have dc := differentiableAt_sqrt_sub c (Or.inl hc)
  have d1 := differentiableAt_sqrt_sub 1 (Or.inl h1)
  have dm1 := differentiableAt_sqrt_sub (-1) (Or.inl hm1)
  exact ((dA.mul dc).mul d1).mul dm1

lemma differentiableAt_congr_eventually {f g : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableAt ℂ f w) (h : g =ᶠ[𝓝 w] f) : DifferentiableAt ℂ g w :=
  hf.congr_of_eventuallyEq h

/-- `Y` is holomorphic on the open left region `Re w < A < -1`, where the two
pairs of principal square roots combine into square roots of products with
positive real part. -/
lemma differentiableAt_Y_left {A c : ℝ} (hAc : A < c) (hc1 : c < -1) {w : ℂ}
    (hwA : w.re < A) (hprod1 : 0 < ((w - (A : ℂ)) * (w - (c : ℂ))).re)
    (hprod2 : 0 < ((w - (1 : ℂ)) * (w - (-1 : ℂ))).re) :
    DifferentiableAt ℂ (Y A c) w := by
  have hopen1 : ∀ᶠ v : ℂ in 𝓝 w, v.re < A :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hwA
  have hopen2 : ∀ᶠ v : ℂ in 𝓝 w, v.re < -1 := by
    have hA1 : A < -1 := lt_trans hAc hc1
    exact (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (lt_trans hwA hA1)
  have heq : Y A c =ᶠ[𝓝 w] fun v : ℂ =>
      Complex.sqrt ((v - (A : ℂ)) * (v - (c : ℂ))) *
        Complex.sqrt ((v - (1 : ℂ)) * (v - (-1 : ℂ))) := by
    filter_upwards [hopen1, hopen2] with v hvA hv1
    have hAneg : (v - (A : ℂ)).re < 0 := by simpa using sub_neg.mpr hvA
    have hcneg : (v - (c : ℂ)).re < 0 := by
      simp; linarith [lt_trans hAc hc1, hvA]
    have h1neg : (v - (1 : ℂ)).re < 0 := by simp; linarith
    have hm1neg : (v - (-1 : ℂ)).re < 0 := by simp; linarith
    have himA : (v - (A : ℂ)).im = (v - (c : ℂ)).im := by simp
    have him1 : (v - (1 : ℂ)).im = (v - (-1 : ℂ)).im := by simp
    have e1 := sqrt_mul_sqrt_eq_neg_sqrt hAneg hcneg himA
    have e2 := sqrt_mul_sqrt_eq_neg_sqrt h1neg hm1neg him1
    dsimp [Y]
    calc
      Complex.sqrt (v - (A : ℂ)) * Complex.sqrt (v - (c : ℂ)) *
          Complex.sqrt (v - (1 : ℂ)) * Complex.sqrt (v - (-1 : ℂ))
          = (Complex.sqrt (v - (A : ℂ)) * Complex.sqrt (v - (c : ℂ))) *
            (Complex.sqrt (v - (1 : ℂ)) * Complex.sqrt (v - (-1 : ℂ))) := by ring
      _ = (- Complex.sqrt ((v - (A : ℂ)) * (v - (c : ℂ)))) *
            (- Complex.sqrt ((v - (1 : ℂ)) * (v - (-1 : ℂ)))) := by rw [e1, e2]
      _ = Complex.sqrt ((v - (A : ℂ)) * (v - (c : ℂ))) *
            Complex.sqrt ((v - (1 : ℂ)) * (v - (-1 : ℂ))) := by ring
  have dprod1 : DifferentiableAt ℂ (fun v : ℂ =>
      Complex.sqrt ((v - (A : ℂ)) * (v - (c : ℂ)))) w :=
    differentiableAt_sqrt_mul A c (Or.inl hprod1)
  have dprod2 : DifferentiableAt ℂ (fun v : ℂ =>
      Complex.sqrt ((v - (1 : ℂ)) * (v - (-1 : ℂ)))) w :=
    differentiableAt_sqrt_mul 1 (-1) (Or.inl hprod2)
  exact (dprod1.mul dprod2).congr_of_eventuallyEq heq

/-- `Y` is holomorphic on the open gap `c < Re w < -1`. -/
lemma differentiableAt_Y_gap {A c : ℝ} (hAc : A < c) (_hc1 : c < -1) {w : ℂ}
    (hwc : c < w.re) (hw1 : w.re < -1)
    (hprod : 0 < ((w - (1 : ℂ)) * (w - (-1 : ℂ))).re) :
    DifferentiableAt ℂ (Y A c) w := by
  have hopen1 : ∀ᶠ v : ℂ in 𝓝 w, c < v.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hwc
  have hopen2 : ∀ᶠ v : ℂ in 𝓝 w, v.re < -1 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw1
  have heq : Y A c =ᶠ[𝓝 w] fun v : ℂ =>
      - Complex.sqrt ((v - (1 : ℂ)) * (v - (-1 : ℂ))) *
        (Complex.sqrt (v - (A : ℂ)) * Complex.sqrt (v - (c : ℂ))) := by
    filter_upwards [hopen1, hopen2] with v hvc hv1
    have h1neg : (v - (1 : ℂ)).re < 0 := by simp; linarith
    have hm1neg : (v - (-1 : ℂ)).re < 0 := by simp; linarith
    have him1 : (v - (1 : ℂ)).im = (v - (-1 : ℂ)).im := by simp
    have e2 := sqrt_mul_sqrt_eq_neg_sqrt h1neg hm1neg him1
    dsimp [Y]
    calc
      Complex.sqrt (v - (A : ℂ)) * Complex.sqrt (v - (c : ℂ)) *
          Complex.sqrt (v - (1 : ℂ)) * Complex.sqrt (v - (-1 : ℂ))
          = (Complex.sqrt (v - (A : ℂ)) * Complex.sqrt (v - (c : ℂ))) *
            (Complex.sqrt (v - (1 : ℂ)) * Complex.sqrt (v - (-1 : ℂ))) := by ring
      _ = (Complex.sqrt (v - (A : ℂ)) * Complex.sqrt (v - (c : ℂ))) *
            (- Complex.sqrt ((v - (1 : ℂ)) * (v - (-1 : ℂ)))) := by rw [e2]
      _ = - Complex.sqrt ((v - (1 : ℂ)) * (v - (-1 : ℂ))) *
            (Complex.sqrt (v - (A : ℂ)) * Complex.sqrt (v - (c : ℂ))) := by ring
  have hApos : 0 < (w - (A : ℂ)).re := by simp; linarith
  have hcpos : 0 < (w - (c : ℂ)).re := by simp; linarith
  have dA := differentiableAt_sqrt_sub A (Or.inl hApos)
  have dc := differentiableAt_sqrt_sub c (Or.inl hcpos)
  have dprod := differentiableAt_sqrt_mul 1 (-1) (Or.inl hprod)
  exact (dprod.neg.mul (dA.mul dc)).congr_of_eventuallyEq heq

/-! ### Explicit differentiability on the rectangular pieces used in the contour proof -/

lemma product_re_pos_left {A c : ℝ} (hAc : A < c) (hc1 : c < -1) {ε : ℝ} (hε : 0 < ε)
    {w : ℂ} (hx : w.re ≤ A - ε) (hy : |w.im| ≤ ε) :
    0 < ((w - (A : ℂ)) * (w - (c : ℂ))).re ∧
    0 < ((w - (1 : ℂ)) * (w - (-1 : ℂ))).re := by
  have hy2 : w.im ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs w.im, abs_nonneg w.im]
  constructor
  · have hre : ((w - (A : ℂ)) * (w - (c : ℂ))).re =
        (w.re - A) * (w.re - c) - w.im ^ 2 := by
      simp [Complex.mul_re]; ring
    rw [hre]
    have h1 : ε ≤ -(w.re - A) := by linarith
    have h2 : c - A + ε ≤ -(w.re - c) := by linarith
    have hpos1 : 0 < -(w.re - A) := by linarith
    have hpos2 : 0 < -(w.re - c) := by linarith
    have hprod : (c - A + ε) * ε ≤ (w.re - A) * (w.re - c) := by
      have hh : (-(w.re - c)) * (-(w.re - A)) ≥ (c - A + ε) * ε := by
        apply mul_le_mul h2 h1 (le_of_lt hε) (by linarith)
      nlinarith
    have hca : 0 < c - A := by linarith
    nlinarith
  · have hre : ((w - (1 : ℂ)) * (w - (-1 : ℂ))).re =
        (w.re - 1) * (w.re + 1) - w.im ^ 2 := by
      simp [Complex.mul_re]; ring
    rw [hre]
    have hA1 : A < -1 := lt_trans hAc hc1
    have hneg : w.re ≤ A - ε := hx
    have hsq : (A - ε) ^ 2 ≤ w.re ^ 2 := by
      have : w.re ≤ A - ε := hneg
      have hpos : A - ε < 0 := by linarith
      have hnegw : w.re < 0 := by linarith
      nlinarith
    have hre2 : (w.re - 1) * (w.re + 1) = w.re ^ 2 - 1 := by ring
    rw [hre2]
    have hbase : (A - ε) ^ 2 - 1 - ε ^ 2 > 0 := by
      have : (A - ε)^2 - 1 - ε^2 = A^2 - 1 - 2*A*ε := by ring
      rw [this]
      have hA2 : 1 < A ^ 2 := by nlinarith [hA1]
      have hlin : 0 ≤ -2 * A * ε := by nlinarith
      linarith
    linarith

lemma product_re_pos_gap (_A _c : ℝ) {ε : ℝ} (hε : 0 < ε)
    {w : ℂ} (hx2 : w.re ≤ -1 - ε) (hy : |w.im| ≤ ε) :
    0 < ((w - (1 : ℂ)) * (w - (-1 : ℂ))).re := by
  have hy2 : w.im ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs w.im, abs_nonneg w.im]
  have hre : ((w - (1 : ℂ)) * (w - (-1 : ℂ))).re =
      (w.re - 1) * (w.re + 1) - w.im ^ 2 := by
    simp [Complex.mul_re]; ring
  rw [hre]
  have hw1neg : w.re ≤ -1 := by linarith
  have hsq : (1 + ε) ^ 2 ≤ w.re ^ 2 := by
    have hwneg : w.re ≤ -(1 + ε) := by linarith
    nlinarith
  have hre2 : (w.re - 1) * (w.re + 1) = w.re ^ 2 - 1 := by ring
  rw [hre2]
  nlinarith

lemma differentiableAt_Y_left_rect {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hx : w.re ≤ A - ε) (hy : |w.im| ≤ ε) :
    DifferentiableAt ℂ (Y A c) w := by
  have hp := product_re_pos_left hAc hc1 hε hx hy
  have hwA : w.re < A := by linarith
  exact differentiableAt_Y_left hAc hc1 hwA hp.1 hp.2

lemma differentiableAt_Y_gap_rect {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hx1 : c + ε ≤ w.re) (hx2 : w.re ≤ -1 - ε)
    (hy : |w.im| ≤ ε) :
    DifferentiableAt ℂ (Y A c) w := by
  have hp := product_re_pos_gap A c hε hx2 hy
  have hwc : c < w.re := by linarith
  have hw1 : w.re < -1 := by linarith
  exact differentiableAt_Y_gap hAc hc1 hwc hw1 hp

lemma differentiableAt_Y_right_rect {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hx : 1 + ε ≤ w.re) :
    DifferentiableAt ℂ (Y A c) w := by
  exact differentiableAt_Y_right hAc hc1 (by linarith)

end CD005Cauchy
