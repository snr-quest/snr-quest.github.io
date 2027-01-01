import ContourFixed
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

/-- Large-radius threshold for the asymptotic Cauchy-kernel bound. -/
def Rbig (A c z : ℝ) : ℝ := 4 * (|A| + |c| + |z| + 1)

lemma Rbig_ge_four (A c z : ℝ) : 4 ≤ Rbig A c z := by
  dsimp [Rbig]
  have h1 := abs_nonneg A
  have h2 := abs_nonneg c
  have h3 := abs_nonneg z
  nlinarith

lemma abs_le_quarter_of_Rbig_le {A c z T : ℝ} (hT : Rbig A c z ≤ T) :
    |A| ≤ T / 4 ∧ |c| ≤ T / 4 ∧ |z| ≤ T / 4 ∧ (1 : ℝ) ≤ T / 4 := by
  dsimp [Rbig] at hT
  have hA := abs_nonneg A
  have hc := abs_nonneg c
  have hz := abs_nonneg z
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma norm_sub_root_ge_half {w : ℂ} {r T : ℝ}
    (hT : 0 < T) (hwT : T ≤ ‖w‖) (hr : |r| ≤ T / 4) :
    T / 2 ≤ ‖w - (r : ℂ)‖ := by
  have hrnorm : ‖(r : ℂ)‖ = |r| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h := norm_sub_norm_le w (r : ℂ)
  rw [hrnorm] at h
  linarith

lemma norm_Y_ge_large {A c : ℝ} {T : ℝ} {w : ℂ}
    (hT : 0 < T) (hwT : T ≤ ‖w‖)
    (hA : |A| ≤ T / 4) (hc : |c| ≤ T / 4)
    (h1 : (1 : ℝ) ≤ T / 4) (hm1 : (1 : ℝ) ≤ T / 4) :
    (T / 2) ^ 2 ≤ ‖Y A c w‖ := by
  have hA' : T / 2 ≤ ‖w - (A : ℂ)‖ := norm_sub_root_ge_half hT hwT hA
  have hc' : T / 2 ≤ ‖w - (c : ℂ)‖ := norm_sub_root_ge_half hT hwT hc
  have h1' : T / 2 ≤ ‖w - (1 : ℂ)‖ := by
    have hpos : (0 : ℝ) ≤ 1 := by norm_num
    have h1le : |(1 : ℝ)| ≤ T / 4 := by simpa using h1
    exact norm_sub_root_ge_half hT hwT h1le
  have hm1' : T / 2 ≤ ‖w - (-1 : ℂ)‖ := by
    have hm1le : |(-1 : ℝ)| ≤ T / 4 := by simpa using hm1
    exact norm_sub_root_ge_half hT hwT hm1le
  have hYA : Real.sqrt (T / 2) ≤ ‖Complex.sqrt (w - (A : ℂ))‖ := by
    rw [norm_sqrt]
    exact Real.sqrt_le_sqrt hA'
  have hYc : Real.sqrt (T / 2) ≤ ‖Complex.sqrt (w - (c : ℂ))‖ := by
    rw [norm_sqrt]
    exact Real.sqrt_le_sqrt hc'
  have hY1 : Real.sqrt (T / 2) ≤ ‖Complex.sqrt (w - (1 : ℂ))‖ := by
    rw [norm_sqrt]
    exact Real.sqrt_le_sqrt h1'
  have hYm1 : Real.sqrt (T / 2) ≤ ‖Complex.sqrt (w - (-1 : ℂ))‖ := by
    rw [norm_sqrt]
    exact Real.sqrt_le_sqrt hm1'
  have hnonneg : 0 ≤ Real.sqrt (T / 2) := Real.sqrt_nonneg _
  have hprod : Real.sqrt (T / 2) * Real.sqrt (T / 2) *
      Real.sqrt (T / 2) * Real.sqrt (T / 2) ≤
      ‖Complex.sqrt (w - (A : ℂ))‖ * ‖Complex.sqrt (w - (c : ℂ))‖ *
        ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ := by
    gcongr
  have hYnorm : ‖Y A c w‖ =
      ‖Complex.sqrt (w - (A : ℂ))‖ * ‖Complex.sqrt (w - (c : ℂ))‖ *
        ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ := by
    dsimp [Y]
    rw [norm_mul, norm_mul, norm_mul]
  have hsqrt_sq : Real.sqrt (T / 2) * Real.sqrt (T / 2) *
      Real.sqrt (T / 2) * Real.sqrt (T / 2) = (T / 2) ^ 2 := by
    have hsq : Real.sqrt (T / 2) ^ 2 = T / 2 := Real.sq_sqrt (by linarith)
    nlinarith [hsq]
  rw [hYnorm, ← hsqrt_sq]
  exact hprod

lemma norm_contourFun_le_large {A c z T : ℝ} {w : ℂ}
    (hT : Rbig A c z ≤ T) (hwre : |w.re| ≤ T) (hwim : |w.im| ≤ T)
    (hwT : T ≤ ‖w‖) :
    ‖contourFun A c z w‖ ≤ 24 / T ^ 2 := by
  have hT4 := Rbig_ge_four A c z
  have hTpos : 0 < T := by linarith
  have hquarter := abs_le_quarter_of_Rbig_le hT
  have hAq : |A| ≤ T / 4 := hquarter.1
  have hcq : |c| ≤ T / 4 := hquarter.2.1
  have hzq : |z| ≤ T / 4 := hquarter.2.2.1
  have h1q : (1 : ℝ) ≤ T / 4 := hquarter.2.2.2
  -- numerator and Y lower bounds
  have hw_norm_le : ‖w‖ ≤ 2 * T := by
    have := Complex.norm_le_abs_re_add_abs_im w
    linarith
  have hwc_le : ‖w - (c : ℂ)‖ ≤ 3 * T := by
    have hsub := norm_sub_le w (c : ℂ)
    have hcn : ‖(c : ℂ)‖ = |c| := by rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hYlow : (T / 2) ^ 2 ≤ ‖Y A c w‖ := by
    have hm1q : |(-1 : ℝ)| ≤ T / 4 := by simpa using h1q
    exact norm_Y_ge_large hTpos hwT hAq hcq h1q hm1q
  have hYpos : 0 < (T / 2) ^ 2 := by positivity
  have hYpos' : 0 < ‖Y A c w‖ := lt_of_lt_of_le hYpos hYlow
  have hF_le : ‖Fcomp A c w‖ ≤ 12 / T := by
    have h1 : ‖Fcomp A c w‖ = ‖w - (c : ℂ)‖ / ‖Y A c w‖ := by
      dsimp [Fcomp]
      rw [norm_div]
    rw [h1]
    have hratio : ‖w - (c : ℂ)‖ / ‖Y A c w‖ ≤ (3 * T) / ((T / 2) ^ 2) := by
      apply div_le_div₀ (by positivity) hwc_le hYpos hYlow
    have hratio2 : (3 * T) / ((T / 2) ^ 2) = 12 / T := by
      field_simp [hTpos.ne']
      ring
    linarith
  have hwz_ge : T / 2 ≤ ‖w - (z : ℂ)‖ := by
    have hzle : |z| ≤ T / 4 := hzq
    have hzn : ‖(z : ℂ)‖ = |z| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have h := norm_sub_norm_le w (z : ℂ)
    rw [hzn] at h
    linarith
  have hwz_pos : 0 < ‖w - (z : ℂ)‖ := by linarith
  have hfun : ‖contourFun A c z w‖ = ‖Fcomp A c w‖ / ‖w - (z : ℂ)‖ := by
    dsimp [contourFun]
    rw [norm_div]
  rw [hfun]
  have hratio : ‖Fcomp A c w‖ / ‖w - (z : ℂ)‖ ≤ (12 / T) / (T / 2) := by
    apply div_le_div₀ (by positivity) hF_le (by linarith) hwz_ge
  have hratio2 : (12 / T) / (T / 2) = 24 / T ^ 2 := by
    field_simp [hTpos.ne']
    ring
  linarith

end CD005Cauchy

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma horizontal_integral_boundary_le {A c z T y : ℝ} (hT : Rbig A c z ≤ T)
    (hy : |y| = T) :
    ‖∫ x in (-T)..T, contourFun A c z ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 48 / T := by
  have hTpos : 0 < T := by linarith [Rbig_ge_four A c z]
  have hmain : ∀ x ∈ Set.uIoc (-T) T,
      ‖contourFun A c z ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 24 / T ^ 2 := by
    intro x hx
    have hxI : x ∈ Set.uIcc (-T) T := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hxI
    have hxabs : |x| ≤ T := abs_le.mpr ⟨hxI.1, hxI.2⟩
    have hre : |((x : ℂ) + (y : ℂ) * Complex.I).re| ≤ T := by
      simpa [Complex.add_re, Complex.mul_re] using hxabs
    have him : |((x : ℂ) + (y : ℂ) * Complex.I).im| ≤ T := by
      have : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
        simp [Complex.add_im, Complex.mul_im]
      rw [this, hy]
    have hnorm : T ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
      have h := Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
      have him' : |((x : ℂ) + (y : ℂ) * Complex.I).im| = T := by
        have : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
          simp [Complex.add_im, Complex.mul_im]
        rw [this, hy]
      linarith
    exact norm_contourFun_le_large hT hre him hnorm
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x : ℝ =>
    contourFun A c z ((x : ℂ) + (y : ℂ) * Complex.I)) (a := -T) (b := T)
    (C := 24 / T ^ 2) hmain
  have hval : (24 / T ^ 2) * |T - (-T)| = 48 / T := by
    have harg : T - (-T) = 2 * T := by ring
    rw [harg, abs_of_nonneg (by linarith)]
    field_simp [hTpos.ne']
    ring
  rw [hval] at hint
  exact hint

lemma vertical_integral_boundary_le {A c z T x : ℝ} (hT : Rbig A c z ≤ T)
    (hx : |x| = T) :
    ‖∫ y in (-T)..T, contourFun A c z ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 48 / T := by
  have hTpos : 0 < T := by linarith [Rbig_ge_four A c z]
  have hmain : ∀ y ∈ Set.uIoc (-T) T,
      ‖contourFun A c z ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 24 / T ^ 2 := by
    intro y hy
    have hyI : y ∈ Set.uIcc (-T) T := Set.uIoc_subset_uIcc hy
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hyI
    have hyabs : |y| ≤ T := abs_le.mpr ⟨hyI.1, hyI.2⟩
    have hre : |((x : ℂ) + (y : ℂ) * Complex.I).re| ≤ T := by
      have : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by
        simp [Complex.add_re, Complex.mul_re]
      rw [this, hx]
    have him : |((x : ℂ) + (y : ℂ) * Complex.I).im| ≤ T := by
      have : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
        simp [Complex.add_im, Complex.mul_im]
      rw [this]; exact hyabs
    have hnorm : T ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
      have h := Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
      have hre' : |((x : ℂ) + (y : ℂ) * Complex.I).re| = T := by
        have : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by
          simp [Complex.add_re, Complex.mul_re]
        rw [this, hx]
      linarith
    exact norm_contourFun_le_large hT hre him hnorm
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y : ℝ =>
    contourFun A c z ((x : ℂ) + (y : ℂ) * Complex.I)) (a := -T) (b := T)
    (C := 24 / T ^ 2) hmain
  have hval : (24 / T ^ 2) * |T - (-T)| = 48 / T := by
    have harg : T - (-T) = 2 * T := by ring
    rw [harg, abs_of_nonneg (by linarith)]
    field_simp [hTpos.ne']
    ring
  rw [hval] at hint
  exact hint

lemma norm_rectB_outer_le {A c z T : ℝ} (hT : Rbig A c z ≤ T) :
    ‖rectB (contourFun A c z) (-T) T (-T) T‖ ≤ 192 / T := by
  have hTpos : 0 < T := by linarith [Rbig_ge_four A c z]
  have hb := horizontal_integral_boundary_le (A := A) (c := c) (z := z) (T := T)
    (y := -T) hT (by rw [abs_neg, abs_of_nonneg (by linarith)])
  have ht := horizontal_integral_boundary_le (A := A) (c := c) (z := z) (T := T)
    (y := T) hT (abs_of_nonneg (by linarith))
  have hl := vertical_integral_boundary_le (A := A) (c := c) (z := z) (T := T)
    (x := -T) hT (by rw [abs_neg, abs_of_nonneg (by linarith)])
  have hr := vertical_integral_boundary_le (A := A) (c := c) (z := z) (T := T)
    (x := T) hT (abs_of_nonneg (by linarith))
  unfold rectB
  set Aint : ℂ := ∫ x in (-T)..T, contourFun A c z ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
  set Bint : ℂ := ∫ x in (-T)..T, contourFun A c z ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
  set Cint : ℂ := ∫ y in (-T)..T, contourFun A c z ((T : ℂ) + (y : ℂ) * Complex.I)
  set Dint : ℂ := ∫ y in (-T)..T, contourFun A c z (((-T : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have hA : ‖Aint‖ ≤ 48 / T := by simpa [Aint] using hb
  have hB : ‖Bint‖ ≤ 48 / T := by simpa [Bint] using ht
  have hC : ‖Cint‖ ≤ 48 / T := by simpa [Cint] using hr
  have hD : ‖Dint‖ ≤ 48 / T := by simpa [Dint] using hl
  have hIC : ‖Complex.I • Cint‖ = ‖Cint‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  have hID : ‖Complex.I • Dint‖ = ‖Dint‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  have htri1 : ‖(Aint - Bint) + Complex.I • Cint‖ ≤ ‖Aint‖ + ‖Bint‖ + ‖Cint‖ := by
    have h1 := norm_add_le (Aint - Bint) (Complex.I • Cint)
    have h2 := norm_sub_le Aint Bint
    rw [hIC] at h1
    linarith
  have htri2 : ‖((Aint - Bint) + Complex.I • Cint) - Complex.I • Dint‖ ≤
      ‖Aint‖ + ‖Bint‖ + ‖Cint‖ + ‖Dint‖ := by
    have h1 := norm_sub_le ((Aint - Bint) + Complex.I • Cint) (Complex.I • Dint)
    rw [hID] at h1
    linarith
  have hsum0 : ‖Aint‖ + ‖Bint‖ + ‖Cint‖ + ‖Dint‖ ≤ 4 * (48 / T) := by linarith
  have h4 : 4 * (48 / T) = 192 / T := by
    field_simp [hTpos.ne']
    ring
  have hsum : ‖Aint‖ + ‖Bint‖ + ‖Cint‖ + ‖Dint‖ ≤ 192 / T := by linarith
  have hgoal : ‖((Aint - Bint) + Complex.I • Cint) - Complex.I • Dint‖ ≤ 192 / T :=
    le_trans htri2 hsum
  simpa [Aint, Bint, Cint, Dint] using hgoal

/-- The large square boundary integral tends to zero as the square grows. -/
theorem tendsto_rectB_outer_zero (A c z : ℝ) :
    Tendsto (fun T : ℝ => rectB (contourFun A c z) (-T) T (-T) T)
      atTop (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [Filter.eventually_ge_atTop (Rbig A c z)] with T hT
    exact norm_rectB_outer_le hT
  · have hdiv : Tendsto (fun T : ℝ => (192 : ℝ) / T) atTop (𝓝 0) :=
      Filter.Tendsto.div_atTop (f := fun _ : ℝ => (192 : ℝ)) tendsto_const_nhds
        (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop)
    simpa using hdiv

end CD005Cauchy
