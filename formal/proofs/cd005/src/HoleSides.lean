import RootNear
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

def Cnear (A c z r : ℝ) : ℝ :=
  (|r - c| + 2) / ((Real.sqrt (rmin A c / 2)) ^ 3 * (|r - z| / 2))

lemma norm_sub_c_le_near {w : ℂ} {r c ε : ℝ}
    (hre : |w.re - r| ≤ ε) (him : |w.im| ≤ ε) (hε1 : ε ≤ 1) :
    ‖w - (c : ℂ)‖ ≤ |r - c| + 2 := by
  have h := Complex.norm_le_abs_re_add_abs_im (w - (c : ℂ))
  have hre_eq : (w - (c : ℂ)).re = w.re - c := by simp
  have him_eq : (w - (c : ℂ)).im = w.im := by simp
  rw [hre_eq, him_eq] at h
  have hsplit : |w.re - c| ≤ |w.re - r| + |r - c| := by
    have : w.re - c = (w.re - r) + (r - c) := by ring
    rw [this]
    exact abs_add_le _ _
  have himabs : |w.im| ≤ 1 := le_trans him hε1
  linarith

lemma norm_vertical_side_le {A c z r ε σ : ℝ}
    (hAc : A < c) (hc1 : c < -1)
    (hr : r = A ∨ r = c ∨ r = -1 ∨ r = 1) (hσ : σ = 1 ∨ σ = -1)
    (hεpos : 0 < ε)
    (hεhalf : ε ≤ rmin A c / 2) (hzdist : 2 * ε ≤ |r - z|) :
    ‖∫ y in (-ε)..ε,
        contourFun A c z (((r + σ * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * Cnear A c z r * Real.sqrt ε := by
  have hDpos : 0 < Real.sqrt (rmin A c / 2) :=
    Real.sqrt_pos.mpr (by linarith [rmin_pos hAc hc1])
  have hsεpos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hεpos
  have hCbound : ∀ y ∈ Set.uIoc (-ε) ε,
      ‖contourFun A c z (((r + σ * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        Cnear A c z r * (Real.sqrt ε)⁻¹ := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith : -ε ≤ ε), Set.mem_Ioc] at hy
    obtain ⟨hygt, hyle⟩ := hy
    have hyabs : |y| ≤ ε := abs_le.mpr ⟨by linarith, hyle⟩
    let w : ℂ := ((r + σ * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hwre : w.re = r + σ * ε := by simp [w, Complex.add_re, Complex.mul_re]
    have hwim : w.im = y := by simp [w, Complex.add_im, Complex.mul_im]
    have hre_le : |w.re - r| ≤ ε := by
      rw [hwre]
      have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have : r + σ * ε - r = σ * ε := by ring
      rw [this, abs_mul, hσabs, one_mul, abs_of_pos hεpos]
    have hroot_dist : ε ≤ ‖w - (r : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (w - (r : ℂ))
      have hre_eq : (w - (r : ℂ)).re = w.re - r := by simp
      rw [hre_eq, hwre] at h
      have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hring : r + σ * ε - r = σ * ε := by ring
      rw [hring, abs_mul, hσabs, one_mul, abs_of_pos hεpos] at h
      exact h
    have hε1 : ε ≤ 1 := by
      have := rmin_le_two (A := A) (c := c)
      linarith
    have hnum : ‖w - (c : ℂ)‖ ≤ |r - c| + 2 :=
      norm_sub_c_le_near (r := r) (c := c) (ε := ε) hre_le (by rwa [hwim]) hε1
    have h := norm_contourFun_near_root_le (A := A) (c := c) (z := z) (r := r)
      (ε := ε) (N := |r - c| + 2) (w := w) hAc hc1 hr hεpos hεhalf hre_le hroot_dist hnum hzdist
    simpa [w, Cnear] using h
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ => contourFun A c z (((r + σ * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    (a := -ε) (b := ε) (C := Cnear A c z r * (Real.sqrt ε)⁻¹) hCbound
  have hval : Cnear A c z r * (Real.sqrt ε)⁻¹ * |ε - (-ε)| =
      2 * Cnear A c z r * Real.sqrt ε := by
    have harg : ε - (-ε) = 2 * ε := by ring
    rw [harg, abs_of_pos (by linarith)]
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt (le_of_lt hεpos)
    have hsqrt_inv : (Real.sqrt ε)⁻¹ * (2 * ε) = 2 * Real.sqrt ε := by
      have h2 : 2 * ε = 2 * (Real.sqrt ε * Real.sqrt ε) := by rw [hsq]
      rw [h2]
      field_simp [hsεpos.ne']
    calc
      Cnear A c z r * (Real.sqrt ε)⁻¹ * (2 * ε)
          = Cnear A c z r * ((Real.sqrt ε)⁻¹ * (2 * ε)) := by ring
      _ = Cnear A c z r * (2 * Real.sqrt ε) := by rw [hsqrt_inv]
      _ = 2 * Cnear A c z r * Real.sqrt ε := by ring
  rw [hval] at hint
  exact hint

end CD005Cauchy

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma norm_horizontal_extension_le {A c z r ε σ1 σ2 : ℝ}
    (hAc : A < c) (hc1 : c < -1)
    (hr : r = A ∨ r = c ∨ r = -1 ∨ r = 1)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1)
    (hεpos : 0 < ε) (hεhalf : ε ≤ rmin A c / 2) (hzdist : 2 * ε ≤ |r - z|) :
    ‖∫ x in r..(r + σ1 * ε),
        contourFun A c z ((x : ℂ) + ((σ2 * ε : ℝ) : ℂ) * Complex.I)‖ ≤
      Cnear A c z r * Real.sqrt ε := by
  let x1 : ℝ := r + σ1 * ε
  have hx1_abs : |x1 - r| = ε := by
    dsimp [x1]
    have hσ1abs : |σ1| = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
    have hring : r + σ1 * ε - r = σ1 * ε := by ring
    rw [hring, abs_mul, hσ1abs, one_mul, abs_of_pos hεpos]
  have hσ2abs : |σ2| = 1 := by rcases hσ2 with rfl | rfl <;> norm_num
  have hy_abs : |σ2 * ε| = ε := by
    rw [abs_mul, hσ2abs, one_mul, abs_of_pos hεpos]
  have hε1 : ε ≤ 1 := by
    have := rmin_le_two (A := A) (c := c)
    linarith
  have hCbound : ∀ x ∈ Set.uIoc r (r + σ1 * ε),
      ‖contourFun A c z ((x : ℂ) + ((σ2 * ε : ℝ) : ℂ) * Complex.I)‖ ≤
        Cnear A c z r * (Real.sqrt ε)⁻¹ := by
    intro x hx
    rcases hσ1 with hσ1' | hσ1' <;> subst hσ1'
    · rw [Set.uIoc_of_le (by linarith : r ≤ r + 1 * ε), Set.mem_Ioc] at hx
      obtain ⟨hxgt, hxle⟩ := hx
      have hxabs : |x - r| ≤ ε := by
        rw [abs_of_nonneg (by linarith)]; linarith
      let w : ℂ := (x : ℂ) + ((σ2 * ε : ℝ) : ℂ) * Complex.I
      have hwre : w.re = x := by simp [w]
      have hwim : w.im = σ2 * ε := by simp [w, Complex.add_im, Complex.mul_im]
      have hre_le : |w.re - r| ≤ ε := by rwa [hwre]
      have hroot_dist : ε ≤ ‖w - (r : ℂ)‖ := by
        have h := Complex.abs_im_le_norm (w - (r : ℂ))
        have him_eq : (w - (r : ℂ)).im = σ2 * ε := by simp [hwim]
        rw [him_eq, hy_abs] at h
        exact h
      have hnum : ‖w - (c : ℂ)‖ ≤ |r - c| + 2 :=
        norm_sub_c_le_near hre_le (by rw [hwim]; exact le_of_eq hy_abs) hε1
      have h := norm_contourFun_near_root_le (A := A) (c := c) (z := z) (r := r)
        (ε := ε) (N := |r - c| + 2) (w := w) hAc hc1 hr hεpos hεhalf hre_le hroot_dist hnum hzdist
      simpa [w, Cnear] using h
    · rw [Set.uIoc_of_ge (by linarith : r + -1 * ε ≤ r), Set.mem_Ioc] at hx
      obtain ⟨hxgt, hxle⟩ := hx
      have hxabs : |x - r| ≤ ε := by
        rw [abs_of_nonpos (by linarith)]; linarith
      let w : ℂ := (x : ℂ) + ((σ2 * ε : ℝ) : ℂ) * Complex.I
      have hwre : w.re = x := by simp [w]
      have hwim : w.im = σ2 * ε := by simp [w, Complex.add_im, Complex.mul_im]
      have hre_le : |w.re - r| ≤ ε := by rwa [hwre]
      have hroot_dist : ε ≤ ‖w - (r : ℂ)‖ := by
        have h := Complex.abs_im_le_norm (w - (r : ℂ))
        have him_eq : (w - (r : ℂ)).im = σ2 * ε := by simp [hwim]
        rw [him_eq, hy_abs] at h
        exact h
      have hnum : ‖w - (c : ℂ)‖ ≤ |r - c| + 2 :=
        norm_sub_c_le_near hre_le (by rw [hwim]; exact le_of_eq hy_abs) hε1
      have h := norm_contourFun_near_root_le (A := A) (c := c) (z := z) (r := r)
        (ε := ε) (N := |r - c| + 2) (w := w) hAc hc1 hr hεpos hεhalf hre_le hroot_dist hnum hzdist
      simpa [w, Cnear] using h
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => contourFun A c z ((x : ℂ) + ((σ2 * ε : ℝ) : ℂ) * Complex.I))
    (a := r) (b := r + σ1 * ε) (C := Cnear A c z r * (Real.sqrt ε)⁻¹) hCbound
  have hval : Cnear A c z r * (Real.sqrt ε)⁻¹ * |(r + σ1 * ε) - r| =
      Cnear A c z r * Real.sqrt ε := by
    have harg : (r + σ1 * ε) - r = σ1 * ε := by ring
    rw [harg]
    have hσ1abs : |σ1| = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
    rw [abs_mul, hσ1abs, one_mul, abs_of_pos hεpos]
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt (le_of_lt hεpos)
    have hsne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hεpos).ne'
    have hinv : (Real.sqrt ε)⁻¹ * ε = Real.sqrt ε := by
      have h2 : (Real.sqrt ε)⁻¹ * ε = (Real.sqrt ε)⁻¹ * (Real.sqrt ε * Real.sqrt ε) := by
        rw [hsq]
      rw [h2]
      field_simp [hsne]
    calc
      Cnear A c z r * (Real.sqrt ε)⁻¹ * ε
          = Cnear A c z r * ((Real.sqrt ε)⁻¹ * ε) := by ring
      _ = Cnear A c z r * Real.sqrt ε := by rw [hinv]
  rw [hval] at hint
  exact hint

end CD005Cauchy

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma eventually_small_side {A c r z : ℝ} (hAc : A < c) (hc1 : c < -1) (hr : r ≠ z) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < ε ∧ ε ≤ rmin A c / 2 ∧ 2 * ε ≤ |r - z| := by
  have hDpos : 0 < rmin A c / 2 := by linarith [rmin_pos hAc hc1]
  have hdistpos : 0 < |r - z| / 2 := by
    apply div_pos _ (by norm_num)
    exact abs_pos.mpr (sub_ne_zero.mpr hr)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < rmin A c / 2 from hDpos)),
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < |r - z| / 2 from hdistpos))]
    with ε hεpos hεhalf hεzdist
  have hεpos' : 0 < ε := by simpa using hεpos
  have hεhalf' : ε ≤ rmin A c / 2 := by simpa using hεhalf
  have hεzdist' : ε ≤ |r - z| / 2 := by simpa using hεzdist
  exact ⟨hεpos', hεhalf', by linarith⟩

lemma tendsto_sqrt_nhdsWithin_zero :
    Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hcont := Real.continuous_sqrt.continuousAt (x := (0 : ℝ))
  simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

lemma tendsto_vertical_side_zero {A c z r σ : ℝ}
    (hAc : A < c) (hc1 : c < -1)
    (hr : r = A ∨ r = c ∨ r = -1 ∨ r = 1) (hσ : σ = 1 ∨ σ = -1)
    (hzr : r ≠ z) :
    Tendsto (fun ε : ℝ => ∫ y in (-ε)..ε,
        contourFun A c z (((r + σ * ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [eventually_small_side hAc hc1 hzr] with ε hε
    exact norm_vertical_side_le hAc hc1 hr hσ hε.1 hε.2.1 hε.2.2
  · have hconst : Tendsto (fun ε : ℝ => 2 * Cnear A c z r * Real.sqrt ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * Cnear A c z r * 0)) :=
      tendsto_const_nhds.mul tendsto_sqrt_nhdsWithin_zero
    simpa using hconst

lemma tendsto_horizontal_extension_zero {A c z r σ1 σ2 : ℝ}
    (hAc : A < c) (hc1 : c < -1)
    (hr : r = A ∨ r = c ∨ r = -1 ∨ r = 1)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1)
    (hzr : r ≠ z) :
    Tendsto (fun ε : ℝ => ∫ x in r..(r + σ1 * ε),
        contourFun A c z ((x : ℂ) + ((σ2 * ε : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [eventually_small_side hAc hc1 hzr] with ε hε
    exact norm_horizontal_extension_le hAc hc1 hr hσ1 hσ2 hε.1 hε.2.1 hε.2.2
  · have hconst : Tendsto (fun ε : ℝ => Cnear A c z r * Real.sqrt ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (Cnear A c z r * 0)) :=
      tendsto_const_nhds.mul tendsto_sqrt_nhdsWithin_zero
    simpa using hconst

end CD005Cauchy
