import HoleMainLimit
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

def Mleft (A c z : ℝ) : ℝ := 2 * CL A c z / Real.sqrt (c - A)

def Mright (A c z : ℝ) : ℝ := 2 * CR A c z / Real.sqrt 2

lemma CL_pos' {A c z : ℝ} (hAc : A < c) (hc1 : c < -1) (hzc : c < z) :
    0 < CL A c z := by
  dsimp [CL]
  exact div_pos (by linarith) (mul_pos (by linarith) (KL_pos hc1))

lemma CR_pos' {A c z : ℝ} (hAc : A < c) (hc1 : c < -1) (hz1 : 1 < |z|) :
    0 < CR A c z := by
  dsimp [CR]
  exact div_pos (by linarith [lt_trans hAc hc1]) (mul_pos (by linarith) (KR_pos hAc hc1))

lemma plate_bound_left {A c z : ℝ} (hAc : A < c) (hc1 : c < -1) (hzc : c < z) :
    ∀ x ∈ Set.Ioo A c, ∀ n ∈ Set.Ioo (0 : ℝ) 1,
      ‖contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I) -
          contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)‖ ≤
        Mleft A c z * ((Real.sqrt (x - A))⁻¹ + (Real.sqrt (c - x))⁻¹) := by
  intro x hx n hn
  have hxA : A < x := hx.1
  have hxc : x < c := hx.2
  have hnm1 : |(-n : ℝ)| ≤ 1 := by
    rw [abs_neg]
    rw [abs_of_pos (by linarith [hn.1])]
    linarith [hn.2]
  have hnp1 : |n| ≤ 1 := by
    rw [abs_of_pos (by linarith [hn.1])]
    linarith [hn.2]
  have hminus : ‖contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I)‖ ≤
      CL A c z / (Real.sqrt (x - A) * Real.sqrt (c - x)) := by
    have h := norm_contourFun_left_plate_le (A := A) (c := c) (z := z) (y := -n)
      (x := x) hAc hc1 hzc hnm1 hxA hxc
    simpa [Complex.ofReal_neg, sub_eq_add_neg] using h
  have hplus : ‖contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)‖ ≤
      CL A c z / (Real.sqrt (x - A) * Real.sqrt (c - x)) :=
    norm_contourFun_left_plate_le (A := A) (c := c) (z := z) (y := n)
      (x := x) hAc hc1 hzc hnp1 hxA hxc
  have hCLpos := CL_pos' hAc hc1 hzc
  have hApos : 0 < x - A := sub_pos.mpr hxA
  have hBpos : 0 < c - x := sub_pos.mpr hxc
  have hsum : (x - A) + (c - x) = c - A := by ring
  have hinv : (Real.sqrt (x - A) * Real.sqrt (c - x))⁻¹ ≤
      (Real.sqrt (c - A))⁻¹ * ((Real.sqrt (x - A))⁻¹ + (Real.sqrt (c - x))⁻¹) := by
    have h := inv_sqrt_mul_le_inv_sqrt_mul_sum hApos hBpos
    rwa [hsum] at h
  calc
    ‖contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I) -
        contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)‖
        ≤ ‖contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I)‖ +
            ‖contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)‖ := norm_sub_le _ _
    _ ≤ 2 * (CL A c z / (Real.sqrt (x - A) * Real.sqrt (c - x))) := by linarith
    _ = (2 * CL A c z) * (Real.sqrt (x - A) * Real.sqrt (c - x))⁻¹ := by
      rw [div_eq_mul_inv, mul_assoc]
    _ ≤ (2 * CL A c z) * ((Real.sqrt (c - A))⁻¹ *
          ((Real.sqrt (x - A))⁻¹ + (Real.sqrt (c - x))⁻¹)) := by
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = Mleft A c z * ((Real.sqrt (x - A))⁻¹ + (Real.sqrt (c - x))⁻¹) := by
      dsimp [Mleft]
      rw [div_eq_mul_inv]
      ring

lemma plate_bound_right {A c z : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hzout : z < -1 ∨ 1 < z) :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ n ∈ Set.Ioo (0 : ℝ) 1,
      ‖contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I) -
          contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)‖ ≤
        Mright A c z * ((Real.sqrt (x + 1))⁻¹ + (Real.sqrt (1 - x))⁻¹) := by
  have hzabs : 1 < |z| := by
    rcases hzout with h | h
    · have : |z| = -z := abs_of_neg (by linarith)
      linarith
    · have : |z| = z := abs_of_pos (by linarith)
      linarith
  intro x hx n hn
  have hx1 : -1 < x := hx.1
  have hx2 : x < 1 := hx.2
  have hnm1 : |(-n : ℝ)| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by linarith [hn.1])]
    linarith [hn.2]
  have hnp1 : |n| ≤ 1 := by
    rw [abs_of_pos (by linarith [hn.1])]
    linarith [hn.2]
  have hminus : ‖contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I)‖ ≤
      CR A c z / (Real.sqrt (x + 1) * Real.sqrt (1 - x)) := by
    have h := norm_contourFun_right_plate_le (A := A) (c := c) (z := z) (y := -n)
      (x := x) hAc hc1 hzabs hnm1 hx1 hx2
    simpa [Complex.ofReal_neg, sub_eq_add_neg] using h
  have hplus : ‖contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)‖ ≤
      CR A c z / (Real.sqrt (x + 1) * Real.sqrt (1 - x)) :=
    norm_contourFun_right_plate_le (A := A) (c := c) (z := z) (y := n)
      (x := x) hAc hc1 hzabs hnp1 hx1 hx2
  have hCRpos := CR_pos' hAc hc1 hzabs
  have hApos : 0 < x + 1 := by linarith
  have hBpos : 0 < 1 - x := by linarith
  have hsum : (x + 1) + (1 - x) = 2 := by ring
  have hinv : (Real.sqrt (x + 1) * Real.sqrt (1 - x))⁻¹ ≤
      (Real.sqrt 2)⁻¹ * ((Real.sqrt (x + 1))⁻¹ + (Real.sqrt (1 - x))⁻¹) := by
    have h := inv_sqrt_mul_le_inv_sqrt_mul_sum hApos hBpos
    rwa [hsum] at h
  calc
    ‖contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I) -
        contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)‖
        ≤ ‖contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I)‖ +
            ‖contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)‖ := norm_sub_le _ _
    _ ≤ 2 * (CR A c z / (Real.sqrt (x + 1) * Real.sqrt (1 - x))) := by linarith
    _ = (2 * CR A c z) * (Real.sqrt (x + 1) * Real.sqrt (1 - x))⁻¹ := by
      rw [div_eq_mul_inv, mul_assoc]
    _ ≤ (2 * CR A c z) * ((Real.sqrt 2)⁻¹ *
          ((Real.sqrt (x + 1))⁻¹ + (Real.sqrt (1 - x))⁻¹)) := by
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = Mright A c z * ((Real.sqrt (x + 1))⁻¹ + (Real.sqrt (1 - x))⁻¹) := by
      dsimp [Mright]
      rw [div_eq_mul_inv]
      ring

end CD005Cauchy
