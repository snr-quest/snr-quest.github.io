import BoundaryLimits
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

def KL (c : ℝ) : ℝ := Real.sqrt (1 - c) * Real.sqrt (-1 - c)

def KR (A c : ℝ) : ℝ := Real.sqrt (-1 - A) * Real.sqrt (-1 - c)

def CL (A c z : ℝ) : ℝ := (c - A + 1) / ((z - c) * KL c)

def CR (A c z : ℝ) : ℝ := (2 - c) / ((|z| - 1) * KR A c)

lemma KL_pos {c : ℝ} (hc1 : c < -1) : 0 < KL c := by
  dsimp [KL]
  exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))

lemma KR_pos {A c : ℝ} (hAc : A < c) (hc1 : c < -1) : 0 < KR A c := by
  dsimp [KR]
  have hA1 : A < -1 := lt_trans hAc hc1
  exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))

lemma norm_contourFun_left_plate_le {A c z y x : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hzc : c < z)
    (hy : |y| ≤ 1) (hxA : A < x) (hxc : x < c) :
    ‖contourFun A c z ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      CL A c z / (Real.sqrt (x - A) * Real.sqrt (c - x)) := by
  let w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hwre : w.re = x := by simp [w, Complex.add_re, Complex.mul_re]
  have hwim : w.im = y := by simp [w, Complex.add_im, Complex.mul_im]
  have hA_dist : x - A ≤ ‖w - (A : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (w - (A : ℂ))
    have hre : (w - (A : ℂ)).re = x - A := by simp [hwre]
    rw [hre, abs_of_nonneg (by linarith)] at h
    exact h
  have hc_dist : c - x ≤ ‖w - (c : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (w - (c : ℂ))
    have hre : (w - (c : ℂ)).re = x - c := by simp [hwre]
    rw [hre] at h
    have hneg : x - c < 0 := by linarith
    have habs : |x - c| = c - x := by rw [abs_of_neg hneg]; ring
    rw [habs] at h
    exact h
  have h1_dist : 1 - c ≤ ‖w - (1 : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (w - (1 : ℂ))
    have hre : (w - (1 : ℂ)).re = x - 1 := by simp [hwre]
    rw [hre] at h
    have hneg : x - 1 < 0 := by linarith
    have habs : |x - 1| = 1 - x := by rw [abs_of_neg hneg]; ring
    rw [habs] at h
    linarith
  have hm1_dist : -1 - c ≤ ‖w - (-1 : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (w - (-1 : ℂ))
    have hre : (w - (-1 : ℂ)).re = x + 1 := by simp [hwre]
    rw [hre] at h
    have hneg : x + 1 < 0 := by linarith
    have habs : |x + 1| = -1 - x := by rw [abs_of_neg hneg]; ring
    rw [habs] at h
    linarith
  have hYA : Real.sqrt (x - A) ≤ ‖Complex.sqrt (w - (A : ℂ))‖ := by
    rw [norm_sqrt]; exact Real.sqrt_le_sqrt hA_dist
  have hYc : Real.sqrt (c - x) ≤ ‖Complex.sqrt (w - (c : ℂ))‖ := by
    rw [norm_sqrt]; exact Real.sqrt_le_sqrt hc_dist
  have hY1 : Real.sqrt (1 - c) ≤ ‖Complex.sqrt (w - (1 : ℂ))‖ := by
    rw [norm_sqrt]; exact Real.sqrt_le_sqrt h1_dist
  have hYm1 : Real.sqrt (-1 - c) ≤ ‖Complex.sqrt (w - (-1 : ℂ))‖ := by
    rw [norm_sqrt]; exact Real.sqrt_le_sqrt hm1_dist
  have hprod : Real.sqrt (x - A) * Real.sqrt (c - x) *
      Real.sqrt (1 - c) * Real.sqrt (-1 - c) ≤
      ‖Complex.sqrt (w - (A : ℂ))‖ * ‖Complex.sqrt (w - (c : ℂ))‖ *
        ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ := by
    gcongr
  have hYnorm : ‖Y A c w‖ =
      ‖Complex.sqrt (w - (A : ℂ))‖ * ‖Complex.sqrt (w - (c : ℂ))‖ *
        ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ := by
    dsimp [Y]
    rw [norm_mul, norm_mul, norm_mul]
  have hYlow : KL c * (Real.sqrt (x - A) * Real.sqrt (c - x)) ≤ ‖Y A c w‖ := by
    rw [hYnorm]
    have hrearr : KL c * (Real.sqrt (x - A) * Real.sqrt (c - x)) =
        Real.sqrt (x - A) * Real.sqrt (c - x) *
          Real.sqrt (1 - c) * Real.sqrt (-1 - c) := by
      dsimp [KL]; ring
    rw [hrearr]
    exact hprod
  have hnum : ‖w - (c : ℂ)‖ ≤ c - A + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im (w - (c : ℂ))
    have hre : (w - (c : ℂ)).re = x - c := by simp [hwre]
    have him : (w - (c : ℂ)).im = y := by simp [hwim]
    rw [hre, him] at h
    have hneg : x - c < 0 := by linarith
    have habs : |x - c| = c - x := by rw [abs_of_neg hneg]; ring
    rw [habs] at h
    have hxle : c - x ≤ c - A := by linarith
    linarith [h, hy, hxle]
  have hwz : z - c ≤ ‖w - (z : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (w - (z : ℂ))
    have hre : (w - (z : ℂ)).re = x - z := by simp [hwre]
    rw [hre] at h
    have hneg : x - z < 0 := by linarith
    have habs : |x - z| = z - x := by rw [abs_of_neg hneg]; ring
    rw [habs] at h
    linarith
  have hKLpos : 0 < KL c := KL_pos hc1
  have hsA : 0 < Real.sqrt (x - A) := Real.sqrt_pos.mpr (by linarith)
  have hsc : 0 < Real.sqrt (c - x) := Real.sqrt_pos.mpr (by linarith)
  have hYpos : 0 < ‖Y A c w‖ := lt_of_lt_of_le (by positivity) hYlow
  have hwzpos : 0 < ‖w - (z : ℂ)‖ := lt_of_lt_of_le (by linarith) hwz
  have hden : KL c * (Real.sqrt (x - A) * Real.sqrt (c - x)) * (z - c) ≤
      ‖Y A c w‖ * ‖w - (z : ℂ)‖ := by
    exact mul_le_mul hYlow hwz (by linarith) (by positivity)
  have hfun : ‖contourFun A c z w‖ =
      ‖w - (c : ℂ)‖ / (‖Y A c w‖ * ‖w - (z : ℂ)‖) := by
    dsimp [contourFun, Fcomp, w]
    rw [norm_div, norm_div, div_div]
  have hdpos : 0 < KL c * (Real.sqrt (x - A) * Real.sqrt (c - x)) * (z - c) :=
    mul_pos (by positivity) (by linarith)
  have hbound : ‖w - (c : ℂ)‖ / (‖Y A c w‖ * ‖w - (z : ℂ)‖) ≤
      (c - A + 1) / (KL c * (Real.sqrt (x - A) * Real.sqrt (c - x)) * (z - c)) :=
    div_le_div₀ (by positivity) hnum hdpos hden
  rw [hfun]
  refine le_trans hbound ?_
  have hCL : CL A c z / (Real.sqrt (x - A) * Real.sqrt (c - x)) =
      (c - A + 1) / (KL c * (Real.sqrt (x - A) * Real.sqrt (c - x)) * (z - c)) := by
    dsimp [CL]
    rw [div_div]
    congr 1
    field_simp [hKLpos.ne']
  rw [hCL]

lemma norm_contourFun_right_plate_le {A c z y x : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hzout : 1 < |z|)
    (hy : |y| ≤ 1) (hx1 : -1 < x) (hx2 : x < 1) :
    ‖contourFun A c z ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      CR A c z / (Real.sqrt (x + 1) * Real.sqrt (1 - x)) := by
  let w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hwre : w.re = x := by simp [w, Complex.add_re, Complex.mul_re]
  have hwim : w.im = y := by simp [w, Complex.add_im, Complex.mul_im]
  have hA_dist : -1 - A ≤ ‖w - (A : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (w - (A : ℂ))
    have hre : (w - (A : ℂ)).re = x - A := by simp [hwre]
    rw [hre] at h
    have hpos : 0 < x - A := by linarith [lt_trans hAc hc1]
    have habs : |x - A| = x - A := abs_of_pos hpos
    rw [habs] at h
    linarith
  have hc_dist : -1 - c ≤ ‖w - (c : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (w - (c : ℂ))
    have hre : (w - (c : ℂ)).re = x - c := by simp [hwre]
    rw [hre] at h
    have hpos : 0 < x - c := by linarith
    have habs : |x - c| = x - c := abs_of_pos hpos
    rw [habs] at h
    linarith
  have h1_dist : 1 - x ≤ ‖w - (1 : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (w - (1 : ℂ))
    have hre : (w - (1 : ℂ)).re = x - 1 := by simp [hwre]
    rw [hre] at h
    have hneg : x - 1 < 0 := by linarith
    have habs : |x - 1| = 1 - x := by rw [abs_of_neg hneg]; ring
    rw [habs] at h
    exact h
  have hm1_dist : x + 1 ≤ ‖w - (-1 : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (w - (-1 : ℂ))
    have hre : (w - (-1 : ℂ)).re = x + 1 := by simp [hwre]
    rw [hre, abs_of_nonneg (by linarith)] at h
    exact h
  have hYA : Real.sqrt (-1 - A) ≤ ‖Complex.sqrt (w - (A : ℂ))‖ := by
    rw [norm_sqrt]; exact Real.sqrt_le_sqrt hA_dist
  have hYc : Real.sqrt (-1 - c) ≤ ‖Complex.sqrt (w - (c : ℂ))‖ := by
    rw [norm_sqrt]; exact Real.sqrt_le_sqrt hc_dist
  have hY1 : Real.sqrt (1 - x) ≤ ‖Complex.sqrt (w - (1 : ℂ))‖ := by
    rw [norm_sqrt]; exact Real.sqrt_le_sqrt h1_dist
  have hYm1 : Real.sqrt (x + 1) ≤ ‖Complex.sqrt (w - (-1 : ℂ))‖ := by
    rw [norm_sqrt]; exact Real.sqrt_le_sqrt hm1_dist
  have hprod : Real.sqrt (-1 - A) * Real.sqrt (-1 - c) *
      Real.sqrt (1 - x) * Real.sqrt (x + 1) ≤
      ‖Complex.sqrt (w - (A : ℂ))‖ * ‖Complex.sqrt (w - (c : ℂ))‖ *
        ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ := by
    gcongr
  have hYnorm : ‖Y A c w‖ =
      ‖Complex.sqrt (w - (A : ℂ))‖ * ‖Complex.sqrt (w - (c : ℂ))‖ *
        ‖Complex.sqrt (w - (1 : ℂ))‖ * ‖Complex.sqrt (w - (-1 : ℂ))‖ := by
    dsimp [Y]
    rw [norm_mul, norm_mul, norm_mul]
  have hYlow : KR A c * (Real.sqrt (x + 1) * Real.sqrt (1 - x)) ≤ ‖Y A c w‖ := by
    rw [hYnorm]
    have hrearr : KR A c * (Real.sqrt (x + 1) * Real.sqrt (1 - x)) =
        Real.sqrt (-1 - A) * Real.sqrt (-1 - c) *
          Real.sqrt (1 - x) * Real.sqrt (x + 1) := by
      dsimp [KR]; ring
    rw [hrearr]
    exact hprod
  have hnum : ‖w - (c : ℂ)‖ ≤ 2 - c := by
    have h := Complex.norm_le_abs_re_add_abs_im (w - (c : ℂ))
    have hre : (w - (c : ℂ)).re = x - c := by simp [hwre]
    have him : (w - (c : ℂ)).im = y := by simp [hwim]
    rw [hre, him] at h
    have hpos : 0 < x - c := by linarith
    have habs : |x - c| = x - c := abs_of_pos hpos
    rw [habs] at h
    linarith [h, hy, hx2]
  have hwz : |z| - 1 ≤ ‖w - (z : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (w - (z : ℂ))
    have hre : (w - (z : ℂ)).re = x - z := by simp [hwre]
    rw [hre] at h
    have htri : |z| - |x| ≤ |x - z| := by
      have := abs_sub_abs_le_abs_sub z x
      linarith [abs_sub_comm z x]
    have hxabs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hKRpos : 0 < KR A c := KR_pos hAc hc1
  have hsA : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
  have hsB : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr (by linarith)
  have hdz : 0 < |z| - 1 := by linarith
  have hYpos : 0 < ‖Y A c w‖ := lt_of_lt_of_le (by positivity) hYlow
  have hwzpos : 0 < ‖w - (z : ℂ)‖ := lt_of_lt_of_le hdz hwz
  have hden : KR A c * (Real.sqrt (x + 1) * Real.sqrt (1 - x)) * (|z| - 1) ≤
      ‖Y A c w‖ * ‖w - (z : ℂ)‖ := by
    exact mul_le_mul hYlow hwz hdz.le (by positivity)
  have hfun : ‖contourFun A c z w‖ =
      ‖w - (c : ℂ)‖ / (‖Y A c w‖ * ‖w - (z : ℂ)‖) := by
    dsimp [contourFun, Fcomp, w]
    rw [norm_div, norm_div, div_div]
  have hdpos : 0 < KR A c * (Real.sqrt (x + 1) * Real.sqrt (1 - x)) * (|z| - 1) :=
    mul_pos (by positivity) hdz
  have hbound : ‖w - (c : ℂ)‖ / (‖Y A c w‖ * ‖w - (z : ℂ)‖) ≤
      (2 - c) / (KR A c * (Real.sqrt (x + 1) * Real.sqrt (1 - x)) * (|z| - 1)) :=
    div_le_div₀ (by linarith [lt_trans hAc hc1]) hnum hdpos hden
  rw [hfun]
  refine le_trans hbound ?_
  have hCR : CR A c z / (Real.sqrt (x + 1) * Real.sqrt (1 - x)) =
      (2 - c) / (KR A c * (Real.sqrt (x + 1) * Real.sqrt (1 - x)) * (|z| - 1)) := by
    dsimp [CR]
    rw [div_div]
    congr 1
    field_simp [hKRpos.ne']
  rw [hCR]

end CD005Cauchy
