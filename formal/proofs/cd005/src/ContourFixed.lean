import ContourEquation
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma rectB_contourFun_top_eq_zero {A c z ε T : ℝ}
    (_hAc : A < c) (_hc1 : c < -1) (hε : 0 < ε) (hT1 : 1 + ε ≤ T) :
    rectB (contourFun A c z) (-T) T ε T = 0 := by
  apply rectB_eq_zero_of_differentiableOn
  intro w hw
  rw [Complex.mem_reProdIm] at hw
  have hεT : ε ≤ T := by linarith
  rw [Set.uIcc_of_le hεT] at hw
  have him : w.im ≠ 0 := by
    have := hw.2.1
    linarith
  exact (differentiableAt_contourFun_im_ne (A:=A) (c:=c) (z:=z) him).differentiableWithinAt

lemma rectB_contourFun_bottom_eq_zero {A c z ε T : ℝ}
    (_hAc : A < c) (_hc1 : c < -1) (hε : 0 < ε) (hT1 : 1 + ε ≤ T) :
    rectB (contourFun A c z) (-T) T (-T) (-ε) = 0 := by
  apply rectB_eq_zero_of_differentiableOn
  intro w hw
  rw [Complex.mem_reProdIm] at hw
  have hTε : -T ≤ -ε := by linarith
  rw [Set.uIcc_of_le hTε] at hw
  have him : w.im ≠ 0 := by
    have := hw.2.2
    linarith
  exact (differentiableAt_contourFun_im_ne (A:=A) (c:=c) (z:=z) him).differentiableWithinAt

lemma rectB_contourFun_left_eq_zero {A c z ε T : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hε : 0 < ε) (_hT1 : 1 + ε ≤ T)
    (hTA : -T ≤ A - ε) (hzA : A < z) :
    rectB (contourFun A c z) (-T) (A - ε) (-ε) ε = 0 := by
  apply rectB_eq_zero_of_differentiableOn
  intro w hw
  rw [Complex.mem_reProdIm] at hw
  have hTε : -T ≤ A - ε := hTA
  rw [Set.uIcc_of_le hTε] at hw
  have hεle : -ε ≤ ε := by linarith
  rw [Set.uIcc_of_le hεle] at hw
  have hwre : w.re ≤ A - ε := hw.1.2
  have hwim : |w.im| ≤ ε := abs_le.mpr ⟨hw.2.1, hw.2.2⟩
  apply (differentiableAt_contourFun_of_Fcomp
    (differentiableAt_Fcomp_left_rect hAc hc1 hε hwre hwim) ?_).differentiableWithinAt
  · intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith

lemma rectB_contourFun_gap_eq_zero {A c z ε T : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hε : 0 < ε) (_hT1 : 1 + ε ≤ T)
    (hgap : c + ε ≤ -1 - ε) (hz1 : 1 < z) :
    rectB (contourFun A c z) (c + ε) (-1 - ε) (-ε) ε = 0 := by
  apply rectB_eq_zero_of_differentiableOn
  intro w hw
  rw [Complex.mem_reProdIm] at hw
  rw [Set.uIcc_of_le hgap] at hw
  have hεle : -ε ≤ ε := by linarith
  rw [Set.uIcc_of_le hεle] at hw
  have hx1 : c + ε ≤ w.re := hw.1.1
  have hx2 : w.re ≤ -1 - ε := hw.1.2
  have hwim : |w.im| ≤ ε := abs_le.mpr ⟨hw.2.1, hw.2.2⟩
  apply (differentiableAt_contourFun_of_Fcomp
    (differentiableAt_Fcomp_gap_rect hAc hc1 hε hx1 hx2 hwim) ?_).differentiableWithinAt
  · intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith

lemma rectB_contourFun_right_eq_zero {A c z ε T : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hε : 0 < ε) (hT1 : 1 + ε ≤ T)
    (hz1 : z < -1) :
    rectB (contourFun A c z) (1 + ε) T (-ε) ε = 0 := by
  apply rectB_eq_zero_of_differentiableOn
  intro w hw
  rw [Complex.mem_reProdIm] at hw
  rw [Set.uIcc_of_le hT1] at hw
  have hεle : -ε ≤ ε := by linarith
  rw [Set.uIcc_of_le hεle] at hw
  have hx : 1 + ε ≤ w.re := hw.1.1
  apply (differentiableAt_contourFun_of_Fcomp
    (differentiableAt_Fcomp_right_rect hAc hc1 hε hx) ?_).differentiableWithinAt
  · intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith

lemma rectB_contourFun_right_eq_pole {A c z ε T : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hε : 0 < ε) (hT1 : 1 + ε ≤ T)
    (hzε : 1 + ε < z) (hzT : z < T) :
    rectB (contourFun A c z) (1 + ε) T (-ε) ε =
      2 * π * Complex.I * Fcomp A c (z : ℂ) := by
  have hx0 : 1 + ε < z := hzε
  have hx1 : z < T := hzT
  have hy0 : (-ε : ℝ) < 0 := by linarith
  have hy1 : (0 : ℝ) < ε := hε
  have hF : ∀ w ∈ Set.uIcc (1 + ε) T ×ℂ Set.uIcc (-ε) ε,
      DifferentiableAt ℂ (Fcomp A c) w := by
    intro w hw
    rw [Complex.mem_reProdIm] at hw
    rw [Set.uIcc_of_le hT1] at hw
    have hεle : -ε ≤ ε := by linarith
    rw [Set.uIcc_of_le hεle] at hw
    exact differentiableAt_Fcomp_right_rect hAc hc1 hε hw.1.1
  have h := rectB_divide_sub_eq (F := Fcomp A c) hx0 hx1 hy0 hy1 hF
  unfold contourFun
  exact h

lemma rectB_contourFun_gap_eq_pole {A c z ε : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hε : 0 < ε)
    (hx1 : c + ε < z) (hx2 : z < -1 - ε) :
    rectB (contourFun A c z) (c + ε) (-1 - ε) (-ε) ε =
      2 * π * Complex.I * Fcomp A c (z : ℂ) := by
  have hgap : c + ε ≤ -1 - ε := by linarith
  have hy0 : (-ε : ℝ) < 0 := by linarith
  have hy1 : (0 : ℝ) < ε := hε
  have hF : ∀ w ∈ Set.uIcc (c + ε) (-1 - ε) ×ℂ Set.uIcc (-ε) ε,
      DifferentiableAt ℂ (Fcomp A c) w := by
    intro w hw
    rw [Complex.mem_reProdIm] at hw
    rw [Set.uIcc_of_le hgap] at hw
    have hεle : -ε ≤ ε := by linarith
    rw [Set.uIcc_of_le hεle] at hw
    have hwim : |w.im| ≤ ε := abs_le.mpr ⟨hw.2.1, hw.2.2⟩
    exact differentiableAt_Fcomp_gap_rect hAc hc1 hε hw.1.1 hw.1.2 hwim
  have h := rectB_divide_sub_eq (F := Fcomp A c) hx1 hx2 hy0 hy1 hF
  unfold contourFun
  exact h

/-- The fixed-`ε`, fixed-`T` contour equation when `z > 1`. -/
theorem contour_equation_gt {A c z ε T : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hε : 0 < ε) (hz1 : 1 < z)
    (hzε : 1 + ε < z) (hTz : z < T) (hTA : -T ≤ A - ε)
    (hT1 : 1 + ε ≤ T) (hxA : A - ε ≤ c + ε) (hgap : c + ε ≤ -1 - ε) :
    rectB (contourFun A c z) (-T) T (-T) T =
      rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
      rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε +
      2 * π * Complex.I * Fcomp A c (z : ℂ) := by
  have hTA_lt : A < z := by linarith
  have hx1 : A - ε ≤ c + ε := hxA
  have hx2 : c + ε ≤ -1 - ε := hgap
  have hx3 : -1 - ε ≤ 1 + ε := by linarith [hε]
  have hdec := rectB_contourFun_decompose (z := z) (T := T) (ε := ε)
    hAc hc1 hε hTA hT1 hTz hTA_lt hx1 hx2 hx3
  rw [hdec,
    rectB_contourFun_bottom_eq_zero hAc hc1 hε hT1,
    rectB_contourFun_left_eq_zero hAc hc1 hε hT1 hTA hTA_lt,
    rectB_contourFun_gap_eq_zero hAc hc1 hε hT1 hgap hz1,
    rectB_contourFun_right_eq_pole hAc hc1 hε hT1 hzε hTz,
    rectB_contourFun_top_eq_zero hAc hc1 hε hT1]
  ring

/-- The fixed-`ε`, fixed-`T` contour equation when `c < z < -1`. -/
theorem contour_equation_gap {A c z ε T : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hε : 0 < ε) (hzc : c < z) (hz1 : z < -1)
    (hzε1 : c + ε < z) (hzε2 : z < -1 - ε) (hTz : z < T) (hTA : -T ≤ A - ε)
    (hT1 : 1 + ε ≤ T) (hxA : A - ε ≤ c + ε) :
    rectB (contourFun A c z) (-T) T (-T) T =
      rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
      rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε +
      2 * π * Complex.I * Fcomp A c (z : ℂ) := by
  have hTA_lt : A < z := lt_trans hAc hzc
  have hx1 : A - ε ≤ c + ε := hxA
  have hx2 : c + ε ≤ -1 - ε := by linarith [hzε1, hzε2]
  have hx3 : -1 - ε ≤ 1 + ε := by linarith [hε]
  have hdec := rectB_contourFun_decompose (z := z) (T := T) (ε := ε)
    hAc hc1 hε hTA hT1 hTz hTA_lt hx1 hx2 hx3
  rw [hdec,
    rectB_contourFun_bottom_eq_zero hAc hc1 hε hT1,
    rectB_contourFun_left_eq_zero hAc hc1 hε hT1 hTA hTA_lt,
    rectB_contourFun_gap_eq_pole hAc hc1 hε hzε1 hzε2,
    rectB_contourFun_right_eq_zero hAc hc1 hε hT1 hz1,
    rectB_contourFun_top_eq_zero hAc hc1 hε hT1]
  ring

end CD005Cauchy
