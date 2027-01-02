import ContourPieces
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

/-- Integrability of the contour integrand along horizontal lines off the real axis. -/
lemma intervalIntegrable_contourFun_horizontal {A c z : ℝ} {y : ℝ} (hy : y ≠ 0)
    (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => contourFun A c z ((x : ℂ) + (y : ℂ) * Complex.I))
      volume a b := by
  apply intervalIntegrable_of_diffAt_horizontal
  intro x _
  apply differentiableAt_contourFun_im_ne
  simpa using hy

lemma intervalIntegrable_contourFun_vertical_left {A c z : ℝ} {ε T : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hε : 0 < ε) (hTA : -T ≤ A - ε)
    (hzA : A < z) (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => contourFun A c z ((-T : ℂ) + (y : ℂ) * Complex.I))
      volume a b := by
  apply intervalIntegrable_of_diffAt_vertical
  intro y _
  by_cases hy : y = 0
  · have hwre : ((-T : ℂ) + (y : ℂ) * Complex.I).re ≤ A - ε := by
      simp [hy, hTA]
    have hwim : |((-T : ℂ) + (y : ℂ) * Complex.I).im| ≤ ε := by
      simp [hy, hε.le]
    apply differentiableAt_contourFun_of_Fcomp
    · exact differentiableAt_Fcomp_left_rect hAc hc1 hε hwre hwim
    · intro h
      have hre := congrArg Complex.re h
      simp [hy] at hre
      linarith
  · apply differentiableAt_contourFun_im_ne
    simpa using hy

lemma intervalIntegrable_contourFun_vertical_right {A c z : ℝ} {ε T : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hε : 0 < ε) (hT1 : 1 + ε ≤ T)
    (hTz : z < T) (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => contourFun A c z ((T : ℂ) + (y : ℂ) * Complex.I))
      volume a b := by
  apply intervalIntegrable_of_diffAt_vertical
  intro y _
  by_cases hy : y = 0
  · have hwre : 1 + ε ≤ ((T : ℂ) + (y : ℂ) * Complex.I).re := by
      simp [hy, hT1]
    apply differentiableAt_contourFun_of_Fcomp
    · exact differentiableAt_Fcomp_right_rect hAc hc1 hε hwre
    · intro h
      have hre := congrArg Complex.re h
      simp [hy] at hre
      linarith
  · apply differentiableAt_contourFun_im_ne
    simpa using hy

/-- Grid decomposition of the large rectangle boundary integral into the top,
bottom, five middle pieces around the two cuts. -/
lemma rectB_contourFun_decompose {A c z ε T : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hε : 0 < ε)
    (hTA : -T ≤ A - ε) (hT1 : 1 + ε ≤ T) (hTz : z < T) (hzA : A < z)
    (hx1 : A - ε ≤ c + ε) (hx2 : c + ε ≤ -1 - ε)
    (hx3 : -1 - ε ≤ 1 + ε) :
    rectB (contourFun A c z) (-T) T (-T) T =
      rectB (contourFun A c z) (-T) T (-T) (-ε) +
      rectB (contourFun A c z) (-T) (A - ε) (-ε) ε +
      rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
      rectB (contourFun A c z) (c + ε) (-1 - ε) (-ε) ε +
      rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε +
      rectB (contourFun A c z) (1 + ε) T (-ε) ε +
      rectB (contourFun A c z) (-T) T ε T := by
  have hHεne : (-ε : ℝ) ≠ 0 := by linarith
  have hTεne : (ε : ℝ) ≠ 0 := by linarith
  have hTneg_lt_z : -T < z := by linarith
  -- Horizontal splitting of the outer square into bottom/middle/top.
  have hH1 : rectB (contourFun A c z) (-T) T (-T) T =
      rectB (contourFun A c z) (-T) T (-T) (-ε) +
        rectB (contourFun A c z) (-T) T (-ε) T := by
    apply rectB_split_horizontal
    · linarith
    · linarith
    · exact intervalIntegrable_contourFun_vertical_left hAc hc1 hε hTA hzA _ _
    · exact intervalIntegrable_contourFun_vertical_left hAc hc1 hε hTA hzA _ _
    · exact intervalIntegrable_contourFun_vertical_right hAc hc1 hε hT1 hTz _ _
    · exact intervalIntegrable_contourFun_vertical_right hAc hc1 hε hT1 hTz _ _
  have hH2 : rectB (contourFun A c z) (-T) T (-ε) T =
      rectB (contourFun A c z) (-T) T (-ε) ε +
        rectB (contourFun A c z) (-T) T ε T := by
    apply rectB_split_horizontal
    · linarith
    · linarith
    · exact intervalIntegrable_contourFun_vertical_left hAc hc1 hε hTA hzA _ _
    · exact intervalIntegrable_contourFun_vertical_left hAc hc1 hε hTA hzA _ _
    · exact intervalIntegrable_contourFun_vertical_right hAc hc1 hε hT1 hTz _ _
    · exact intervalIntegrable_contourFun_vertical_right hAc hc1 hε hT1 hTz _ _
  -- Vertical splitting of the middle strip.
  have hM1 : rectB (contourFun A c z) (-T) T (-ε) ε =
      rectB (contourFun A c z) (-T) (A - ε) (-ε) ε +
        rectB (contourFun A c z) (A - ε) T (-ε) ε := by
    apply rectB_split_vertical
    · linarith
    · linarith
    · exact intervalIntegrable_contourFun_horizontal hHεne _ _
    · exact intervalIntegrable_contourFun_horizontal hHεne _ _
    · exact intervalIntegrable_contourFun_horizontal hTεne _ _
    · exact intervalIntegrable_contourFun_horizontal hTεne _ _
  have hM2 : rectB (contourFun A c z) (A - ε) T (-ε) ε =
      rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε +
        rectB (contourFun A c z) (c + ε) T (-ε) ε := by
    apply rectB_split_vertical
    · exact hx1
    · linarith
    · exact intervalIntegrable_contourFun_horizontal hHεne _ _
    · exact intervalIntegrable_contourFun_horizontal hHεne _ _
    · exact intervalIntegrable_contourFun_horizontal hTεne _ _
    · exact intervalIntegrable_contourFun_horizontal hTεne _ _
  have hM3 : rectB (contourFun A c z) (c + ε) T (-ε) ε =
      rectB (contourFun A c z) (c + ε) (-1 - ε) (-ε) ε +
        rectB (contourFun A c z) (-1 - ε) T (-ε) ε := by
    apply rectB_split_vertical
    · exact hx2
    · linarith
    · exact intervalIntegrable_contourFun_horizontal hHεne _ _
    · exact intervalIntegrable_contourFun_horizontal hHεne _ _
    · exact intervalIntegrable_contourFun_horizontal hTεne _ _
    · exact intervalIntegrable_contourFun_horizontal hTεne _ _
  have hM4 : rectB (contourFun A c z) (-1 - ε) T (-ε) ε =
      rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε +
        rectB (contourFun A c z) (1 + ε) T (-ε) ε := by
    apply rectB_split_vertical
    · exact hx3
    · exact hT1
    · exact intervalIntegrable_contourFun_horizontal hHεne _ _
    · exact intervalIntegrable_contourFun_horizontal hHεne _ _
    · exact intervalIntegrable_contourFun_horizontal hTεne _ _
    · exact intervalIntegrable_contourFun_horizontal hTεne _ _
  rw [hH1, hH2, hM1, hM2, hM3, hM4]
  ring

end CD005Cauchy
