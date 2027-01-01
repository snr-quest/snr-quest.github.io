import RectKernel
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

/-- The complex algebraic branch `F(z)=(z-c)/Y(z)` used in the Plemelj analysis. -/
def Fcomp (A c : ℝ) (w : ℂ) : ℂ :=
  (w - (c : ℂ)) / Y A c w

lemma Y_ne_zero_of_ne_roots {A c : ℝ} {w : ℂ}
    (hA : w ≠ (A : ℂ)) (hc : w ≠ (c : ℂ))
    (h1 : w ≠ (1 : ℂ)) (hm1 : w ≠ (-1 : ℂ)) :
    Y A c w ≠ 0 := by
  have hA0 : w - (A : ℂ) ≠ 0 := sub_ne_zero.mpr hA
  have hc0 : w - (c : ℂ) ≠ 0 := sub_ne_zero.mpr hc
  have h10 : w - (1 : ℂ) ≠ 0 := sub_ne_zero.mpr h1
  have hm10 : w - (-1 : ℂ) ≠ 0 := sub_ne_zero.mpr hm1
  dsimp [Y]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sqrt_ne_zero' hA0) (sqrt_ne_zero' hc0))
    (sqrt_ne_zero' h10)) (sqrt_ne_zero' hm10)

lemma differentiableAt_Fcomp {A c : ℝ} {w : ℂ}
    (hY : DifferentiableAt ℂ (Y A c) w) (hne : Y A c w ≠ 0) :
    DifferentiableAt ℂ (Fcomp A c) w := by
  unfold Fcomp
  exact (differentiableAt_id.sub_const (c : ℂ)).div hY hne

/-- Rectangle boundary integral in the convention of
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
def rectB (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (((∫ x in x0..x1, f ((x : ℂ) + (y0 : ℂ) * Complex.I)) -
      ∫ x in x0..x1, f ((x : ℂ) + (y1 : ℂ) * Complex.I)) +
    (Complex.I • (∫ y in y0..y1, f ((x1 : ℂ) + (y : ℂ) * Complex.I)))) -
    (Complex.I • (∫ y in y0..y1, f ((x0 : ℂ) + (y : ℂ) * Complex.I)))

lemma rectB_eq_boundary {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} :
    (((∫ x in x0..x1, f ((x : ℂ) + (y0 : ℂ) * Complex.I)) -
        ∫ x in x0..x1, f ((x : ℂ) + (y1 : ℂ) * Complex.I)) +
      Complex.I • ∫ y in y0..y1, f ((x1 : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • ∫ y in y0..y1, f ((x0 : ℂ) + (y : ℂ) * Complex.I) =
      rectB f x0 x1 y0 y1 := by
  rfl

lemma rectB_split_vertical {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (_h0m : x0 ≤ m) (_hm1 : m ≤ x1)
    (hL0 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y0 : ℂ) * Complex.I)) volume x0 m)
    (hL1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y0 : ℂ) * Complex.I)) volume m x1)
    (hT0 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y1 : ℂ) * Complex.I)) volume x0 m)
    (hT1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y1 : ℂ) * Complex.I)) volume m x1) :
    rectB f x0 x1 y0 y1 = rectB f x0 m y0 y1 + rectB f m x1 y0 y1 := by
  have hadd0 := intervalIntegral.integral_add_adjacent_intervals hL0 hL1
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals hT0 hT1
  unfold rectB
  rw [← hadd0, ← hadd1]
  ring

lemma rectB_split_horizontal {f : ℂ → ℂ} {x0 x1 y0 m y1 : ℝ}
    (_h0m : y0 ≤ m) (_hm1 : m ≤ y1)
    (hL0 : IntervalIntegrable (fun y : ℝ => f ((x0 : ℂ) + (y : ℂ) * Complex.I)) volume y0 m)
    (hL1 : IntervalIntegrable (fun y : ℝ => f ((x0 : ℂ) + (y : ℂ) * Complex.I)) volume m y1)
    (hR0 : IntervalIntegrable (fun y : ℝ => f ((x1 : ℂ) + (y : ℂ) * Complex.I)) volume y0 m)
    (hR1 : IntervalIntegrable (fun y : ℝ => f ((x1 : ℂ) + (y : ℂ) * Complex.I)) volume m y1) :
    rectB f x0 x1 y0 y1 = rectB f x0 x1 y0 m + rectB f x0 x1 m y1 := by
  have haddL := intervalIntegral.integral_add_adjacent_intervals hL0 hL1
  have haddR := intervalIntegral.integral_add_adjacent_intervals hR0 hR1
  unfold rectB
  rw [← haddL, ← haddR]
  ring

lemma rectB_eq_zero_of_differentiableOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f (Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1)) :
    rectB f x0 x1 y0 y1 = 0 := by
  have H' : DifferentiableOn ℂ f
      (Set.uIcc (((x0 : ℂ) + (y0 : ℂ) * Complex.I).re)
          (((x1 : ℂ) + (y1 : ℂ) * Complex.I).re) ×ℂ
        Set.uIcc (((x0 : ℂ) + (y0 : ℂ) * Complex.I).im)
          (((x1 : ℂ) + (y1 : ℂ) * Complex.I).im)) := by
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using H
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((x0 : ℂ) + (y0 : ℂ) * Complex.I) ((x1 : ℂ) + (y1 : ℂ) * Complex.I) H'
  simpa [rectB, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using h

/-- Arc/segment continuity of `f` along a coordinate line inside a rectangle where
`f` is globally differentiable at every point. -/
lemma intervalIntegrable_horizontal_of_diffAt {f : ℂ → ℂ} {x0 x1 y : ℝ}
    (h : ∀ x ∈ Set.uIcc x0 x1, DifferentiableAt ℂ f ((x : ℂ) + (y : ℂ) * Complex.I)) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) volume x0 x1 := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hc := (h x hx).continuousAt
  have hpath : ContinuousAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) x := by fun_prop
  exact (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) hc hpath).continuousWithinAt

lemma intervalIntegrable_vertical_of_diffAt {f : ℂ → ℂ} {x y0 y1 : ℝ}
    (h : ∀ y ∈ Set.uIcc y0 y1, DifferentiableAt ℂ f ((x : ℂ) + (y : ℂ) * Complex.I)) :
    IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) volume y0 y1 := by
  apply ContinuousOn.intervalIntegrable
  intro y hy
  have hc := (h y hy).continuousAt
  have hpath : ContinuousAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) y := by fun_prop
  exact (ContinuousAt.comp (f := fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) hc hpath).continuousWithinAt

end CD005Cauchy

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma rectB_eq_zero_of_differentiable_on_off_countable {f : ℂ → ℂ}
    {x0 x1 y0 y1 : ℝ} {s : Set ℂ} (hs : s.Countable)
    (Hc : ContinuousOn f (Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1))
    (Hd : ∀ w ∈ (Set.Ioo (min x0 x1) (max x0 x1) ×ℂ
        Set.Ioo (min y0 y1) (max y0 y1)) \ s, DifferentiableAt ℂ f w) :
    rectB f x0 x1 y0 y1 = 0 := by
  have Hc' : ContinuousOn f
      (Set.uIcc (((x0 : ℂ) + (y0 : ℂ) * Complex.I).re)
          (((x1 : ℂ) + (y1 : ℂ) * Complex.I).re) ×ℂ
        Set.uIcc (((x0 : ℂ) + (y0 : ℂ) * Complex.I).im)
          (((x1 : ℂ) + (y1 : ℂ) * Complex.I).im)) := by
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using Hc
  have Hd' : ∀ w ∈ (Set.Ioo
        (min (((x0 : ℂ) + (y0 : ℂ) * Complex.I).re)
          (((x1 : ℂ) + (y1 : ℂ) * Complex.I).re))
        (max (((x0 : ℂ) + (y0 : ℂ) * Complex.I).re)
          (((x1 : ℂ) + (y1 : ℂ) * Complex.I).re)) ×ℂ
      Set.Ioo
        (min (((x0 : ℂ) + (y0 : ℂ) * Complex.I).im)
          (((x1 : ℂ) + (y1 : ℂ) * Complex.I).im))
        (max (((x0 : ℂ) + (y0 : ℂ) * Complex.I).im)
          (((x1 : ℂ) + (y1 : ℂ) * Complex.I).im))) \ s,
      DifferentiableAt ℂ f w := by
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using Hd
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    f ((x0 : ℂ) + (y0 : ℂ) * Complex.I) ((x1 : ℂ) + (y1 : ℂ) * Complex.I) s hs Hc' Hd'
  simpa [rectB, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using h

end CD005Cauchy
