import ContourBasic
set_option linter.all false

set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma intervalIntegrable_of_diffAt_horizontal {f : ℂ → ℂ} {a b y : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℂ f ((x : ℂ) + (y : ℂ) * Complex.I)) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b :=
  intervalIntegrable_horizontal_of_diffAt h

lemma intervalIntegrable_of_diffAt_vertical {f : ℂ → ℂ} {x a b : ℝ}
    (h : ∀ y ∈ Set.uIcc a b, DifferentiableAt ℂ f ((x : ℂ) + (y : ℂ) * Complex.I)) :
    IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b :=
  intervalIntegrable_vertical_of_diffAt h

/-- Rectangle Cauchy formula for a function holomorphic at every point of the
closed rectangle, at a pole `z` strictly inside. -/
theorem rectB_divide_sub_eq {F : ℂ → ℂ} {x0 x1 z y0 y1 : ℝ}
    (hx0 : x0 < z) (hx1 : z < x1) (hy0 : y0 < 0) (hy1 : 0 < y1)
    (hF : ∀ w ∈ Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1, DifferentiableAt ℂ F w) :
    rectB (fun w : ℂ => F w / (w - (z : ℂ))) x0 x1 y0 y1 =
      2 * π * Complex.I * F (z : ℂ) := by
  let rect : Set ℂ := Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1
  let zc : ℂ := (z : ℂ)
  have hxle : x0 ≤ x1 := le_of_lt (lt_trans hx0 hx1)
  have hyle : y0 ≤ y1 := le_of_lt (lt_trans hy0 hy1)
  have huIccx : Set.uIcc x0 x1 = Set.Icc x0 x1 := Set.uIcc_of_le hxle
  have huIccy : Set.uIcc y0 y1 = Set.Icc y0 y1 := Set.uIcc_of_le hyle
  have hminx : min x0 x1 = x0 := min_eq_left hxle
  have hmaxx : max x0 x1 = x1 := max_eq_right hxle
  have hminy : min y0 y1 = y0 := min_eq_left hyle
  have hmaxy : max y0 y1 = y1 := max_eq_right hyle
  have hmem_rect : ∀ w : ℂ, w.re ∈ Set.Icc x0 x1 → w.im ∈ Set.Icc y0 y1 → w ∈ rect := by
    intro w hx hy
    dsimp [rect]
    rw [Complex.mem_reProdIm, huIccx, huIccy]
    exact ⟨hx, hy⟩
  have hz_rect : zc ∈ rect := by
    dsimp [rect, zc]
    rw [huIccx, huIccy, Complex.mem_reProdIm]
    exact ⟨⟨le_of_lt hx0, le_of_lt hx1⟩, ⟨le_of_lt hy0, le_of_lt hy1⟩⟩
  -- The closed rectangle is a neighborhood of its interior point z.
  have hOopen : IsOpen (Set.Ioo x0 x1 ×ℂ Set.Ioo y0 y1) :=
    isOpen_Ioo.reProdIm isOpen_Ioo
  have hzO : zc ∈ Set.Ioo x0 x1 ×ℂ Set.Ioo y0 y1 := by
    dsimp [zc]
    rw [Complex.mem_reProdIm]
    exact ⟨⟨hx0, hx1⟩, ⟨by simpa using hy0, by simpa using hy1⟩⟩
  have hOsub : Set.Ioo x0 x1 ×ℂ Set.Ioo y0 y1 ⊆ rect := by
    intro w hw
    dsimp [rect]
    rw [Complex.mem_reProdIm] at hw
    rw [huIccx, huIccy, Complex.mem_reProdIm]
    exact ⟨Set.Ioo_subset_Icc_self hw.1, Set.Ioo_subset_Icc_self hw.2⟩
  have hrect_nhds : rect ∈ 𝓝 zc := mem_of_superset (hOopen.mem_nhds hzO) hOsub
  -- Continuity of F and of the difference quotient `dslope F z`.
  have hFcont : ContinuousOn F rect :=
    fun w hw => (hF w hw).continuousAt.continuousWithinAt
  have hFz : DifferentiableAt ℂ F zc := hF zc hz_rect
  let H : ℂ → ℂ := dslope F zc
  have hHcont : ContinuousOn H rect :=
    (continuousOn_dslope hrect_nhds).2 ⟨hFcont, hFz⟩
  have hHdiff : ∀ w ∈ rect \ {zc}, DifferentiableAt ℂ H w := by
    intro w hw
    have hwz : w ≠ zc := by simpa using hw.2
    have hquot : DifferentiableAt ℂ (fun t : ℂ => (F t - F zc) / (t - zc)) w := by
      apply DifferentiableAt.div
      · exact (hF w hw.1).sub_const (F zc)
      · exact differentiableAt_id.sub_const zc
      · exact sub_ne_zero.mpr hwz
    have heq : H =ᶠ[𝓝 w] fun t : ℂ => (F t - F zc) / (t - zc) := by
      filter_upwards [isOpen_ne.mem_nhds hwz] with t ht
      dsimp [H]
      rw [dslope_of_ne F ht, slope_def_field]
    exact hquot.congr_of_eventuallyEq heq
  -- Apply the off-countable Cauchy-Goursat theorem to `H`.
  have hHzero : rectB H x0 x1 y0 y1 = 0 := by
    apply rectB_eq_zero_of_differentiable_on_off_countable (s := {zc}) (Set.countable_singleton zc)
    · exact hHcont
    · intro w hw
      apply hHdiff w
      have hwIoo := hw.1
      have hwne : w ∉ ({zc} : Set ℂ) := hw.2
      rw [Complex.mem_reProdIm] at hwIoo
      rw [hminx, hmaxx, hminy, hmaxy] at hwIoo
      exact ⟨hmem_rect w (Set.Ioo_subset_Icc_self hwIoo.1)
        (Set.Ioo_subset_Icc_self hwIoo.2), hwne⟩
  -- Pointwise decomposition on the boundary of the rectangle.
  have hG_eq : ∀ w : ℂ, w ≠ zc →
      F w / (w - zc) = H w + F zc * (w - zc)⁻¹ := by
    intro w hw
    dsimp [H]
    rw [dslope_of_ne F hw, slope_def_field]
    field_simp [sub_ne_zero.mpr hw]
    ring
  -- Integrability along the four boundary edges.
  let K : ℂ → ℂ := fun w : ℂ => (w - zc)⁻¹
  have hKdiff : ∀ w ∈ rect, w ≠ zc → DifferentiableAt ℂ K w := by
    intro w _ hw
    exact (differentiableAt_id.sub_const zc).inv (sub_ne_zero.mpr hw)
  -- horizontal edges lie off the real axis, vertical edges off x=z.
  have hy0_Icc : y0 ∈ Set.Icc y0 y1 := ⟨le_rfl, hyle⟩
  have hy1_Icc : y1 ∈ Set.Icc y0 y1 := ⟨le_of_lt (lt_trans hy0 hy1), le_rfl⟩
  have hx0_Icc : x0 ∈ Set.Icc x0 x1 := ⟨le_rfl, hxle⟩
  have hx1_Icc : x1 ∈ Set.Icc x0 x1 := ⟨le_of_lt (lt_trans hx0 hx1), le_rfl⟩
  have hH_h_bot : IntervalIntegrable (fun x : ℝ => H ((x : ℂ) + (y0 : ℂ) * Complex.I)) volume x0 x1 := by
    apply intervalIntegrable_of_diffAt_horizontal
    intro x hx
    rw [huIccx] at hx
    have hw : ((x : ℂ) + (y0 : ℂ) * Complex.I) ∈ rect := by
      apply hmem_rect
      · simpa using hx
      · simpa using hy0_Icc
    have hwz : ((x : ℂ) + (y0 : ℂ) * Complex.I) ≠ zc := by
      intro h
      have him := congrArg Complex.im h
      simp [zc] at him
      linarith
    exact hHdiff _ ⟨hw, by simpa using hwz⟩
  have hH_h_top : IntervalIntegrable (fun x : ℝ => H ((x : ℂ) + (y1 : ℂ) * Complex.I)) volume x0 x1 := by
    apply intervalIntegrable_of_diffAt_horizontal
    intro x hx
    rw [huIccx] at hx
    have hw : ((x : ℂ) + (y1 : ℂ) * Complex.I) ∈ rect := by
      apply hmem_rect
      · simpa using hx
      · simpa using hy1_Icc
    have hwz : ((x : ℂ) + (y1 : ℂ) * Complex.I) ≠ zc := by
      intro h
      have him := congrArg Complex.im h
      simp [zc] at him
      linarith
    exact hHdiff _ ⟨hw, by simpa using hwz⟩
  have hH_v_left : IntervalIntegrable (fun y : ℝ => H ((x0 : ℂ) + (y : ℂ) * Complex.I)) volume y0 y1 := by
    apply intervalIntegrable_of_diffAt_vertical
    intro y hy
    rw [huIccy] at hy
    have hw : ((x0 : ℂ) + (y : ℂ) * Complex.I) ∈ rect := by
      apply hmem_rect
      · simpa using hx0_Icc
      · simpa using hy
    have hwz : ((x0 : ℂ) + (y : ℂ) * Complex.I) ≠ zc := by
      intro h
      have hre := congrArg Complex.re h
      simp [zc] at hre
      linarith
    exact hHdiff _ ⟨hw, by simpa using hwz⟩
  have hH_v_right : IntervalIntegrable (fun y : ℝ => H ((x1 : ℂ) + (y : ℂ) * Complex.I)) volume y0 y1 := by
    apply intervalIntegrable_of_diffAt_vertical
    intro y hy
    rw [huIccy] at hy
    have hw : ((x1 : ℂ) + (y : ℂ) * Complex.I) ∈ rect := by
      apply hmem_rect
      · simpa using hx1_Icc
      · simpa using hy
    have hwz : ((x1 : ℂ) + (y : ℂ) * Complex.I) ≠ zc := by
      intro h
      have hre := congrArg Complex.re h
      simp [zc] at hre
      linarith
    exact hHdiff _ ⟨hw, by simpa using hwz⟩
  -- Continuity of K along the same edges.
  have hK_h_bot : IntervalIntegrable (fun x : ℝ => K ((x : ℂ) + (y0 : ℂ) * Complex.I)) volume x0 x1 := by
    apply intervalIntegrable_of_diffAt_horizontal
    intro x hx
    rw [huIccx] at hx
    have hw : ((x : ℂ) + (y0 : ℂ) * Complex.I) ∈ rect := by
      apply hmem_rect
      · simpa using hx
      · simpa using hy0_Icc
    have hwz : ((x : ℂ) + (y0 : ℂ) * Complex.I) ≠ zc := by
      intro h
      have him := congrArg Complex.im h
      simp [zc] at him
      linarith
    exact hKdiff _ hw hwz
  have hK_h_top : IntervalIntegrable (fun x : ℝ => K ((x : ℂ) + (y1 : ℂ) * Complex.I)) volume x0 x1 := by
    apply intervalIntegrable_of_diffAt_horizontal
    intro x hx
    rw [huIccx] at hx
    have hw : ((x : ℂ) + (y1 : ℂ) * Complex.I) ∈ rect := by
      apply hmem_rect
      · simpa using hx
      · simpa using hy1_Icc
    have hwz : ((x : ℂ) + (y1 : ℂ) * Complex.I) ≠ zc := by
      intro h
      have him := congrArg Complex.im h
      simp [zc] at him
      linarith
    exact hKdiff _ hw hwz
  have hK_v_left : IntervalIntegrable (fun y : ℝ => K ((x0 : ℂ) + (y : ℂ) * Complex.I)) volume y0 y1 := by
    apply intervalIntegrable_of_diffAt_vertical
    intro y hy
    rw [huIccy] at hy
    have hw : ((x0 : ℂ) + (y : ℂ) * Complex.I) ∈ rect := by
      apply hmem_rect
      · simpa using hx0_Icc
      · simpa using hy
    have hwz : ((x0 : ℂ) + (y : ℂ) * Complex.I) ≠ zc := by
      intro h
      have hre := congrArg Complex.re h
      simp [zc] at hre
      linarith
    exact hKdiff _ hw hwz
  have hK_v_right : IntervalIntegrable (fun y : ℝ => K ((x1 : ℂ) + (y : ℂ) * Complex.I)) volume y0 y1 := by
    apply intervalIntegrable_of_diffAt_vertical
    intro y hy
    rw [huIccy] at hy
    have hw : ((x1 : ℂ) + (y : ℂ) * Complex.I) ∈ rect := by
      apply hmem_rect
      · simpa using hx1_Icc
      · simpa using hy
    have hwz : ((x1 : ℂ) + (y : ℂ) * Complex.I) ≠ zc := by
      intro h
      have hre := congrArg Complex.re h
      simp [zc] at hre
      linarith
    exact hKdiff _ hw hwz
  -- Edgewise identities `∫ G = ∫ H + F z * ∫ K`.
  have hEq_h_bot : (∫ x in x0..x1, F ((x : ℂ) + (y0 : ℂ) * Complex.I) /
      (((x : ℂ) + (y0 : ℂ) * Complex.I) - zc)) =
      (∫ x in x0..x1, H ((x : ℂ) + (y0 : ℂ) * Complex.I)) +
        F zc * (∫ x in x0..x1, K ((x : ℂ) + (y0 : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add hH_h_bot (hK_h_bot.const_mul (F zc))]
    apply intervalIntegral.integral_congr
    intro x _
    have hwz : ((x : ℂ) + (y0 : ℂ) * Complex.I) ≠ zc := by
      intro h
      have him := congrArg Complex.im h
      simp [zc] at him
      linarith
    exact hG_eq _ hwz
  have hEq_h_top : (∫ x in x0..x1, F ((x : ℂ) + (y1 : ℂ) * Complex.I) /
      (((x : ℂ) + (y1 : ℂ) * Complex.I) - zc)) =
      (∫ x in x0..x1, H ((x : ℂ) + (y1 : ℂ) * Complex.I)) +
        F zc * (∫ x in x0..x1, K ((x : ℂ) + (y1 : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add hH_h_top (hK_h_top.const_mul (F zc))]
    apply intervalIntegral.integral_congr
    intro x _
    have hwz : ((x : ℂ) + (y1 : ℂ) * Complex.I) ≠ zc := by
      intro h
      have him := congrArg Complex.im h
      simp [zc] at him
      linarith
    exact hG_eq _ hwz
  have hEq_v_left : (∫ y in y0..y1, F ((x0 : ℂ) + (y : ℂ) * Complex.I) /
      (((x0 : ℂ) + (y : ℂ) * Complex.I) - zc)) =
      (∫ y in y0..y1, H ((x0 : ℂ) + (y : ℂ) * Complex.I)) +
        F zc * (∫ y in y0..y1, K ((x0 : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add hH_v_left (hK_v_left.const_mul (F zc))]
    apply intervalIntegral.integral_congr
    intro y _
    have hwz : ((x0 : ℂ) + (y : ℂ) * Complex.I) ≠ zc := by
      intro h
      have hre := congrArg Complex.re h
      simp [zc] at hre
      linarith
    exact hG_eq _ hwz
  have hEq_v_right : (∫ y in y0..y1, F ((x1 : ℂ) + (y : ℂ) * Complex.I) /
      (((x1 : ℂ) + (y : ℂ) * Complex.I) - zc)) =
      (∫ y in y0..y1, H ((x1 : ℂ) + (y : ℂ) * Complex.I)) +
        F zc * (∫ y in y0..y1, K ((x1 : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add hH_v_right (hK_v_right.const_mul (F zc))]
    apply intervalIntegral.integral_congr
    intro y _
    have hwz : ((x1 : ℂ) + (y : ℂ) * Complex.I) ≠ zc := by
      intro h
      have hre := congrArg Complex.re h
      simp [zc] at hre
      linarith
    exact hG_eq _ hwz
  -- Assemble the boundary identity.
  have hG_split : rectB (fun w : ℂ => F w / (w - zc)) x0 x1 y0 y1 =
      rectB H x0 x1 y0 y1 + F zc * rectB K x0 x1 y0 y1 := by
    unfold rectB
    rw [hEq_h_bot, hEq_h_top, hEq_v_left, hEq_v_right]
    simp only [smul_eq_mul]
    ring
  have hGK : rectB K x0 x1 y0 y1 = 2 * π * Complex.I := by
    unfold rectB
    simpa [K, zc] using rect_kernel_integral (x0 := x0) (x1 := x1) (z := z)
      (y0 := y0) (y1 := y1) hx0 hx1 hy0 hy1
  calc
    rectB (fun w : ℂ => F w / (w - zc)) x0 x1 y0 y1
        = rectB H x0 x1 y0 y1 + F zc * rectB K x0 x1 y0 y1 := hG_split
    _ = 0 + F zc * (2 * π * Complex.I) := by rw [hHzero, hGK]
    _ = 2 * π * Complex.I * F zc := by ring

end CD005Cauchy
