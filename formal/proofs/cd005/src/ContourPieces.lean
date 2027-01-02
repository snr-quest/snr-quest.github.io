import ContourPole
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma root_ne_of_im_ne {r : ℝ} {w : ℂ} (hw : w.im ≠ 0) : w ≠ (r : ℂ) := by
  intro h
  apply hw
  rw [h]
  simp

lemma Y_ne_zero_of_im_ne {A c : ℝ} {w : ℂ} (hw : w.im ≠ 0) : Y A c w ≠ 0 :=
  Y_ne_zero_of_ne_roots (root_ne_of_im_ne hw) (root_ne_of_im_ne hw)
    (root_ne_of_im_ne hw) (root_ne_of_im_ne hw)

lemma root_ne_of_re_lt {r w : ℝ} (h : w < r) : (w : ℂ) ≠ (r : ℂ) ∧
    ∀ z : ℂ, z = (w : ℂ) → z ≠ (r : ℂ) := by
  constructor
  · intro hh
    exact (ne_of_lt h) (Complex.ofReal_injective hh)
  · intro z hz
    rw [hz]
    intro hh
    exact (ne_of_lt h) (Complex.ofReal_injective hh)

lemma Y_ne_zero_right_rect {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hx : 1 + ε ≤ w.re) : Y A c w ≠ 0 := by
  have hA : w ≠ (A : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [lt_trans hAc hc1]
  have hc : w ≠ (c : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : w ≠ (1 : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hm1 : w ≠ (-1 : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [lt_trans hAc hc1]
  exact Y_ne_zero_of_ne_roots hA hc h1 hm1

lemma Y_ne_zero_left_rect {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hx : w.re ≤ A - ε) : Y A c w ≠ 0 := by
  have hwA : w.re < A := by linarith
  have hA : w ≠ (A : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc : w ≠ (c : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : w ≠ (1 : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [lt_trans hAc hc1]
  have hm1 : w ≠ (-1 : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [lt_trans hAc hc1]
  exact Y_ne_zero_of_ne_roots hA hc h1 hm1

lemma Y_ne_zero_gap_rect {A c : ℝ} (hAc : A < c) (_hc1 : c < -1)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hx1 : c + ε ≤ w.re) (hx2 : w.re ≤ -1 - ε) :
    Y A c w ≠ 0 := by
  have hwc : c < w.re := by linarith
  have hw1 : w.re < -1 := by linarith
  have hA : w ≠ (A : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc : w ≠ (c : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : w ≠ (1 : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hm1 : w ≠ (-1 : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact Y_ne_zero_of_ne_roots hA hc h1 hm1

lemma differentiableAt_Fcomp_right_rect {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hx : 1 + ε ≤ w.re) :
    DifferentiableAt ℂ (Fcomp A c) w :=
  differentiableAt_Fcomp (differentiableAt_Y_right_rect hAc hc1 hε hx)
    (Y_ne_zero_right_rect hAc hc1 hε hx)

lemma differentiableAt_Fcomp_left_rect {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hx : w.re ≤ A - ε) (hy : |w.im| ≤ ε) :
    DifferentiableAt ℂ (Fcomp A c) w :=
  differentiableAt_Fcomp (differentiableAt_Y_left_rect hAc hc1 hε hx hy)
    (Y_ne_zero_left_rect hAc hc1 hε hx)

lemma differentiableAt_Fcomp_gap_rect {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hx1 : c + ε ≤ w.re) (hx2 : w.re ≤ -1 - ε)
    (hy : |w.im| ≤ ε) :
    DifferentiableAt ℂ (Fcomp A c) w :=
  differentiableAt_Fcomp (differentiableAt_Y_gap_rect hAc hc1 hε hx1 hx2 hy)
    (Y_ne_zero_gap_rect hAc hc1 hε hx1 hx2)

lemma differentiableAt_Fcomp_im_ne {A c : ℝ} {w : ℂ} (hw : w.im ≠ 0) :
    DifferentiableAt ℂ (Fcomp A c) w :=
  differentiableAt_Fcomp (differentiableAt_Y_of_im_ne hw)
    (Y_ne_zero_of_im_ne hw)

/-- The rational boundary integrand `F(w)/(w-z)` for real `z`. -/
def contourFun (A c z : ℝ) : ℂ → ℂ :=
  fun w => Fcomp A c w / (w - (z : ℂ))

lemma differentiableAt_contourFun_of_Fcomp {A c z : ℝ} {w : ℂ}
    (hF : DifferentiableAt ℂ (Fcomp A c) w) (hwz : w ≠ (z : ℂ)) :
    DifferentiableAt ℂ (contourFun A c z) w := by
  unfold contourFun
  exact hF.div (differentiableAt_id.sub_const (z : ℂ)) (sub_ne_zero.mpr hwz)

lemma differentiableAt_contourFun_im_ne {A c z : ℝ} {w : ℂ} (hw : w.im ≠ 0) :
    DifferentiableAt ℂ (contourFun A c z) w := by
  apply differentiableAt_contourFun_of_Fcomp (differentiableAt_Fcomp_im_ne hw)
  intro h
  have him := congrArg Complex.im h
  simp at him
  exact hw him

end CD005Cauchy
