import WindowReduction
import ScalarNperiodBounds
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

open CD005Interval

/-- Rational cell box `[l/q, u/q]`. -/
def cellBox (l u q : Int) : QBox := ((ratBox l q).1, (ratBox u q).2)

lemma cellBox_sound {l u q : Int} (hq : 0 < q) {c : ℝ}
    (hc : ((l : ℝ) / q) ≤ c ∧ c ≤ (u : ℝ) / q) : Sound (cellBox l u q) c := by
  constructor
  · have h := (ratBox_sound (p := l) (q := q) hq).1
    simpa [cellBox] using h.trans hc.1
  · have h := (ratBox_sound (p := u) (q := q) hq).2
    simpa [cellBox] using hc.2.trans h

lemma qval_gt_of_int {a : Int} (h : 0 < a) : 0 < qval a := by
  unfold qval
  exact div_pos (by exact_mod_cast h) RSCALE_pos

lemma qval_lt_of_int {a : Int} (h : a < 0) : qval a < 0 := by
  unfold qval
  exact div_neg_of_neg_of_pos (by exact_mod_cast h) RSCALE_pos

lemma qval_mono_int {a b : Int} (h : a ≤ b) : qval a ≤ qval b := by
  unfold qval
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) RSCALE_pos.le

lemma qval_abs_le_of_bounds_int {a lo hi : Int}
    (h1 : lo ≤ a) (h2 : a ≤ hi) :
    qval lo ≤ qval a ∧ qval a ≤ qval hi :=
  ⟨qval_mono_int h1, qval_mono_int h2⟩

/-- Soundness-to-sign: a negative upper endpoint of the affine box rules out the
upper side of `Nderiv`. -/
lemma Nderiv_neg_of_box {N : Nat} (hN : 2 ≤ N) {cb : QBox} {s c : ℝ} (hs : s ∈ Icc sLo sHi)
    (hAc : Abar s < c) (hc1 : c < -1) (hcb : Sound cb c)
    (hQ : ∀ θ : ℝ, 1 ≤ Qreal c (Abar s) θ)
    (hsign : (NdAffineBox N cb AWindowBox RWindowBox).2 < 0) :
    Nderiv c s < 0 := by
  have hsnd := NdAffineBox_sound (N := N) hN hcb
    (AWindowBox_sound hs) (RWindowBox_sound hs) hAc hc1 ((Rbar_window_lower hs).le) (fun j hj θ hθ => hQ θ)
  exact hsnd.2.trans_lt (qval_lt_of_int hsign)

lemma Nderiv_pos_of_box {N : Nat} (hN : 2 ≤ N) {cb : QBox} {s c : ℝ} (hs : s ∈ Icc sLo sHi)
    (hAc : Abar s < c) (hc1 : c < -1) (hcb : Sound cb c)
    (hQ : ∀ θ : ℝ, 1 ≤ Qreal c (Abar s) θ)
    (hsign : 0 < (NdAffineBox N cb AWindowBox RWindowBox).1) :
    0 < Nderiv c s := by
  have hsnd := NdAffineBox_sound (N := N) hN hcb
    (AWindowBox_sound hs) (RWindowBox_sound hs) hAc hc1 ((Rbar_window_lower hs).le) (fun j hj θ hθ => hQ θ)
  exact (qval_gt_of_int hsign).trans_le hsnd.1

lemma Nperiod_pos_of_box {cb : QBox} {s c : ℝ} (hs : s ∈ Icc sLo sHi)
    (hAc : Abar s < c) (hc1 : c < -1) (hcb : Sound cb c)
    (hQ : ∀ θ : ℝ, 1 ≤ Qreal c (Abar s) θ)
    (hsign : 0 < (NAffineBox 64 cb AWindowBox RWindowBox).1) :
    0 < Nperiod c s := by
  have h := NAffineBox_sound (N := 64) (by norm_num) hcb
    (AWindowBox_sound hs) (RWindowBox_sound hs) hAc hc1 ((Rbar_window_lower hs).le) (fun j hj θ hθ => hQ θ)
  exact (qval_gt_of_int hsign).trans_le h.1

lemma Nperiod_neg_of_box {cb : QBox} {s c : ℝ} (hs : s ∈ Icc sLo sHi)
    (hAc : Abar s < c) (hc1 : c < -1) (hcb : Sound cb c)
    (hQ : ∀ θ : ℝ, 1 ≤ Qreal c (Abar s) θ)
    (hsign : (NAffineBox 64 cb AWindowBox RWindowBox).2 < 0) :
    Nperiod c s < 0 := by
  have h := NAffineBox_sound (N := 64) (by norm_num) hcb
    (AWindowBox_sound hs) (RWindowBox_sound hs) hAc hc1 ((Rbar_window_lower hs).le) (fun j hj θ hθ => hQ θ)
  exact h.2.trans_lt (qval_lt_of_int hsign)

/-- Mean-value Lipschitz bound from a derivative bound. -/
lemma abs_sub_le_of_deriv_bound {f f' : ℝ → ℝ} {l u M : ℝ} (hlu : l ≤ u)
    (hcont : ContinuousOn f (Icc l u))
    (hder : ∀ x ∈ Ioo l u, HasDerivAt f (f' x) x)
    (hM : ∀ x ∈ Icc l u, |f' x| ≤ M) :
    ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, |f x - f y| ≤ M * |x - y| := by
  have main : ∀ x y, x ∈ Icc l u → y ∈ Icc l u → x < y →
      |f x - f y| ≤ M * |x - y| := by
    intro x y hx hy hxy
    have hcontxy : ContinuousOn f (Icc x y) :=
      hcont.mono (fun z hz => ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩)
    have hderxy : ∀ z ∈ Ioo x y, HasDerivAt f (f' z) z :=
      fun z hz => hder z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' hxy hcontxy hderxy
    have hMξ : |f' ξ| ≤ M :=
      hM ξ ⟨le_trans hx.1 (le_of_lt hξ.1), le_trans (le_of_lt hξ.2) hy.2⟩
    have hslope : f y - f x = f' ξ * (y - x) := by
      rw [hξeq]; field_simp [sub_ne_zero.mpr hxy.ne']
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have habs : |f x - f y| = |f' ξ| * (y - x) := by
      rw [abs_sub_comm, hslope, abs_mul, abs_of_pos hpos]
    calc |f x - f y| = |f' ξ| * (y - x) := habs
      _ ≤ M * (y - x) := mul_le_mul_of_nonneg_right hMξ hpos.le
      _ = M * |x - y| := by
        rw [abs_sub_comm, abs_of_pos hpos]
  intro x hx y hy
  rcases eq_or_ne x y with hxy | hxy
  · subst y; simp
  · rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact main x y hx hy hlt
    · have h := main y x hy hx hgt
      rwa [abs_sub_comm, abs_sub_comm y x] at h

/-- Midpoint + Lipschitz sign propagation for `Nperiod`.  `M` is a rational
Lipschitz bound on the cell. -/
lemma Nperiod_neg_of_mid {s m l u M : ℝ} (hlumem : l ≤ u) (hmem : m ∈ Icc l u)
    (hM0 : 0 ≤ M)
    (hcont : ContinuousOn (fun z : ℝ => Nperiod z s) (Icc l u))
    (hder : ∀ x ∈ Ioo l u, HasDerivAt (fun z => Nperiod z s) (Nderiv x s) x)
    (hDerivAbs : ∀ x ∈ Icc l u, |Nderiv x s| ≤ M)
    (hm : Nperiod m s + M * max (m - l) (u - m) < 0) :
    ∀ c ∈ Icc l u, Nperiod c s < 0 := by
  intro c hc
  have hlip := abs_sub_le_of_deriv_bound hlumem hcont hder hDerivAbs c hc m hmem
  have hdist : |c - m| ≤ max (m - l) (u - m) := by
    rw [abs_le]
    constructor
    · have := hc.1; have := hmem.2
      have h1 : m - l ≤ max (m - l) (u - m) := le_max_left _ _
      linarith
    · have := hc.2; have := hmem.1
      have h2 : u - m ≤ max (m - l) (u - m) := le_max_right _ _
      linarith
  have hle : M * |c - m| ≤ M * max (m - l) (u - m) :=
    mul_le_mul_of_nonneg_left hdist hM0
  have hupper : Nperiod c s - Nperiod m s ≤ M * |c - m| :=
    (abs_le.mp hlip).2
  linarith

end CD005Scalar
