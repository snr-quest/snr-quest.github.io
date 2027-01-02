import WindowCellFacts
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

open CD005Interval

lemma qval_neg_one512 : qval (-(2199023255552 : Int)) = -((1 : ℝ) / 512) := by
  unfold qval RSCALE
  norm_num [SCALE]

lemma qval_one256 : qval (4398046511104 : Int) = (1 : ℝ) / 256 := by
  unfold qval RSCALE
  norm_num [SCALE]

lemma qval_lt_of_lt_int {a b : Int} (h : a < b) : qval a < qval b := by
  have hle : a + 1 ≤ b := by omega
  have hm := qval_mono_int hle
  have hpos : 0 < qval (1 : Int) := qval_gt_of_int (by norm_num)
  have hadd : qval (a + 1) = qval a + qval (1 : Int) := qval_add a 1
  rw [hadd] at hm
  linarith

lemma one_le_Qreal_of_gap1 (c A θ : ℝ) (hc : c < -1) (hgap : 1 ≤ c - A) :
    1 ≤ Qreal c A θ := by
  have hu : 0 ≤ -1 - c := by linarith
  have hy0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have h1 : 1 ≤ c - A + (-1 - c) * Real.sin θ ^ 2 := by
    nlinarith [mul_nonneg hu hy0]
  have h2 : 2 ≤ 2 + (-1 - c) * Real.cos θ ^ 2 := by
    have := mul_nonneg hu (sq_nonneg (Real.cos θ))
    linarith
  have hcossq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hQ : Qreal c A θ =
      (c - A + (-1 - c) * Real.sin θ ^ 2) * (2 + (-1 - c) * Real.cos θ ^ 2) := by
    unfold Qreal
    rw [hcossq]
    ring
  rw [hQ]
  nlinarith [h1, h2]

lemma Nderiv_neg_cell {l u q : Int} {s x : ℝ} (hs : s ∈ Icc sLo sHi) (hq : 0 < q)
    (hsign : (NdAffineBox 32 (cellBox l u q) AWindowBox RWindowBox).2 < 0)
    (hx : ((l : ℝ) / q) ≤ x ∧ x ≤ ((u : ℝ) / q))
    (hA : Abar s < x) (hx1 : x < -1) (hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ) :
    Nderiv x s < 0 :=
  Nderiv_neg_of_box (N := 32) (by norm_num) hs hA hx1 (cellBox_sound hq hx) hQ hsign

lemma Nderiv_neg_cell64 {l u q : Int} {s x : ℝ} (hs : s ∈ Icc sLo sHi) (hq : 0 < q)
    (hsign : (NdAffineBox 64 (cellBox l u q) AWindowBox RWindowBox).2 < 0)
    (hx : ((l : ℝ) / q) ≤ x ∧ x ≤ ((u : ℝ) / q))
    (hA : Abar s < x) (hx1 : x < -1) (hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ) :
    Nderiv x s < 0 :=
  Nderiv_neg_of_box (N := 64) (by norm_num) hs hA hx1 (cellBox_sound hq hx) hQ hsign

lemma Nderiv_pos_cell {l u q : Int} {s x : ℝ} (hs : s ∈ Icc sLo sHi) (hq : 0 < q)
    (hsign : 0 < (NdAffineBox 32 (cellBox l u q) AWindowBox RWindowBox).1)
    (hx : ((l : ℝ) / q) ≤ x ∧ x ≤ ((u : ℝ) / q))
    (hA : Abar s < x) (hx1 : x < -1) (hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ) :
    0 < Nderiv x s :=
  Nderiv_pos_of_box (N := 32) (by norm_num) hs hA hx1 (cellBox_sound hq hx) hQ hsign

lemma Nderiv_pos_cell64 {l u q : Int} {s x : ℝ} (hs : s ∈ Icc sLo sHi) (hq : 0 < q)
    (hsign : 0 < (NdAffineBox 64 (cellBox l u q) AWindowBox RWindowBox).1)
    (hx : ((l : ℝ) / q) ≤ x ∧ x ≤ ((u : ℝ) / q))
    (hA : Abar s < x) (hx1 : x < -1) (hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ) :
    0 < Nderiv x s :=
  Nderiv_pos_of_box (N := 64) (by norm_num) hs hA hx1 (cellBox_sound hq hx) hQ hsign

lemma strictAntiOn_Nperiod_of_nd {s a b : ℝ} (hs : s ∈ Icc sLo sHi) (hab : a < b)
    (hA : Abar s < a) (hb : b < -1) (hR : 1 < Rbar s)
    (hnd : ∀ x ∈ Ioo a b, Nderiv x s < 0) :
    StrictAntiOn (fun z : ℝ => Nperiod z s) (Icc a b) := by
  have hcont : ContinuousOn (fun z : ℝ => Nperiod z s) (Icc a b) := by
    intro x hx
    have hxA : Abar s < x := lt_of_lt_of_le hA hx.1
    have hx1 : x < -1 := lt_of_le_of_lt hx.2 hb
    exact (hasDerivAt_Nperiod x s hxA hx1 hR).continuousAt.continuousWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x => Nderiv x s)
    (convex_Icc a b) hcont ?_ ?_
  · intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
    have hxA : Abar s < x := lt_trans hA hx'.1
    have hx1 : x < -1 := lt_trans hx'.2 hb
    exact (hasDerivAt_Nperiod x s hxA hx1 hR).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
    exact hnd x hx'

lemma strictMonoOn_Nperiod_of_pos {s a b : ℝ} (hs : s ∈ Icc sLo sHi) (hab : a < b)
    (hA : Abar s < a) (hb : b < -1) (hR : 1 < Rbar s)
    (hpos : ∀ x ∈ Ioo a b, 0 < Nderiv x s) :
    StrictMonoOn (fun z : ℝ => Nperiod z s) (Icc a b) := by
  have hcont : ContinuousOn (fun z : ℝ => Nperiod z s) (Icc a b) := by
    intro x hx
    have hxA : Abar s < x := lt_of_lt_of_le hA hx.1
    have hx1 : x < -1 := lt_of_le_of_lt hx.2 hb
    exact (hasDerivAt_Nperiod x s hxA hx1 hR).continuousAt.continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => Nderiv x s)
    (convex_Icc a b) hcont ?_ ?_
  · intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
    have hxA : Abar s < x := lt_trans hA hx'.1
    have hx1 : x < -1 := lt_trans hx'.2 hb
    exact (hasDerivAt_Nperiod x s hxA hx1 hR).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
    exact hpos x hx'

lemma Nderiv_bounds_of_cell {l u q : Int} {s x : ℝ} (hs : s ∈ Icc sLo sHi) (hq : 0 < q)
    (hx : ((l : ℝ) / q) ≤ x ∧ x ≤ ((u : ℝ) / q))
    (hA : Abar s < x) (hx1 : x < -1) (hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ) :
    qval (NdAffineBox 32 (cellBox l u q) AWindowBox RWindowBox).1 ≤ Nderiv x s ∧
      Nderiv x s ≤ qval (NdAffineBox 32 (cellBox l u q) AWindowBox RWindowBox).2 :=
  NdAffineBox_sound (N := 32) (by norm_num) (cellBox_sound hq hx)
    (AWindowBox_sound hs) (RWindowBox_sound hs) hA hx1 ((Rbar_window_lower hs).le)
    (fun j hj θ hθ => hQ θ)

lemma ndAbsLe_abs {l u q : Int} (h : ndAbsLe l u q = true) {s x : ℝ}
    (hs : s ∈ Icc sLo sHi) (hq : 0 < q)
    (hx : ((l : ℝ) / q) ≤ x ∧ x ≤ ((u : ℝ) / q))
    (hA : Abar s < x) (hx1 : x < -1) (hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ) :
    |Nderiv x s| ≤ (1 : ℝ) / 256 := by
  have hp : -(4398046511104 : Int) ≤ (NdAffineBox 32 (cellBox l u q) AWindowBox RWindowBox).1 ∧
      (NdAffineBox 32 (cellBox l u q) AWindowBox RWindowBox).2 ≤ (4398046511104 : Int) := by
    have hh := h
    simp only [ndAbsLe] at hh
    exact of_decide_eq_true hh
  have hb := Nderiv_bounds_of_cell hs hq hx hA hx1 hQ
  have hlo : -((1 : ℝ) / 256) ≤ qval (NdAffineBox 32 (cellBox l u q) AWindowBox RWindowBox).1 := by
    have h1 := qval_mono_int hp.1
    rw [qval_neg, qval_one256] at h1
    linarith
  have hhi : qval (NdAffineBox 32 (cellBox l u q) AWindowBox RWindowBox).2 ≤ (1 : ℝ) / 256 := by
    have h1 := qval_mono_int hp.2
    rw [qval_one256] at h1
    exact h1
  exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩


lemma nd_neg_I1a {s : ℝ} (hs : s ∈ Icc sLo sHi) {x : ℝ} (hx : x ∈ Ioo ((((-1209 : Int) : ℝ) / 20)) ((-(60 : ℝ)))) (hgap56 : (1 : ℝ) / 56 ≤ x - Abar s) :
    Nderiv x s < 0 := by
  have hA : Abar s < x := by have h := (Abar_window_tight hs).2; linarith [hx.1]
  have hx1 : x < -1 := by linarith [hx.2]
  have hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ := fun θ =>
    one_le_Qreal_of_gap56 x (Abar s) θ hx1 (by linarith [hx.2]) hgap56
  have hxcell : (((-1209 : Int) : ℝ) / 20) ≤ x ∧ x ≤ (((-1200 : Int) : ℝ) / 20) := by
    constructor <;> norm_num <;> linarith [hx.1, hx.2]
  exact Nderiv_neg_cell hs (by norm_num) (nd_neg_I1_0) hxcell hA hx1 hQ

lemma nd_neg_I1rest {s : ℝ} (hs : s ∈ Icc sLo sHi) {x : ℝ} (hx : x ∈ Ioo ((-(60 : ℝ))) ((-(115 : ℝ) / 2))) :
    Nderiv x s < 0 := by
  have hA : Abar s < x := by have h := (Abar_window_tight hs).2; linarith [hx.1]
  have hx1 : x < -1 := by linarith [hx.2]
  have hgap56 : (1 : ℝ) / 56 ≤ x - Abar s := by
    have h := (Abar_window_tight hs).2; linarith [hx.1]
  have hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ := fun θ =>
    one_le_Qreal_of_gap56 x (Abar s) θ hx1 (by linarith [hx.2]) hgap56
  by_cases hle0 : x ≤ (((-1190 : Int) : ℝ) / 20)
  · have hxcell : (((-1200 : Int) : ℝ) / 20) ≤ x ∧ x ≤ (((-1190 : Int) : ℝ) / 20) := by
      constructor <;> norm_num <;> linarith [hx.1, hle0]
    exact Nderiv_neg_cell hs (by norm_num) (nd_neg_I1_1) hxcell hA hx1 hQ
  ·
    by_cases hle1 : x ≤ (((-1180 : Int) : ℝ) / 20)
    · have hxcell : (((-1190 : Int) : ℝ) / 20) ≤ x ∧ x ≤ (((-1180 : Int) : ℝ) / 20) := by
        constructor
        · norm_num; linarith [not_le.mp hle0]
        · norm_num; linarith [hle1]
      exact Nderiv_neg_cell hs (by norm_num) (nd_neg_I1_2) hxcell hA hx1 hQ
    ·
      by_cases hle2 : x ≤ (((-1170 : Int) : ℝ) / 20)
      · have hxcell : (((-1180 : Int) : ℝ) / 20) ≤ x ∧ x ≤ (((-1170 : Int) : ℝ) / 20) := by
          constructor
          · norm_num; linarith [not_le.mp hle1]
          · norm_num; linarith [hle2]
        exact Nderiv_neg_cell hs (by norm_num) (nd_neg_I1_3) hxcell hA hx1 hQ
      ·
        by_cases hle3 : x ≤ (((-1160 : Int) : ℝ) / 20)
        · have hxcell : (((-1170 : Int) : ℝ) / 20) ≤ x ∧ x ≤ (((-1160 : Int) : ℝ) / 20) := by
            constructor
            · norm_num; linarith [not_le.mp hle2]
            · norm_num; linarith [hle3]
          exact Nderiv_neg_cell hs (by norm_num) (nd_neg_I1_4) hxcell hA hx1 hQ
        ·
          have hxcell : (((-1160 : Int) : ℝ) / 20) ≤ x ∧ x ≤ (((-1150 : Int) : ℝ) / 20) := by
            constructor
            · norm_num; linarith [not_le.mp hle3]
            · norm_num; linarith [hx.2]
          exact Nderiv_neg_cell hs (by norm_num) (nd_neg_I1_5) hxcell hA hx1 hQ

lemma nd_neg_Lregion {s : ℝ} (hs : s ∈ Icc sLo sHi) {x : ℝ} (hx : x ∈ Ioo ((((-566 : Int) : ℝ) / 10)) ((-(50 : ℝ)))) :
    Nderiv x s < 0 := by
  have hA : Abar s < x := by have h := (Abar_window_tight hs).2; linarith [hx.1]
  have hx1 : x < -1 := by linarith [hx.2]
  have hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ := fun θ =>
    one_le_Qreal_of_gap1 x (Abar s) θ hx1 (by have h := (Abar_window_tight hs).2; linarith [hx.1])
  by_cases hle0 : x ≤ (((-560 : Int) : ℝ) / 10)
  · have hxcell : (((-566 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-560 : Int) : ℝ) / 10) := by
      constructor <;> norm_num <;> linarith [hx.1, hle0]
    exact Nderiv_neg_cell hs (by norm_num) (nd_neg_L_0) hxcell hA hx1 hQ
  ·
    by_cases hle1 : x ≤ (((-555 : Int) : ℝ) / 10)
    · have hxcell : (((-560 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-555 : Int) : ℝ) / 10) := by
        constructor
        · norm_num; linarith [not_le.mp hle0]
        · norm_num; linarith [hle1]
      exact Nderiv_neg_cell hs (by norm_num) (nd_neg_L_1) hxcell hA hx1 hQ
    ·
      by_cases hle2 : x ≤ (((-550 : Int) : ℝ) / 10)
      · have hxcell : (((-555 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-550 : Int) : ℝ) / 10) := by
          constructor
          · norm_num; linarith [not_le.mp hle1]
          · norm_num; linarith [hle2]
        exact Nderiv_neg_cell hs (by norm_num) (nd_neg_L_2) hxcell hA hx1 hQ
      ·
        by_cases hle3 : x ≤ (((-545 : Int) : ℝ) / 10)
        · have hxcell : (((-550 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-545 : Int) : ℝ) / 10) := by
            constructor
            · norm_num; linarith [not_le.mp hle2]
            · norm_num; linarith [hle3]
          exact Nderiv_neg_cell hs (by norm_num) (nd_neg_L_3) hxcell hA hx1 hQ
        ·
          by_cases hle4 : x ≤ (((-540 : Int) : ℝ) / 10)
          · have hxcell : (((-545 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-540 : Int) : ℝ) / 10) := by
              constructor
              · norm_num; linarith [not_le.mp hle3]
              · norm_num; linarith [hle4]
            exact Nderiv_neg_cell hs (by norm_num) (nd_neg_L_4) hxcell hA hx1 hQ
          ·
            by_cases hle5 : x ≤ (((-535 : Int) : ℝ) / 10)
            · have hxcell : (((-540 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-535 : Int) : ℝ) / 10) := by
                constructor
                · norm_num; linarith [not_le.mp hle4]
                · norm_num; linarith [hle5]
              exact Nderiv_neg_cell hs (by norm_num) (nd_neg_L_5) hxcell hA hx1 hQ
            ·
              by_cases hle6 : x ≤ (((-530 : Int) : ℝ) / 10)
              · have hxcell : (((-535 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-530 : Int) : ℝ) / 10) := by
                  constructor
                  · norm_num; linarith [not_le.mp hle5]
                  · norm_num; linarith [hle6]
                exact Nderiv_neg_cell hs (by norm_num) (nd_neg_L_6) hxcell hA hx1 hQ
              ·
                by_cases hle7 : x ≤ (((-525 : Int) : ℝ) / 10)
                · have hxcell : (((-530 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-525 : Int) : ℝ) / 10) := by
                    constructor
                    · norm_num; linarith [not_le.mp hle6]
                    · norm_num; linarith [hle7]
                  exact Nderiv_neg_cell hs (by norm_num) (nd_neg_L_7) hxcell hA hx1 hQ
                ·
                  by_cases hle8 : x ≤ (((-520 : Int) : ℝ) / 10)
                  · have hxcell : (((-525 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-520 : Int) : ℝ) / 10) := by
                      constructor
                      · norm_num; linarith [not_le.mp hle7]
                      · norm_num; linarith [hle8]
                    exact Nderiv_neg_cell hs (by norm_num) (nd_neg_L_8) hxcell hA hx1 hQ
                  ·
                    by_cases hle9 : x ≤ (((-515 : Int) : ℝ) / 10)
                    · have hxcell : (((-520 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-515 : Int) : ℝ) / 10) := by
                        constructor
                        · norm_num; linarith [not_le.mp hle8]
                        · norm_num; linarith [hle9]
                      exact Nderiv_neg_cell hs (by norm_num) (nd_neg_L_9) hxcell hA hx1 hQ
                    ·
                      by_cases hle10 : x ≤ (((-510 : Int) : ℝ) / 10)
                      · have hxcell : (((-515 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-510 : Int) : ℝ) / 10) := by
                          constructor
                          · norm_num; linarith [not_le.mp hle9]
                          · norm_num; linarith [hle10]
                        exact Nderiv_neg_cell64 hs (by norm_num) (nd_neg_L_10) hxcell hA hx1 hQ
                      ·
                        by_cases hle11 : x ≤ (((-505 : Int) : ℝ) / 10)
                        · have hxcell : (((-510 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-505 : Int) : ℝ) / 10) := by
                            constructor
                            · norm_num; linarith [not_le.mp hle10]
                            · norm_num; linarith [hle11]
                          exact Nderiv_neg_cell64 hs (by norm_num) (nd_neg_L_11) hxcell hA hx1 hQ
                        ·
                          have hxcell : (((-505 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-500 : Int) : ℝ) / 10) := by
                            constructor
                            · norm_num; linarith [not_le.mp hle11]
                            · norm_num; linarith [hx.2]
                          exact Nderiv_neg_cell64 hs (by norm_num) (nd_neg_L_12) hxcell hA hx1 hQ

lemma nd_pos_Rregion {s : ℝ} (hs : s ∈ Icc sLo sHi) {x : ℝ} (hx : x ∈ Ioo ((-(15 : ℝ))) ((((-133 : Int) : ℝ) / 10))) :
    0 < Nderiv x s := by
  have hA : Abar s < x := by have h := (Abar_window_tight hs).2; linarith [hx.1]
  have hx1 : x < -1 := by linarith [hx.2]
  have hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ := fun θ =>
    one_le_Qreal_of_gap1 x (Abar s) θ hx1 (by have h := (Abar_window_tight hs).2; linarith [hx.1])
  by_cases hle0 : x ≤ (((-145 : Int) : ℝ) / 10)
  · have hxcell : (((-150 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-145 : Int) : ℝ) / 10) := by
      constructor <;> norm_num <;> linarith [hx.1, hle0]
    exact Nderiv_pos_cell hs (by norm_num) (nd_pos_R_0) hxcell hA hx1 hQ
  ·
    by_cases hle1 : x ≤ (((-140 : Int) : ℝ) / 10)
    · have hxcell : (((-145 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-140 : Int) : ℝ) / 10) := by
        constructor
        · norm_num; linarith [not_le.mp hle0]
        · norm_num; linarith [hle1]
      exact Nderiv_pos_cell hs (by norm_num) (nd_pos_R_1) hxcell hA hx1 hQ
    ·
      by_cases hle2 : x ≤ (((-135 : Int) : ℝ) / 10)
      · have hxcell : (((-140 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-135 : Int) : ℝ) / 10) := by
          constructor
          · norm_num; linarith [not_le.mp hle1]
          · norm_num; linarith [hle2]
        exact Nderiv_pos_cell hs (by norm_num) (nd_pos_R_2) hxcell hA hx1 hQ
      ·
        have hxcell : (((-135 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-133 : Int) : ℝ) / 10) := by
          constructor
          · norm_num; linarith [not_le.mp hle2]
          · norm_num; linarith [hx.2]
        exact Nderiv_pos_cell hs (by norm_num) (nd_pos_R_3) hxcell hA hx1 hQ

lemma nd_pos_I3region {s : ℝ} (hs : s ∈ Icc sLo sHi) {x : ℝ} (hx : x ∈ Ioo ((((-126 : Int) : ℝ) / 10)) ((-(5 : ℝ)))) :
    0 < Nderiv x s := by
  have hA : Abar s < x := by have h := (Abar_window_tight hs).2; linarith [hx.1]
  have hx1 : x < -1 := by linarith [hx.2]
  have hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ := fun θ =>
    one_le_Qreal_of_gap1 x (Abar s) θ hx1 (by have h := (Abar_window_tight hs).2; linarith [hx.1])
  by_cases hle0 : x ≤ (((-120 : Int) : ℝ) / 10)
  · have hxcell : (((-126 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-120 : Int) : ℝ) / 10) := by
      constructor <;> norm_num <;> linarith [hx.1, hle0]
    exact Nderiv_pos_cell64 hs (by norm_num) (nd_pos_I3_0) hxcell hA hx1 hQ
  ·
    by_cases hle1 : x ≤ (((-115 : Int) : ℝ) / 10)
    · have hxcell : (((-120 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-115 : Int) : ℝ) / 10) := by
        constructor
        · norm_num; linarith [not_le.mp hle0]
        · norm_num; linarith [hle1]
      exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_1) hxcell hA hx1 hQ
    ·
      by_cases hle2 : x ≤ (((-110 : Int) : ℝ) / 10)
      · have hxcell : (((-115 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-110 : Int) : ℝ) / 10) := by
          constructor
          · norm_num; linarith [not_le.mp hle1]
          · norm_num; linarith [hle2]
        exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_2) hxcell hA hx1 hQ
      ·
        by_cases hle3 : x ≤ (((-105 : Int) : ℝ) / 10)
        · have hxcell : (((-110 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-105 : Int) : ℝ) / 10) := by
            constructor
            · norm_num; linarith [not_le.mp hle2]
            · norm_num; linarith [hle3]
          exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_3) hxcell hA hx1 hQ
        ·
          by_cases hle4 : x ≤ (((-100 : Int) : ℝ) / 10)
          · have hxcell : (((-105 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-100 : Int) : ℝ) / 10) := by
              constructor
              · norm_num; linarith [not_le.mp hle3]
              · norm_num; linarith [hle4]
            exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_4) hxcell hA hx1 hQ
          ·
            by_cases hle5 : x ≤ (((-95 : Int) : ℝ) / 10)
            · have hxcell : (((-100 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-95 : Int) : ℝ) / 10) := by
                constructor
                · norm_num; linarith [not_le.mp hle4]
                · norm_num; linarith [hle5]
              exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_5) hxcell hA hx1 hQ
            ·
              by_cases hle6 : x ≤ (((-90 : Int) : ℝ) / 10)
              · have hxcell : (((-95 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-90 : Int) : ℝ) / 10) := by
                  constructor
                  · norm_num; linarith [not_le.mp hle5]
                  · norm_num; linarith [hle6]
                exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_6) hxcell hA hx1 hQ
              ·
                by_cases hle7 : x ≤ (((-85 : Int) : ℝ) / 10)
                · have hxcell : (((-90 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-85 : Int) : ℝ) / 10) := by
                    constructor
                    · norm_num; linarith [not_le.mp hle6]
                    · norm_num; linarith [hle7]
                  exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_7) hxcell hA hx1 hQ
                ·
                  by_cases hle8 : x ≤ (((-80 : Int) : ℝ) / 10)
                  · have hxcell : (((-85 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-80 : Int) : ℝ) / 10) := by
                      constructor
                      · norm_num; linarith [not_le.mp hle7]
                      · norm_num; linarith [hle8]
                    exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_8) hxcell hA hx1 hQ
                  ·
                    by_cases hle9 : x ≤ (((-75 : Int) : ℝ) / 10)
                    · have hxcell : (((-80 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-75 : Int) : ℝ) / 10) := by
                        constructor
                        · norm_num; linarith [not_le.mp hle8]
                        · norm_num; linarith [hle9]
                      exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_9) hxcell hA hx1 hQ
                    ·
                      by_cases hle10 : x ≤ (((-70 : Int) : ℝ) / 10)
                      · have hxcell : (((-75 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-70 : Int) : ℝ) / 10) := by
                          constructor
                          · norm_num; linarith [not_le.mp hle9]
                          · norm_num; linarith [hle10]
                        exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_10) hxcell hA hx1 hQ
                      ·
                        by_cases hle11 : x ≤ (((-65 : Int) : ℝ) / 10)
                        · have hxcell : (((-70 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-65 : Int) : ℝ) / 10) := by
                            constructor
                            · norm_num; linarith [not_le.mp hle10]
                            · norm_num; linarith [hle11]
                          exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_11) hxcell hA hx1 hQ
                        ·
                          by_cases hle12 : x ≤ (((-60 : Int) : ℝ) / 10)
                          · have hxcell : (((-65 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-60 : Int) : ℝ) / 10) := by
                              constructor
                              · norm_num; linarith [not_le.mp hle11]
                              · norm_num; linarith [hle12]
                            exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_12) hxcell hA hx1 hQ
                          ·
                            by_cases hle13 : x ≤ (((-55 : Int) : ℝ) / 10)
                            · have hxcell : (((-60 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-55 : Int) : ℝ) / 10) := by
                                constructor
                                · norm_num; linarith [not_le.mp hle12]
                                · norm_num; linarith [hle13]
                              exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_13) hxcell hA hx1 hQ
                            ·
                              have hxcell : (((-55 : Int) : ℝ) / 10) ≤ x ∧ x ≤ (((-50 : Int) : ℝ) / 10) := by
                                constructor
                                · norm_num; linarith [not_le.mp hle13]
                                · norm_num; linarith [hx.2]
                              exact Nderiv_pos_cell hs (by norm_num) (nd_pos_I3_14) hxcell hA hx1 hQ

lemma central_facts (k : Int) (h1 : -50 ≤ k) (h2 : k ≤ -16) :
    ndAbsLe (10 * k) (10 * k + 10) 10 = true ∧
      (NAffineBox 32 (ratBox (10 * k + 5) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by
  have hk : k = -50 ∨ k = -49 ∨ k = -48 ∨ k = -47 ∨ k = -46 ∨ k = -45 ∨ k = -44 ∨ k = -43 ∨
      k = -42 ∨ k = -41 ∨ k = -40 ∨ k = -39 ∨ k = -38 ∨ k = -37 ∨ k = -36 ∨ k = -35 ∨
      k = -34 ∨ k = -33 ∨ k = -32 ∨ k = -31 ∨ k = -30 ∨ k = -29 ∨ k = -28 ∨ k = -27 ∨
      k = -26 ∨ k = -25 ∨ k = -24 ∨ k = -23 ∨ k = -22 ∨ k = -21 ∨ k = -20 ∨ k = -19 ∨
      k = -18 ∨ k = -17 ∨ k = -16 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨nd_abs_C_0, n_mid_neg_C_0⟩
  · exact ⟨nd_abs_C_1, n_mid_neg_C_1⟩
  · exact ⟨nd_abs_C_2, n_mid_neg_C_2⟩
  · exact ⟨nd_abs_C_3, n_mid_neg_C_3⟩
  · exact ⟨nd_abs_C_4, n_mid_neg_C_4⟩
  · exact ⟨nd_abs_C_5, n_mid_neg_C_5⟩
  · exact ⟨nd_abs_C_6, n_mid_neg_C_6⟩
  · exact ⟨nd_abs_C_7, n_mid_neg_C_7⟩
  · exact ⟨nd_abs_C_8, n_mid_neg_C_8⟩
  · exact ⟨nd_abs_C_9, n_mid_neg_C_9⟩
  · exact ⟨nd_abs_C_10, n_mid_neg_C_10⟩
  · exact ⟨nd_abs_C_11, n_mid_neg_C_11⟩
  · exact ⟨nd_abs_C_12, n_mid_neg_C_12⟩
  · exact ⟨nd_abs_C_13, n_mid_neg_C_13⟩
  · exact ⟨nd_abs_C_14, n_mid_neg_C_14⟩
  · exact ⟨nd_abs_C_15, n_mid_neg_C_15⟩
  · exact ⟨nd_abs_C_16, n_mid_neg_C_16⟩
  · exact ⟨nd_abs_C_17, n_mid_neg_C_17⟩
  · exact ⟨nd_abs_C_18, n_mid_neg_C_18⟩
  · exact ⟨nd_abs_C_19, n_mid_neg_C_19⟩
  · exact ⟨nd_abs_C_20, n_mid_neg_C_20⟩
  · exact ⟨nd_abs_C_21, n_mid_neg_C_21⟩
  · exact ⟨nd_abs_C_22, n_mid_neg_C_22⟩
  · exact ⟨nd_abs_C_23, n_mid_neg_C_23⟩
  · exact ⟨nd_abs_C_24, n_mid_neg_C_24⟩
  · exact ⟨nd_abs_C_25, n_mid_neg_C_25⟩
  · exact ⟨nd_abs_C_26, n_mid_neg_C_26⟩
  · exact ⟨nd_abs_C_27, n_mid_neg_C_27⟩
  · exact ⟨nd_abs_C_28, n_mid_neg_C_28⟩
  · exact ⟨nd_abs_C_29, n_mid_neg_C_29⟩
  · exact ⟨nd_abs_C_30, n_mid_neg_C_30⟩
  · exact ⟨nd_abs_C_31, n_mid_neg_C_31⟩
  · exact ⟨nd_abs_C_32, n_mid_neg_C_32⟩
  · exact ⟨nd_abs_C_33, n_mid_neg_C_33⟩
  · exact ⟨nd_abs_C_34, n_mid_neg_C_34⟩


lemma central_cell_neg {s : ℝ} (hs : s ∈ Icc sLo sHi) {c : ℝ}
    (hc : c ∈ Icc (-(50 : ℝ)) (-(15 : ℝ))) : Nperiod c s < 0 := by
  have hR1 : 1 < Rbar s := one_lt_Rbar (window_mem_open hs).1 (window_mem_open hs).2
  have hAup : Abar s < -(603 : ℝ) / 10 := (Abar_window_tight hs).2
  set k : Int := if c = -15 then -16 else Int.floor c with hkdef
  have hk_bounds : -50 ≤ k ∧ k ≤ -16 := by
    by_cases h15 : c = -15
    · subst c; norm_num [hkdef]
    · have hclt : c < -15 := lt_of_le_of_ne hc.2 h15
      have hk_eq : k = Int.floor c := by simp [hkdef, h15]
      have hfloor_le : ((Int.floor c : Int) : ℝ) ≤ c := Int.floor_le c
      have hfloor_gt : c < ((Int.floor c : Int) : ℝ) + 1 := Int.lt_floor_add_one c
      constructor
      · have hreal : (-51 : ℝ) < (Int.floor c : ℝ) := by linarith [hc.1, hfloor_gt]
        have hint : (-51 : Int) < Int.floor c := by exact_mod_cast hreal
        omega
      · have hreal : (Int.floor c : ℝ) < -15 := lt_of_le_of_lt hfloor_le hclt
        have hint : Int.floor c < -15 := by exact_mod_cast hreal
        omega
  have hk_le_c : (k : ℝ) ≤ c := by
    by_cases h15 : c = -15
    · subst c; norm_num [hkdef]
    · have hk_eq : k = Int.floor c := by simp [hkdef, h15]
      rw [hk_eq]
      exact Int.floor_le c
  have hk_c_le : c ≤ (k : ℝ) + 1 := by
    by_cases h15 : c = -15
    · subst c; norm_num [hkdef]
    · have hk_eq : k = Int.floor c := by simp [hkdef, h15]
      rw [hk_eq]
      exact le_of_lt (Int.lt_floor_add_one c)
  have hfacts := central_facts k hk_bounds.1 hk_bounds.2
  have hndAbs : ndAbsLe (10 * k) (10 * k + 10) 10 = true := hfacts.1
  have hmid_int : (NAffineBox 32 (ratBox (10 * k + 5) 10) AWindowBox RWindowBox).2 <
      -(2199023255552 : Int) := hfacts.2
  let l : ℝ := (k : ℝ)
  let u : ℝ := (k : ℝ) + 1
  let m : ℝ := (k : ℝ) + 1 / 2
  have hlu : l ≤ u := by dsimp [l, u]; linarith
  have hmem : m ∈ Icc l u := by dsimp [l, u, m]; constructor <;> linarith
  have hc_bounds : c ∈ Icc l u := ⟨by dsimp [l]; exact hk_le_c, by dsimp [u]; exact hk_c_le⟩
  have hl50 : (-50 : ℝ) ≤ l := by dsimp [l]; exact_mod_cast hk_bounds.1
  have hu15 : u ≤ -15 := by
    dsimp [u]
    have : (k : ℝ) ≤ -16 := by exact_mod_cast hk_bounds.2
    linarith
  have hcont : ContinuousOn (fun z : ℝ => Nperiod z s) (Icc l u) := by
    intro x hx
    have hAx : Abar s < x := by linarith [hx.1, hl50]
    have hx1 : x < -1 := by linarith [hx.2, hu15]
    exact (hasDerivAt_Nperiod x s hAx hx1 hR1).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Ioo l u, HasDerivAt (fun z : ℝ => Nperiod z s) (Nderiv x s) x := by
    intro x hx
    have hAx : Abar s < x := by linarith [hx.1, hl50]
    have hx1 : x < -1 := by linarith [hx.2, hu15]
    exact hasDerivAt_Nperiod x s hAx hx1 hR1
  have hcellcast : ∀ x : ℝ, x ∈ Icc l u → ((10 * k : Int) : ℝ) / 10 ≤ x ∧ x ≤ ((10 * k + 10 : Int) : ℝ) / 10 := by
    intro x hx
    have h1 : ((10 * k : Int) : ℝ) / 10 = l := by dsimp [l]; push_cast; ring
    have h2 : ((10 * k + 10 : Int) : ℝ) / 10 = u := by dsimp [u]; push_cast; ring
    rw [h1, h2]; exact hx
  have hDerivAbs : ∀ x ∈ Icc l u, |Nderiv x s| ≤ (1 : ℝ) / 256 := by
    intro x hx
    have hAx : Abar s < x := by linarith [hx.1, hl50]
    have hx1 : x < -1 := by linarith [hx.2, hu15]
    have hQ : ∀ θ : ℝ, 1 ≤ Qreal x (Abar s) θ := fun θ =>
      one_le_Qreal_of_gap1 x (Abar s) θ hx1 (by linarith [hx.1, hl50, hAup])
    exact ndAbsLe_abs hndAbs hs (by norm_num) (hcellcast x hx) hAx hx1 hQ
  have hmval : ((10 * k + 5 : Int) : ℝ) / 10 = m := by dsimp [m]; push_cast; ring
  have hcb : Sound (ratBox (10 * k + 5) 10) m := by
    have h := ratBox_sound (p := 10 * k + 5) (q := 10) (by norm_num)
    convert h using 1
    dsimp [m]; push_cast; ring
  have hNA := NAffineBox_sound (N := 32) (by norm_num) (cb := ratBox (10 * k + 5) 10)
    (Ab := AWindowBox) (Rb := RWindowBox) (c := m) (s := s) hcb
    (AWindowBox_sound hs) (RWindowBox_sound hs)
    (by have hml : (-50 : ℝ) ≤ m := by dsimp [m]; linarith [hl50]
        linarith)
    (by have hmu : m ≤ -15 := by dsimp [m]; linarith [hu15]
        linarith)
    ((Rbar_window_lower hs).le)
    (fun j hj θ hθ => one_le_Qreal_of_gap1 m (Abar s) θ
      (by have hmu : m ≤ -15 := by dsimp [m]; linarith [hu15]
          linarith)
      (by have hml : (-50 : ℝ) ≤ m := by dsimp [m]; linarith [hl50]
          linarith))
  have hmidup : Nperiod m s ≤ qval (NAffineBox 32 (ratBox (10 * k + 5) 10) AWindowBox RWindowBox).2 := hNA.2
  have hqmid : qval (NAffineBox 32 (ratBox (10 * k + 5) 10) AWindowBox RWindowBox).2 < -((1 : ℝ) / 512) := by
    have h1 : qval (NAffineBox 32 (ratBox (10 * k + 5) 10) AWindowBox RWindowBox).2 <
        qval (-(2199023255552 : Int)) := qval_lt_of_lt_int hmid_int
    rwa [qval_neg_one512] at h1
  have hmmax : max (m - l) (u - m) = 1 / 2 := by
    dsimp [l, u, m]
    norm_num
  have hm : Nperiod m s + ((1 : ℝ) / 256) * max (m - l) (u - m) < 0 := by
    rw [hmmax]
    have : ((1 : ℝ) / 256) * (1 / 2) = 1 / 512 := by norm_num
    linarith
  exact Nperiod_neg_of_mid hlu hmem (by norm_num) hcont hder hDerivAbs hm c hc_bounds

lemma Nperiod_pos_left_region {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ∀ c : ℝ, Abar s < c → c ≤ -(575 : ℝ) / 10 → 0 < Nperiod c s := by
  intro c hAc hc
  have hR1 : 1 < Rbar s := one_lt_Rbar (window_mem_open hs).1 (window_mem_open hs).2
  have hAt := Abar_window_tight hs
  by_cases hδ : c - Abar s ≤ 1 / 56
  · exact Nperiod_pos_near_Abar hs hAc hδ
  have hgap : (1 : ℝ) / 56 < c - Abar s := lt_of_not_ge hδ
  have hN57 : 0 < Nperiod (-(575 : ℝ) / 10) s := by
    simpa [ratio] using windowStarLeft_pos hs
  have hmono60 : StrictAntiOn (fun z : ℝ => Nperiod z s) (Icc (-(60 : ℝ)) (-(575 : ℝ) / 10)) := by
    apply strictAntiOn_Nperiod_of_nd hs (by norm_num)
    · linarith [hAt.2]
    · norm_num
    · exact hR1
    · intro x hx
      exact nd_neg_I1rest hs ⟨hx.1, by linarith [hx.2]⟩
  have hN60pos : 0 < Nperiod (-(60 : ℝ)) s := by
    have hlt := hmono60 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (-(60 : ℝ)) < -(575 : ℝ) / 10)
    linarith
  by_cases hc60 : c ≤ -(60 : ℝ)
  · by_cases hceq : c = -(60 : ℝ)
    · rw [hceq]; exact hN60pos
    · have hclt : c < -(60 : ℝ) := lt_of_le_of_ne hc60 hceq
      have hcgt : -(1209 : ℝ) / 20 < c := by linarith [hAt.1]
      have hanti := strictAntiOn_Nperiod_of_nd hs (a := c) (b := -(60 : ℝ)) hclt hAc (by norm_num) hR1
        (fun x hx => nd_neg_I1a hs ⟨by linarith [hx.1, hcgt], hx.2⟩ (by linarith [hx.1, hgap]))
      have hlt := hanti ⟨le_rfl, hclt.le⟩ ⟨hclt.le, le_rfl⟩ hclt
      linarith
  · have hcge : -(60 : ℝ) ≤ c := le_of_not_ge hc60
    rcases lt_or_eq_of_le hc with hclt | hceq
    · have hlt := hmono60 ⟨hcge, hclt.le⟩ ⟨by norm_num, le_rfl⟩ hclt
      linarith
    · rw [hceq]; exact hN57

lemma Nperiod_neg_mid_region {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ∀ c : ℝ, -(566 : ℝ) / 10 ≤ c → c ≤ -(133 : ℝ) / 10 → Nperiod c s < 0 := by
  intro c hc1 hc2
  have hR1 : 1 < Rbar s := one_lt_Rbar (window_mem_open hs).1 (window_mem_open hs).2
  have hAt := Abar_window_tight hs
  by_cases h50 : c ≤ -(50 : ℝ)
  · have hanti := strictAntiOn_Nperiod_of_nd hs (a := -(566 : ℝ) / 10) (b := -(50 : ℝ))
      (by norm_num) (by linarith [hAt.2]) (by norm_num) hR1
      (fun x hx => nd_neg_Lregion hs hx)
    have hN566 : Nperiod (-(566 : ℝ) / 10) s < 0 := by
      simpa [ratio] using windowStarRight_neg hs
    rcases eq_or_lt_of_le hc1 with heq | hclt
    · rw [← heq]; exact hN566
    · have hlt := hanti ⟨le_rfl, by norm_num⟩ ⟨hclt.le, h50⟩ hclt
      linarith
  · have hc50 : -(50 : ℝ) ≤ c := le_of_not_ge h50
    by_cases h15 : c ≤ -(15 : ℝ)
    · by_cases hceq : c = -(15 : ℝ)
      · rw [hceq]; exact central_cell_neg hs ⟨by norm_num, le_rfl⟩
      · have hclt : c < -(15 : ℝ) := lt_of_le_of_ne h15 hceq
        exact central_cell_neg hs ⟨hc50, hclt.le⟩
    · have hc15 : -(15 : ℝ) ≤ c := le_of_not_ge h15
      have hmono := strictMonoOn_Nperiod_of_pos hs (a := -(15 : ℝ)) (b := -(133 : ℝ) / 10)
        (by norm_num) (by linarith [hAt.2]) (by norm_num) hR1
        (fun x hx => nd_pos_Rregion hs hx)
      have hN133 : Nperiod (-(133 : ℝ) / 10) s < 0 := by
        simpa [ratio] using windowMinLeft_neg hs
      rcases eq_or_lt_of_le hc2 with heq | hclt
      · rw [heq]; exact hN133
      · have hlt := hmono ⟨hc15, hclt.le⟩ ⟨by norm_num, le_rfl⟩ hclt
        linarith

lemma Nperiod_pos_right_region {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ∀ c : ℝ, -(126 : ℝ) / 10 ≤ c → c ≤ -(5 : ℝ) → 0 < Nperiod c s := by
  intro c hc1 hc2
  have hR1 : 1 < Rbar s := one_lt_Rbar (window_mem_open hs).1 (window_mem_open hs).2
  have hAt := Abar_window_tight hs
  have hmono := strictMonoOn_Nperiod_of_pos hs (a := -(126 : ℝ) / 10) (b := -(5 : ℝ))
    (by norm_num) (by linarith [hAt.2]) (by norm_num) hR1
    (fun x hx => nd_pos_I3region hs hx)
  have hN126 : 0 < Nperiod (-(126 : ℝ) / 10) s := by
    simpa [ratio] using windowMinRight_pos hs
  rcases eq_or_lt_of_le hc1 with heq | hclt
  · rw [← heq]; exact hN126
  · have hlt := hmono ⟨by norm_num, by norm_num⟩ ⟨hclt.le, hc2⟩ hclt
    linarith

theorem uniformNSigns : UniformNSigns := by
  intro s hs
  refine ⟨?_, ?_, ?_⟩
  · intro c hAc hc
    have hc' : c ≤ -(575 : ℝ) / 10 := by simpa [ratio] using hc
    exact Nperiod_pos_left_region hs c hAc hc'
  · intro c hc1 hc2
    have h1 : -(566 : ℝ) / 10 ≤ c := by simpa [ratio] using hc1
    have h2 : c ≤ -(133 : ℝ) / 10 := by simpa [ratio] using hc2
    exact Nperiod_neg_mid_region hs c h1 h2
  · intro c hc1 hc2
    have h1 : -(126 : ℝ) / 10 ≤ c := by simpa [ratio] using hc1
    exact Nperiod_pos_right_region hs c h1 hc2

end CD005Scalar
