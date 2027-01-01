import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Taylor
import NumericBasic
import Theta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

/-- Fixed-point binary scale `S = 2^50 = (2^25)^2`. -/
def SCALE : Int := 1125899906842624
def RSCALE : ℝ := (SCALE : ℝ)

lemma SCALE_pos : (0 : Int) < SCALE := by norm_num [SCALE]
lemma RSCALE_pos : 0 < RSCALE := by norm_num [RSCALE, SCALE]
lemma RSCALE_ne : RSCALE ≠ 0 := ne_of_gt RSCALE_pos
lemma RSCALE_eq_sq : ((33554432 : ℝ) ^ 2) = RSCALE := by norm_num [RSCALE, SCALE]

abbrev QBox := Int × Int

def qval (a : Int) : ℝ := (a : ℝ) / RSCALE

lemma qval_add (a b : Int) : qval (a + b) = qval a + qval b := by
  unfold qval; rw [Int.cast_add, add_div]

lemma qval_neg (a : Int) : qval (-a) = -qval a := by
  unfold qval; rw [Int.cast_neg, neg_div]

lemma qval_sub (a b : Int) : qval (a - b) = qval a - qval b := by
  unfold qval; rw [Int.cast_sub, sub_div]

lemma qval_zero : qval 0 = 0 := by simp [qval]

lemma qval_int_mul (n : Int) (a : Int) : qval (n * a) = (n : ℝ) * qval a := by
  unfold qval; rw [Int.cast_mul]; field_simp

def Sound (B : QBox) (x : ℝ) : Prop := qval B.1 ≤ x ∧ x ≤ qval B.2

lemma sound_mono {B : QBox} {x y : ℝ} (hB : Sound B y) (hxy : x = y) : Sound B x := by
  rw [hxy]; exact hB

def boxAdd (A B : QBox) : QBox := (A.1 + B.1, A.2 + B.2)
def boxNeg (A : QBox) : QBox := (-A.2, -A.1)
def boxSub (A B : QBox) : QBox := (A.1 - B.2, A.2 - B.1)

lemma boxAdd_sound {A B : QBox} {x y : ℝ} (hx : Sound A x) (hy : Sound B y) :
    Sound (boxAdd A B) (x + y) := by
  refine ⟨?_, ?_⟩
  · have h1 : qval (A.1 + B.1) = qval A.1 + qval B.1 := qval_add _ _
    dsimp [boxAdd]
    rw [h1]
    linarith [hx.1, hy.1]
  · have h1 : qval (A.2 + B.2) = qval A.2 + qval B.2 := qval_add _ _
    dsimp [boxAdd]
    rw [h1]
    linarith [hx.2, hy.2]

lemma boxNeg_sound {A : QBox} {x : ℝ} (hx : Sound A x) : Sound (boxNeg A) (-x) := by
  refine ⟨?_, ?_⟩
  · have h1 : qval (-A.2) = -qval A.2 := qval_neg A.2
    dsimp [boxNeg]
    rw [h1]
    linarith [hx.2]
  · have h1 : qval (-A.1) = -qval A.1 := qval_neg A.1
    dsimp [boxNeg]
    rw [h1]
    linarith [hx.1]

lemma boxSub_sound {A B : QBox} {x y : ℝ} (hx : Sound A x) (hy : Sound B y) :
    Sound (boxSub A B) (x - y) := by
  have := boxAdd_sound hx (boxNeg_sound hy)
  simpa [boxSub, boxAdd, boxNeg, qval_sub, sub_eq_add_neg] using this

/-- Minimum of four integer corners. -/
def min4I (a b c d : Int) : Int := min (min a b) (min c d)
def max4I (a b c d : Int) : Int := max (max a b) (max c d)

lemma min4I_le_left (a b c d : Int) : min4I a b c d ≤ a :=
  le_trans (min_le_left _ _) (min_le_left _ _)
lemma min4I_le_right (a b c d : Int) : min4I a b c d ≤ b :=
  le_trans (min_le_left _ _) (min_le_right _ _)
lemma min4I_le_third (a b c d : Int) : min4I a b c d ≤ c :=
  le_trans (min_le_right _ _) (min_le_left _ _)
lemma min4I_le_fourth (a b c d : Int) : min4I a b c d ≤ d :=
  le_trans (min_le_right _ _) (min_le_right _ _)
lemma le_max4I_left (a b c d : Int) : a ≤ max4I a b c d :=
  le_trans (le_max_left _ _) (le_max_left _ _)
lemma le_max4I_right (a b c d : Int) : b ≤ max4I a b c d :=
  le_trans (le_max_right _ _) (le_max_left _ _)
lemma le_max4I_third (a b c d : Int) : c ≤ max4I a b c d :=
  le_trans (le_max_left _ _) (le_max_right _ _)
lemma le_max4I_fourth (a b c d : Int) : d ≤ max4I a b c d :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Real bilinear corner bound (corner order `ac, bc, ad, bd`). -/
lemma real_mul_corner_upper {a b c d x y : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    x * y ≤ max (max (a * c) (b * c)) (max (a * d) (b * d)) := by
  have hxstep : x * y ≤ max (x * c) (x * d) := by
    rcases le_total 0 x with hx | hx
    · exact (mul_le_mul_of_nonneg_left hd hx).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hc hx).trans (le_max_left _ _)
  have hc1 : x * c ≤ max (max (a * c) (b * c)) (max (a * d) (b * d)) := by
    rcases le_total 0 c with hcpos | hcneg
    · exact (mul_le_mul_of_nonneg_right hb hcpos).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · exact (mul_le_mul_of_nonpos_right ha hcneg).trans
        ((le_max_left _ _).trans (le_max_left _ _))
  have hc2 : x * d ≤ max (max (a * c) (b * c)) (max (a * d) (b * d)) := by
    rcases le_total 0 d with hdpos | hdneg
    · exact (mul_le_mul_of_nonneg_right hb hdpos).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact (mul_le_mul_of_nonpos_right ha hdneg).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  exact hxstep.trans (max_le hc1 hc2)

lemma real_mul_corner_lower {a b c d x y : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    min (min (a * c) (b * c)) (min (a * d) (b * d)) ≤ x * y := by
  have hxstep : min (x * c) (x * d) ≤ x * y := by
    rcases le_total 0 x with hx | hx
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hc hx)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hd hx)
  have hc1 : min (min (a * c) (b * c)) (min (a * d) (b * d)) ≤ x * c := by
    rcases le_total 0 c with hcpos | hcneg
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans
        (mul_le_mul_of_nonneg_right ha hcpos)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans
        (mul_le_mul_of_nonpos_right hb hcneg)
  have hc2 : min (min (a * c) (b * c)) (min (a * d) (b * d)) ≤ x * d := by
    rcases le_total 0 d with hdpos | hdneg
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (mul_le_mul_of_nonneg_right ha hdpos)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        (mul_le_mul_of_nonpos_right hb hdneg)
  exact (le_min hc1 hc2).trans hxstep

/-- Floor division bounds in scaled real form. -/
lemma floor_div_le (n : Int) : qval (n / SCALE) ≤ (n : ℝ) / (RSCALE ^ 2) := by
  have hmul : (n / SCALE) * SCALE ≤ n := Int.ediv_mul_le n (Int.ne_of_gt SCALE_pos)
  have hmulR : ((n / SCALE : Int) : ℝ) * RSCALE ≤ (n : ℝ) := by
    have h0 : ((n / SCALE : Int) : ℝ) * (SCALE : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
    simpa [RSCALE] using h0
  unfold qval
  rw [div_le_iff₀ RSCALE_pos]
  have hpow : (n : ℝ) / (RSCALE ^ 2) * RSCALE = (n : ℝ) / RSCALE := by
    field_simp [RSCALE_ne]
  rw [hpow]
  rw [le_div_iff₀ RSCALE_pos]
  linarith [hmulR]

lemma le_ceil_div (n : Int) : (n : ℝ) / (RSCALE ^ 2) ≤ qval (n / SCALE + 1) := by
  have hlt : n < (n / SCALE + 1) * SCALE := Int.lt_ediv_add_one_mul_self n SCALE_pos
  have hltR : (n : ℝ) < (((n / SCALE : Int) : ℝ) + 1) * RSCALE := by
    have h0 : (n : ℝ) < ((n / SCALE + 1 : Int) : ℝ) * (SCALE : ℝ) := by exact_mod_cast hlt
    have h1 : ((n / SCALE + 1 : Int) : ℝ) = ((n / SCALE : Int) : ℝ) + 1 := by push_cast; ring
    rw [h1] at h0
    simpa [RSCALE] using h0
  unfold qval
  rw [Int.cast_add, Int.cast_one]
  have h1 : 0 < RSCALE := RSCALE_pos
  have hsq : 0 < RSCALE ^ 2 := sq_pos_of_ne_zero RSCALE_ne
  rw [div_le_div_iff₀ hsq h1]
  have hm := mul_lt_mul_of_pos_right hltR h1
  nlinarith [hm]

lemma qval_scale_sq (n : Int) : (n : ℝ) / (RSCALE ^ 2) = qval n / RSCALE := by
  unfold qval
  field_simp [RSCALE_ne]

lemma qval_mono {a b : Int} (h : a ≤ b) : qval a ≤ qval b := by
  unfold qval
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt RSCALE_pos)

def boxMul (A B : QBox) : QBox :=
  let c1 := A.1 * B.1
  let c2 := A.2 * B.1
  let c3 := A.1 * B.2
  let c4 := A.2 * B.2
  let lo := min (min c1 c2) (min c3 c4)
  let hi := max (max c1 c2) (max c3 c4)
  (lo / SCALE, hi / SCALE + 1)

lemma boxMul_sound {A B : QBox} {x y : ℝ} (hx : Sound A x) (hy : Sound B y) :
    Sound (boxMul A B) (x * y) := by
  let c1 := A.1 * B.1
  let c2 := A.2 * B.1
  let c3 := A.1 * B.2
  let c4 := A.2 * B.2
  let lo := min (min c1 c2) (min c3 c4)
  let hi := max (max c1 c2) (max c3 c4)
  have hc1 : qval c1 / RSCALE = qval A.1 * qval B.1 := by
    dsimp [c1]; unfold qval; rw [Int.cast_mul]; field_simp [RSCALE_ne]
  have hc2 : qval c2 / RSCALE = qval A.2 * qval B.1 := by
    dsimp [c2]; unfold qval; rw [Int.cast_mul]; field_simp [RSCALE_ne]
  have hc3 : qval c3 / RSCALE = qval A.1 * qval B.2 := by
    dsimp [c3]; unfold qval; rw [Int.cast_mul]; field_simp [RSCALE_ne]
  have hc4 : qval c4 / RSCALE = qval A.2 * qval B.2 := by
    dsimp [c4]; unfold qval; rw [Int.cast_mul]; field_simp [RSCALE_ne]
  have hlo_le1 : (lo : ℝ) / (RSCALE ^ 2) ≤ qval A.1 * qval B.1 := by
    rw [qval_scale_sq, ← hc1]
    exact div_le_div_of_nonneg_right (qval_mono (le_trans (min_le_left _ _) (min_le_left _ _))) (le_of_lt RSCALE_pos)
  have hlo_le2 : (lo : ℝ) / (RSCALE ^ 2) ≤ qval A.2 * qval B.1 := by
    rw [qval_scale_sq, ← hc2]
    exact div_le_div_of_nonneg_right (qval_mono (le_trans (min_le_left _ _) (min_le_right _ _))) (le_of_lt RSCALE_pos)
  have hlo_le3 : (lo : ℝ) / (RSCALE ^ 2) ≤ qval A.1 * qval B.2 := by
    rw [qval_scale_sq, ← hc3]
    exact div_le_div_of_nonneg_right (qval_mono (le_trans (min_le_right _ _) (min_le_left _ _))) (le_of_lt RSCALE_pos)
  have hlo_le4 : (lo : ℝ) / (RSCALE ^ 2) ≤ qval A.2 * qval B.2 := by
    rw [qval_scale_sq, ← hc4]
    exact div_le_div_of_nonneg_right (qval_mono (le_trans (min_le_right _ _) (min_le_right _ _))) (le_of_lt RSCALE_pos)
  have hle1 : qval A.1 * qval B.1 ≤ (hi : ℝ) / (RSCALE ^ 2) := by
    rw [qval_scale_sq, ← hc1]
    exact div_le_div_of_nonneg_right (qval_mono (le_trans (le_max_left _ _) (le_max_left _ _))) (le_of_lt RSCALE_pos)
  have hle2 : qval A.2 * qval B.1 ≤ (hi : ℝ) / (RSCALE ^ 2) := by
    rw [qval_scale_sq, ← hc2]
    exact div_le_div_of_nonneg_right (qval_mono (le_trans (le_max_right _ _) (le_max_left _ _))) (le_of_lt RSCALE_pos)
  have hle3 : qval A.1 * qval B.2 ≤ (hi : ℝ) / (RSCALE ^ 2) := by
    rw [qval_scale_sq, ← hc3]
    exact div_le_div_of_nonneg_right (qval_mono (le_trans (le_max_left _ _) (le_max_right _ _))) (le_of_lt RSCALE_pos)
  have hle4 : qval A.2 * qval B.2 ≤ (hi : ℝ) / (RSCALE ^ 2) := by
    rw [qval_scale_sq, ← hc4]
    exact div_le_div_of_nonneg_right (qval_mono (le_trans (le_max_right _ _) (le_max_right _ _))) (le_of_lt RSCALE_pos)
  have hlow : (lo : ℝ) / (RSCALE ^ 2) ≤ x * y := by
    have hminle : min (min (qval A.1 * qval B.1) (qval A.2 * qval B.1))
        (min (qval A.1 * qval B.2) (qval A.2 * qval B.2)) =
        min (min (qval A.1 * qval B.1) (qval A.2 * qval B.1))
          (min (qval A.1 * qval B.2) (qval A.2 * qval B.2)) := rfl
    have hreal := real_mul_corner_lower (a := qval A.1) (b := qval A.2) (c := qval B.1) (d := qval B.2)
      (x := x) (y := y) hx.1 hx.2 hy.1 hy.2
    have hcorner_min : (lo : ℝ) / (RSCALE ^ 2) ≤
        min (min (qval A.1 * qval B.1) (qval A.2 * qval B.1))
          (min (qval A.1 * qval B.2) (qval A.2 * qval B.2)) := by
      apply le_min
      · apply le_min
        · exact hlo_le1
        · exact hlo_le2
      · apply le_min
        · exact hlo_le3
        · exact hlo_le4
    exact hcorner_min.trans hreal
  have hhigh : x * y ≤ (hi : ℝ) / (RSCALE ^ 2) := by
    have hreal := real_mul_corner_upper (a := qval A.1) (b := qval A.2) (c := qval B.1) (d := qval B.2)
      (x := x) (y := y) hx.1 hx.2 hy.1 hy.2
    have hcorner_max : max (max (qval A.1 * qval B.1) (qval A.2 * qval B.1))
          (max (qval A.1 * qval B.2) (qval A.2 * qval B.2)) ≤ (hi : ℝ) / (RSCALE ^ 2) := by
      apply max_le
      · apply max_le
        · exact hle1
        · exact hle2
      · apply max_le
        · exact hle3
        · exact hle4
    exact hreal.trans hcorner_max
  constructor
  · dsimp [boxMul]
    have h1 : qval (lo / SCALE) ≤ (lo : ℝ) / (RSCALE ^ 2) := floor_div_le lo
    have h2 : (lo : ℝ) / (RSCALE ^ 2) ≤ x * y := by simpa [qval_scale_sq] using hlow
    exact h1.trans h2
  · dsimp [boxMul]
    have h1 : x * y ≤ (hi : ℝ) / (RSCALE ^ 2) := by simpa [qval_scale_sq] using hhigh
    have h2 : (hi : ℝ) / (RSCALE ^ 2) ≤ qval (hi / SCALE + 1) := le_ceil_div hi
    exact h1.trans h2


def boxPoint (n : Int) : QBox := (n, n)

lemma boxPoint_sound (n : Int) : Sound (boxPoint n) (qval n) := by
  constructor <;> simp [boxPoint, Sound]

def boxConst (n : Int) : QBox := (n * SCALE, n * SCALE)

lemma boxConst_sound (n : Int) : Sound (boxConst n) (n : ℝ) := by
  have h : qval (n * SCALE) = n := by
    unfold qval
    rw [Int.cast_mul]
    have hS : (SCALE : ℝ) = RSCALE := rfl
    rw [hS]
    field_simp [RSCALE_ne]
  constructor <;> simp [boxConst, h]

def boxInvPos (A : QBox) : QBox :=
  ((SCALE * SCALE) / A.2, (SCALE * SCALE) / A.1 + 1)

lemma boxBoundOrder {A : QBox} {x : ℝ} (hx : Sound A x) : A.1 ≤ A.2 := by
  have hle : qval A.1 ≤ qval A.2 := le_trans hx.1 hx.2
  unfold qval at hle
  have hcross : (A.1 : ℝ) * RSCALE ≤ (A.2 : ℝ) * RSCALE := by
    have := (div_le_div_iff₀ RSCALE_pos RSCALE_pos).mp hle
    simpa using this
  have hR : ((A.1 : ℝ) ≤ (A.2 : ℝ)) := by nlinarith [hcross, RSCALE_pos]
  exact_mod_cast hR

lemma boxInvPos_sound {A : QBox} {x : ℝ} (hx : Sound A x) (hpos : 0 < A.1) :
    Sound (boxInvPos A) (1 / x) := by
  have hA1le : A.1 ≤ A.2 := boxBoundOrder hx
  have hA2pos : 0 < A.2 := lt_of_lt_of_le hpos hA1le
  have hA1Rpos : 0 < (A.1 : ℝ) := by exact_mod_cast hpos
  have hA2Rpos : 0 < (A.2 : ℝ) := by exact_mod_cast hA2pos
  have hA1qpos : 0 < qval A.1 := by
    unfold qval; exact div_pos hA1Rpos RSCALE_pos
  have hxpos : 0 < x := lt_of_lt_of_le hA1qpos hx.1
  have hcastS2 : ((SCALE * SCALE : Int) : ℝ) = RSCALE * RSCALE := by
    have hS : (SCALE : ℝ) = RSCALE := rfl
    rw [Int.cast_mul, hS]
  have hsqpos : 0 < RSCALE * RSCALE := mul_pos RSCALE_pos RSCALE_pos
  constructor
  · -- lower bound
    set q : Int := (SCALE * SCALE) / A.2
    have he := Int.ediv_mul_le (SCALE * SCALE) (Int.ne_of_gt hA2pos)
    have heR : ((q : Int) : ℝ) * ((A.2 : Int) : ℝ) ≤ RSCALE * RSCALE := by
      have hcast : ((q : Int) : ℝ) * ((A.2 : Int) : ℝ) ≤ ((SCALE * SCALE : Int) : ℝ) := by
        exact_mod_cast he
      rwa [hcastS2] at hcast
    have hqlo : qval q ≤ RSCALE / (A.2 : ℝ) := by
      unfold qval
      rw [div_le_div_iff₀ RSCALE_pos hA2Rpos]
      linarith [heR]
    have hinv : RSCALE / (A.2 : ℝ) ≤ 1 / x := by
      have hxA : RSCALE * x ≤ (A.2 : ℝ) := by
        have hxle : x ≤ (A.2 : ℝ) / RSCALE := hx.2
        have h1 := mul_le_mul_of_nonneg_left hxle (le_of_lt RSCALE_pos)
        rw [mul_div_cancel₀ _ RSCALE_ne] at h1
        exact h1
      rw [div_le_div_iff₀ hA2Rpos hxpos]
      linarith [hxA]
    exact hqlo.trans hinv
  · -- upper bound
    set p : Int := (SCALE * SCALE) / A.1
    have hlt := Int.lt_ediv_add_one_mul_self (SCALE * SCALE) hpos
    have hltR : RSCALE * RSCALE < (((p : Int) : ℝ) + 1) * (A.1 : ℝ) := by
      have hcast : ((SCALE * SCALE : Int) : ℝ) < ((p + 1 : Int) : ℝ) * ((A.1 : Int) : ℝ) := by
        exact_mod_cast hlt
      have h1 : ((p + 1 : Int) : ℝ) = ((p : Int) : ℝ) + 1 := by push_cast; ring
      rw [hcastS2, h1] at hcast
      exact hcast
    have hratio : RSCALE / (A.1 : ℝ) < (((p : Int) : ℝ) + 1) / RSCALE := by
      rw [div_lt_div_iff₀ hA1Rpos RSCALE_pos]
      -- cross product: RSCALE * RSCALE < ((p+1) * A.1)
      exact hltR
    have hinv : 1 / x ≤ RSCALE / (A.1 : ℝ) := by
      have hxA : RSCALE * x ≥ (A.1 : ℝ) := by
        have hxge : x ≥ (A.1 : ℝ) / RSCALE := hx.1
        have h1 := mul_le_mul_of_nonneg_left hxge (le_of_lt RSCALE_pos)
        have heq : RSCALE * ((A.1 : ℝ) / RSCALE) = (A.1 : ℝ) := by field_simp [RSCALE_ne]
        rwa [heq] at h1
      rw [div_le_div_iff₀ hxpos hA1Rpos]
      linarith [hxA]
    have hup : 1 / x ≤ qval (p + 1) := by
      unfold qval
      rw [Int.cast_add, Int.cast_one]
      exact hinv.trans hratio.le
    simpa [boxInvPos, p] using hup

def isqrtInt (n : Int) : Int := (Nat.sqrt n.toNat : Int)

def boxSqrtPos (A : QBox) : QBox :=
  (isqrtInt (A.1 * SCALE), isqrtInt (A.2 * SCALE) + 1)

lemma boxSqrtPos_sound {A : QBox} {x : ℝ} (hx : Sound A x) (hpos : 0 < A.1) :
    Sound (boxSqrtPos A) (Real.sqrt x) := by
  have hA1le : A.1 ≤ A.2 := boxBoundOrder hx
  have hA2pos : 0 < A.2 := lt_of_lt_of_le hpos hA1le
  have hA1Rpos : 0 < (A.1 : ℝ) := by exact_mod_cast hpos
  have hA2Rpos : 0 < (A.2 : ℝ) := by exact_mod_cast hA2pos
  have hA1qpos : 0 < qval A.1 := by
    unfold qval; exact div_pos hA1Rpos RSCALE_pos
  have hxpos : 0 < x := lt_of_lt_of_le hA1qpos hx.1
  have hkpos : 0 < RSCALE := RSCALE_pos
  have hSsq : ((33554432 : ℝ) ^ 2) = RSCALE := RSCALE_eq_sq
  constructor
  · -- lower
    set w : Int := isqrtInt (A.1 * SCALE)
    have hprod_nonneg : 0 ≤ A.1 * SCALE := mul_nonneg (le_of_lt hpos) (le_of_lt SCALE_pos)
    have hnat := Nat.sqrt_le (A.1 * SCALE).toNat
    have hint : w * w ≤ A.1 * SCALE := by
      have hw : w = (Nat.sqrt (A.1 * SCALE).toNat : Int) := rfl
      have hcast : ((Nat.sqrt (A.1 * SCALE).toNat : Nat) : Int) *
          ((Nat.sqrt (A.1 * SCALE).toNat : Nat) : Int) ≤
          (((A.1 * SCALE).toNat : Nat) : Int) := by
        exact_mod_cast hnat
      have hto : (((A.1 * SCALE).toNat : Nat) : Int) = A.1 * SCALE := by
        exact Int.toNat_of_nonneg hprod_nonneg
      rw [hto] at hcast
      simpa [w, isqrtInt, pow_two] using hcast
    have hw_nonneg : 0 ≤ w := by
      have : (0 : Int) ≤ (Nat.sqrt (A.1 * SCALE).toNat : Int) := Int.natCast_nonneg _
      simpa [w, isqrtInt] using this
    have hsqR : (qval w) ^ 2 ≤ qval A.1 := by
      have hmul : ((w * w : Int) : ℝ) ≤ ((A.1 * SCALE : Int) : ℝ) := by exact_mod_cast hint
      rw [Int.cast_mul] at hmul
      have hS : (SCALE : ℝ) = RSCALE := rfl
      rw [Int.cast_mul, hS] at hmul
      unfold qval
      have hwR : (w : ℝ) / RSCALE = (w : ℝ) / RSCALE := rfl
      have hmul2 : (w : ℝ) * (w : ℝ) / (RSCALE * RSCALE) ≤ (A.1 : ℝ) / RSCALE := by
        rw [div_le_iff₀ (mul_pos RSCALE_pos RSCALE_pos)]
        have := hmul
        field_simp [RSCALE_ne] at this ⊢
        nlinarith [RSCALE_pos]
      calc ((w : ℝ) / RSCALE) ^ 2 = (w : ℝ) * (w : ℝ) / (RSCALE * RSCALE) := by
            field_simp [RSCALE_ne]
        _ ≤ (A.1 : ℝ) / RSCALE := hmul2
    have hwq_nonneg : 0 ≤ qval w := by
      unfold qval
      exact div_nonneg (by exact_mod_cast hw_nonneg) (le_of_lt RSCALE_pos)
    have hlow : qval w ≤ Real.sqrt x := by
      have h1 : qval w ≤ Real.sqrt (qval A.1) := Real.le_sqrt_of_sq_le hsqR
      have h2 : Real.sqrt (qval A.1) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.1
      exact h1.trans h2
    simpa [boxSqrtPos, w, isqrtInt] using hlow
  · -- upper
    set w : Int := isqrtInt (A.2 * SCALE)
    have hprod_nonneg : 0 ≤ A.2 * SCALE := mul_nonneg (le_of_lt hA2pos) (le_of_lt SCALE_pos)
    have hnat := Nat.lt_succ_sqrt (A.2 * SCALE).toNat
    have hint : A.2 * SCALE < (w + 1) * (w + 1) := by
      have hw : w = (Nat.sqrt (A.2 * SCALE).toNat : Int) := rfl
      have hcast : (((A.2 * SCALE).toNat : Nat) : Int) <
          (((Nat.sqrt (A.2 * SCALE).toNat).succ : Nat) : Int) *
          (((Nat.sqrt (A.2 * SCALE).toNat).succ : Nat) : Int) := by
        exact_mod_cast hnat
      have hto : (((A.2 * SCALE).toNat : Nat) : Int) = A.2 * SCALE := by
        exact Int.toNat_of_nonneg hprod_nonneg
      rw [hto] at hcast
      simpa [w, isqrtInt, Nat.succ_eq_add_one, pow_two] using hcast
    have hsqR : qval A.2 ≤ (qval (w + 1)) ^ 2 := by
      have hmul : ((A.2 * SCALE : Int) : ℝ) ≤ (((w + 1) * (w + 1) : Int) : ℝ) := by exact_mod_cast hint.le
      have hS : (SCALE : ℝ) = RSCALE := rfl
      rw [Int.cast_mul, hS, Int.cast_mul] at hmul
      unfold qval
      rw [Int.cast_add, Int.cast_one]
      have hmul2 : (A.2 : ℝ) / RSCALE ≤ (((w : ℝ) + 1) * ((w : ℝ) + 1)) / (RSCALE * RSCALE) := by
        rw [div_le_div_iff₀ RSCALE_pos (mul_pos RSCALE_pos RSCALE_pos)]
        have hmul' : (A.2 : ℝ) * RSCALE ≤ ((w : ℝ) + 1) * ((w : ℝ) + 1) := by
          simpa [Int.cast_add, Int.cast_one] using hmul
        nlinarith [hmul', RSCALE_pos]
      calc (A.2 : ℝ) / RSCALE ≤ (((w : ℝ) + 1) * ((w : ℝ) + 1)) / (RSCALE * RSCALE) := hmul2
        _ = (((w : ℝ) + 1) / RSCALE) ^ 2 := by field_simp [RSCALE_ne]
    have hup : Real.sqrt x ≤ qval (w + 1) := by
      have h1 : Real.sqrt x ≤ Real.sqrt (qval A.2) := Real.sqrt_le_sqrt hx.2
      have h2 : Real.sqrt (qval A.2) ≤ qval (w + 1) := by
        rw [Real.sqrt_le_iff]
        refine ⟨?_, hsqR⟩
        unfold qval
        rw [Int.cast_add, Int.cast_one]
        have hw_nonneg : 0 ≤ w := by
          have : (0 : Int) ≤ (Nat.sqrt (A.2 * SCALE).toNat : Int) := Int.natCast_nonneg _
          simpa [w, isqrtInt] using this
        have hw1 : 0 ≤ (w : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_nonneg
          linarith
        exact div_nonneg hw1 (le_of_lt RSCALE_pos)
      exact h1.trans h2
    simpa [boxSqrtPos, w, isqrtInt] using hup


/-! ### Rational point boxes and fixed grid -/

def ratBox (p q : Int) : QBox :=
  let t := (p * SCALE) / q
  (t, t + 1)

lemma ratBox_sound {p q : Int} (hq : 0 < q) : Sound (ratBox p q) ((p : ℝ) / q) := by
  have ht1 : (ratBox p q).1 = (p * SCALE) / q := rfl
  have ht2 : (ratBox p q).2 = (p * SCALE) / q + 1 := rfl
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  constructor
  · rw [ht1]
    have he := Int.ediv_mul_le (p * SCALE) (Int.ne_of_gt hq)
    have heR : (((p * SCALE) / q : Int) : ℝ) * (q : ℝ) ≤ (p : ℝ) * RSCALE := by
      have hc : (((p * SCALE) / q : Int) : ℝ) * (q : ℝ) ≤ ((p * SCALE : Int) : ℝ) := by
        exact_mod_cast he
      have hS : (SCALE : ℝ) = RSCALE := rfl
      rw [Int.cast_mul, hS] at hc
      exact hc
    unfold qval
    rw [div_le_div_iff₀ RSCALE_pos hqR]
    linarith [heR]
  · rw [ht2]
    have he := Int.lt_ediv_add_one_mul_self (p * SCALE) hq
    have heR : (p : ℝ) * RSCALE < ((((p * SCALE) / q : Int) : ℝ) + 1) * (q : ℝ) := by
      have hc : ((p * SCALE : Int) : ℝ) <
          ((((p * SCALE) / q + 1 : Int)) : ℝ) * (q : ℝ) := by
        exact_mod_cast he
      have hS : (SCALE : ℝ) = RSCALE := rfl
      have h1 : ((((p * SCALE) / q + 1 : Int)) : ℝ) = (((p * SCALE) / q : Int) : ℝ) + 1 := by
        push_cast; ring
      rw [Int.cast_mul, hS, h1] at hc
      exact hc
    unfold qval
    rw [Int.cast_add, Int.cast_one, add_div]
    have hsplit : (((p * SCALE) / q : Int) : ℝ) / RSCALE + 1 / RSCALE =
        ((((p * SCALE) / q : Int) : ℝ) + 1) / RSCALE := by
      field_simp [RSCALE_ne]
    rw [hsplit]
    rw [div_le_div_iff₀ hqR RSCALE_pos]
    linarith [heR]

lemma ratBox_lo_nonneg {p q : Int} (hp : 0 ≤ p) (hq : 0 < q) : 0 ≤ (ratBox p q).1 := by
  dsimp [ratBox]
  apply Int.ediv_nonneg
  · exact mul_nonneg hp (le_of_lt SCALE_pos)
  · exact le_of_lt hq

/-- Rational interval box for `pL/qL ≤ pU/qU` with common positive denominator `q`. -/
def hBox (N : Nat) : QBox :=
  let q : Int := 2000000000 * (N : Int)
  (((3141592653 : Int) * SCALE) / q, ((3141592654 : Int) * SCALE) / q + 1)

lemma hBox_lo_div (N : Nat) : qval (hBox N).1 = qval (((3141592653 : Int) * SCALE) / (2000000000 * (N : Int))) := by
  rfl


lemma hBox_sound {N : Nat} (hN : 0 < N) : Sound (hBox N) (Real.pi / (2 * (N : ℝ))) := by
  let q : Int := 2000000000 * (N : Int)
  have hq : 0 < q := by
    dsimp [q]
    exact mul_pos (by norm_num) (by exact_mod_cast hN)
  have hqR : (q : ℝ) = 2000000000 * (N : ℝ) := by dsimp [q]; push_cast; ring
  let pL : Int := 3141592653
  let pU : Int := 3141592654
  have hlow := ratBox_sound (p := pL) (q := q) hq
  have hupp := ratBox_sound (p := pU) (q := q) hq
  have hlowval : ((pL : ℝ) / (q : ℝ)) = (3141592653 : ℝ) / (2000000000 * (N : ℝ)) := by
    rw [hqR]; dsimp [pL]; norm_num
  have huppval : ((pU : ℝ) / (q : ℝ)) = (3141592654 : ℝ) / (2000000000 * (N : ℝ)) := by
    rw [hqR]; dsimp [pU]; norm_num
  have hpi := pi_bounds
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  constructor
  · have hbox1 : (hBox N).1 = (ratBox pL q).1 := rfl
    rw [hbox1]
    have h1 : qval (ratBox pL q).1 ≤ (pL : ℝ) / (q : ℝ) := hlow.1
    rw [hlowval] at h1
    have h2 : (3141592653 : ℝ) / (2000000000 * (N : ℝ)) ≤ Real.pi / (2 * (N : ℝ)) := by
      have hpi' : (3141592653 : ℝ) < Real.pi * 1000000000 := by
        have hh := (div_lt_iff₀ (by norm_num : (0:ℝ) < 1000000000)).mp hpi.1
        linarith
      have hden : 0 < 2000000000 * (N : ℝ) := by positivity
      rw [div_le_div_iff₀ hden (by positivity)]
      have hm := mul_le_mul_of_nonneg_right hpi'.le (by positivity : (0:ℝ) ≤ 2 * (N : ℝ))
      nlinarith [hm, hNpos]
    exact h1.trans h2
  · have hbox2 : (hBox N).2 = (ratBox pU q).2 := rfl
    rw [hbox2]
    have h1 : ((pU : ℝ) / (q : ℝ)) ≤ qval (ratBox pU q).2 := hupp.2
    rw [huppval] at h1
    have h2 : Real.pi / (2 * (N : ℝ)) ≤ (3141592654 : ℝ) / (2000000000 * (N : ℝ)) := by
      have hpi' : Real.pi * 1000000000 < (3141592654 : ℝ) := by
        have hh := (lt_div_iff₀ (by norm_num : (0:ℝ) < 1000000000)).mp hpi.2
        linarith
      have hden : 0 < 2000000000 * (N : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) hden]
      have hm := mul_le_mul_of_nonneg_right hpi'.le (by positivity : (0:ℝ) ≤ 2 * (N : ℝ))
      nlinarith [hm, hNpos]
    exact h2.trans h1

lemma hBox_lo_nonneg {N : Nat} (hN : 0 < N) : 0 ≤ qval (hBox N).1 := by
  dsimp [hBox]
  unfold qval
  have hq : 0 < 2000000000 * (N : Int) := by
    exact mul_pos (by norm_num) (by exact_mod_cast hN)
  have hnum : 0 ≤ (3141592653 : Int) * SCALE := by
    exact mul_nonneg (by norm_num) (le_of_lt SCALE_pos)
  exact div_nonneg (by exact_mod_cast (Int.ediv_nonneg hnum (le_of_lt hq))) (le_of_lt RSCALE_pos)

lemma hBox_hi_le {N : Nat} (hN : 0 < N) :
    qval (hBox N).2 ≤ (3141592654 : ℝ) / (2000000000 * (N : ℝ)) + 1 / RSCALE := by
  let q : Int := 2000000000 * (N : Int)
  have hqpos : 0 < q := by dsimp [q]; exact mul_pos (by norm_num) (by exact_mod_cast hN)
  have hqR : (q : ℝ) = 2000000000 * (N : ℝ) := by dsimp [q]; push_cast; ring
  have hlow := ratBox_sound (p := 3141592654) (q := q) hqpos
  have hlowval : (((3141592654 : Int) : ℝ) / (q : ℝ)) =
      (3141592654 : ℝ) / (2000000000 * (N : ℝ)) := by
    rw [hqR]; norm_num
  have hval : qval (hBox N).2 = qval ((ratBox (3141592654) q).1) + 1 / RSCALE := by
    dsimp [hBox, ratBox, q]
    unfold qval
    rw [Int.cast_add, Int.cast_one, add_div]
  rw [hval]
  rw [hlowval] at hlow
  linarith [hlow.1]

/-! ### Grid of sine/cosine interval boxes -/

def powBox (A : QBox) : Nat → QBox
  | 0 => boxConst 1
  | k + 1 => boxMul (powBox A k) A

lemma powBox_sound {A : QBox} {x : ℝ} (hx : Sound A x) :
    ∀ k : Nat, Sound (powBox A k) (x ^ k) := by
  intro k
  induction k with
  | zero => simpa [powBox] using boxConst_sound (1 : Int)
  | succ k ih =>
      have h := boxMul_sound ih hx
      simpa [powBox, pow_succ] using h

def sinP2Box (L : Int) : QBox :=
  boxSub (boxPoint L) (boxMul (powBox (boxPoint L) 3) (ratBox 1 6))

lemma sinP2Box_sound (L : Int) : Sound (sinP2Box L) (sinPoly 2 (qval L)) := by
  have hpoly : sinPoly 2 (qval L) = qval L - (qval L) ^ 3 / 6 := by
    simp [sinPoly, Finset.sum_range_succ]
    ring
  rw [hpoly]
  have h1 := boxPoint_sound L
  have h3 := powBox_sound h1 3
  have h6 := ratBox_sound (p := 1) (q := 6) (by norm_num)
  have hm := boxMul_sound h3 h6
  have hsub := boxSub_sound h1 hm
  simpa [sinP2Box, div_eq_mul_inv] using hsub

def sinE2Box (L : Int) : QBox :=
  boxMul (powBox (boxPoint L) 5) (ratBox 1 24)

lemma sinE2Box_sound (L : Int) : Sound (sinE2Box L) (sinErr 2 (qval L)) := by
  have hpoly : sinErr 2 (qval L) = (qval L) ^ 5 / 24 := by
    simp [sinErr]; norm_num
  rw [hpoly]
  have h1 := boxPoint_sound L
  have h5 := powBox_sound h1 5
  have h24 := ratBox_sound (p := 1) (q := 24) (by norm_num)
  have hm := boxMul_sound h5 h24
  simpa [sinE2Box, div_eq_mul_inv] using hm

def cosP2Box (L : Int) : QBox :=
  boxAdd (boxSub (boxConst 1) (boxMul (powBox (boxPoint L) 2) (ratBox 1 2)))
    (boxMul (powBox (boxPoint L) 4) (ratBox 1 24))

lemma cosP2Box_sound (L : Int) : Sound (cosP2Box L) (cosPoly 2 (qval L)) := by
  have hpoly : cosPoly 2 (qval L) = 1 - (qval L) ^ 2 / 2 + (qval L) ^ 4 / 24 := by
    simp [cosPoly, Finset.sum_range_succ]
    ring
  rw [hpoly]
  have h1 := boxPoint_sound L
  have h2 := powBox_sound h1 2
  have h4 := powBox_sound h1 4
  have hc2 := ratBox_sound (p := 1) (q := 2) (by norm_num)
  have hc24 := ratBox_sound (p := 1) (q := 24) (by norm_num)
  have h22 := boxMul_sound h2 hc2
  have h44 := boxMul_sound h4 hc24
  have hsub := boxSub_sound (boxConst_sound (1 : Int)) h22
  have hadd := boxAdd_sound hsub h44
  simpa [cosP2Box, div_eq_mul_inv] using hadd

def cosE2Box (L : Int) : QBox :=
  boxMul (powBox (boxPoint L) 6) (ratBox 1 120)

lemma cosE2Box_sound (L : Int) : Sound (cosE2Box L) (cosErr 2 (qval L)) := by
  have hpoly : cosErr 2 (qval L) = (qval L) ^ 6 / 120 := by
    simp [cosErr]; norm_num
  rw [hpoly]
  have h1 := boxPoint_sound L
  have h6 := powBox_sound h1 6
  have h120 := ratBox_sound (p := 1) (q := 120) (by norm_num)
  have hm := boxMul_sound h6 h120
  simpa [cosE2Box, div_eq_mul_inv] using hm

def sinBaseBox (N : Nat) : QBox :=
  boxSub (sinP2Box (hBox N).1) (sinE2Box (hBox N).1)

def sinBaseUpperBox (N : Nat) : QBox :=
  boxAdd (sinP2Box (hBox N).2) (sinE2Box (hBox N).2)

def cosBaseBox (N : Nat) : QBox :=
  boxSub (cosP2Box (hBox N).2) (cosE2Box (hBox N).2)

def cosBaseUpperBox (N : Nat) : QBox :=
  boxAdd (cosP2Box (hBox N).1) (cosE2Box (hBox N).1)

lemma hBox_hi_le_pi_half {N : Nat} (hN : 2 ≤ N) : qval (hBox N).2 ≤ Real.pi / 2 := by
  have hNpos : 0 < N := by omega
  have h := hBox_hi_le hNpos
  have hpi := pi_bounds
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : (3141592654 : ℝ) / (2000000000 * (N : ℝ)) ≤ (3141592654 : ℝ) / 4000000000 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have h2 : (3141592654 : ℝ) / 4000000000 + 1 / RSCALE ≤ Real.pi / 2 := by
    have hRinv : 1 / RSCALE ≤ (1 : ℝ) / 1000000000 := by
      unfold RSCALE SCALE
      norm_num
    have hpi2 : (3141592654 : ℝ) / 4000000000 < Real.pi / 2 := by
      nlinarith [hpi.2]
    linarith
  linarith

lemma sinBase_lower {N : Nat} (hN : 2 ≤ N) :
    qval (sinBaseBox N).1 ≤ Real.sin (Real.pi / (2 * (N : ℝ))) := by
  have hNpos : 0 < N := by omega
  have hh := hBox_sound hNpos
  have hlo0 : 0 ≤ qval (hBox N).1 := hBox_lo_nonneg hNpos
  have hhi : qval (hBox N).2 ≤ Real.pi / 2 := hBox_hi_le_pi_half hN
  have hs := sin_interval_bounds (l := qval (hBox N).1) (u := qval (hBox N).2)
    (x := Real.pi / (2 * (N : ℝ))) hlo0 hh.1 hh.2 hhi 2
  have hbox := boxSub_sound (sinP2Box_sound (hBox N).1) (sinE2Box_sound (hBox N).1)
  exact hbox.1.trans hs.1

lemma sinBase_upper {N : Nat} (hN : 2 ≤ N) :
    Real.sin (Real.pi / (2 * (N : ℝ))) ≤ qval (sinBaseUpperBox N).2 := by
  have hNpos : 0 < N := by omega
  have hh := hBox_sound hNpos
  have hlo0 : 0 ≤ qval (hBox N).1 := hBox_lo_nonneg hNpos
  have hhi : qval (hBox N).2 ≤ Real.pi / 2 := hBox_hi_le_pi_half hN
  have hs := sin_interval_bounds (l := qval (hBox N).1) (u := qval (hBox N).2)
    (x := Real.pi / (2 * (N : ℝ))) hlo0 hh.1 hh.2 hhi 2
  have hbox := boxAdd_sound (sinP2Box_sound (hBox N).2) (sinE2Box_sound (hBox N).2)
  exact hs.2.trans hbox.2

lemma cosBase_lower {N : Nat} (hN : 2 ≤ N) :
    qval (cosBaseBox N).1 ≤ Real.cos (Real.pi / (2 * (N : ℝ))) := by
  have hNpos : 0 < N := by omega
  have hh := hBox_sound hNpos
  have hlo0 : 0 ≤ qval (hBox N).1 := hBox_lo_nonneg hNpos
  have hhi : qval (hBox N).2 ≤ Real.pi / 2 := hBox_hi_le_pi_half hN
  have hs := cos_interval_bounds (l := qval (hBox N).1) (u := qval (hBox N).2)
    (x := Real.pi / (2 * (N : ℝ))) hlo0 hh.1 hh.2 hhi 2
  have hbox := boxSub_sound (cosP2Box_sound (hBox N).2) (cosE2Box_sound (hBox N).2)
  exact hbox.1.trans hs.1

lemma cosBase_upper {N : Nat} (hN : 2 ≤ N) :
    Real.cos (Real.pi / (2 * (N : ℝ))) ≤ qval (cosBaseUpperBox N).2 := by
  have hNpos : 0 < N := by omega
  have hh := hBox_sound hNpos
  have hlo0 : 0 ≤ qval (hBox N).1 := hBox_lo_nonneg hNpos
  have hhi : qval (hBox N).2 ≤ Real.pi / 2 := hBox_hi_le_pi_half hN
  have hs := cos_interval_bounds (l := qval (hBox N).1) (u := qval (hBox N).2)
    (x := Real.pi / (2 * (N : ℝ))) hlo0 hh.1 hh.2 hhi 2
  have hbox := boxAdd_sound (cosP2Box_sound (hBox N).1) (cosE2Box_sound (hBox N).1)
  exact hs.2.trans hbox.2

def sinHBox (N : Nat) : QBox := ((sinBaseBox N).1, (sinBaseUpperBox N).2)
def cosHBox (N : Nat) : QBox := ((cosBaseBox N).1, (cosBaseUpperBox N).2)

lemma sinIntervalBox_sound {N : Nat} (hN : 2 ≤ N) :
    Sound ((sinBaseBox N).1, (sinBaseUpperBox N).2) (Real.sin (Real.pi / (2 * (N : ℝ)))) := by
  constructor
  · exact @sinBase_lower N hN
  · exact @sinBase_upper N hN

lemma cosIntervalBox_sound {N : Nat} (hN : 2 ≤ N) :
    Sound ((cosBaseBox N).1, (cosBaseUpperBox N).2) (Real.cos (Real.pi / (2 * (N : ℝ)))) := by
  constructor
  · exact @cosBase_lower N hN
  · exact @cosBase_upper N hN


/-! ### Trigonometric grid and moments -/

def trigStep (hsin hcos : QBox) (p : QBox × QBox) : QBox × QBox :=
  (boxAdd (boxMul p.1 hcos) (boxMul p.2 hsin),
   boxSub (boxMul p.2 hcos) (boxMul p.1 hsin))

def trigAt (hsin hcos : QBox) : Nat → QBox × QBox
  | 0 => (boxConst 0, boxConst 1)
  | j + 1 => trigStep hsin hcos (trigAt hsin hcos j)

lemma trigAt_sound {h0 : ℝ} {sh ch : QBox}
    (hsh : Sound sh (Real.sin h0)) (hch : Sound ch (Real.cos h0)) :
    ∀ j : Nat, Sound (trigAt sh ch j).1 (Real.sin ((j : ℝ) * h0)) ∧
      Sound (trigAt sh ch j).2 (Real.cos ((j : ℝ) * h0)) := by
  intro j
  induction j with
  | zero =>
      constructor
      · simpa [trigAt] using boxConst_sound (0 : Int)
      · simpa [trigAt] using boxConst_sound (1 : Int)
  | succ j ih =>
      have hs : Sound (boxAdd (boxMul (trigAt sh ch j).1 ch)
          (boxMul (trigAt sh ch j).2 sh))
          (Real.sin ((j : ℝ) * h0) * Real.cos h0 + Real.cos ((j : ℝ) * h0) * Real.sin h0) :=
        boxAdd_sound (boxMul_sound ih.1 hch) (boxMul_sound ih.2 hsh)
      have hc : Sound (boxSub (boxMul (trigAt sh ch j).2 ch)
          (boxMul (trigAt sh ch j).1 sh))
          (Real.cos ((j : ℝ) * h0) * Real.cos h0 - Real.sin ((j : ℝ) * h0) * Real.sin h0) :=
        boxSub_sound (boxMul_sound ih.2 hch) (boxMul_sound ih.1 hsh)
      have hcast : ((j + 1 : Nat) : ℝ) * h0 = (j : ℝ) * h0 + h0 := by
        push_cast; ring
      constructor
      · rw [hcast, Real.sin_add]
        exact hs
      · rw [hcast, Real.cos_add]
        exact hc

def gridTrig (N j : Nat) : QBox × QBox :=
  trigAt ((sinBaseBox N).1, (sinBaseUpperBox N).2)
    ((cosBaseBox N).1, (cosBaseUpperBox N).2) j

lemma gridTrig_sound {N : Nat} (hN : 2 ≤ N) (j : Nat) :
    Sound (gridTrig N j).1 (Real.sin (Real.pi * (j : ℝ) / (2 * (N : ℝ)))) ∧
    Sound (gridTrig N j).2 (Real.cos (Real.pi * (j : ℝ) / (2 * (N : ℝ)))) := by
  have hsh : Sound ((sinBaseBox N).1, (sinBaseUpperBox N).2)
      (Real.sin (Real.pi / (2 * (N : ℝ)))) := sinIntervalBox_sound hN
  have hch : Sound ((cosBaseBox N).1, (cosBaseUpperBox N).2)
      (Real.cos (Real.pi / (2 * (N : ℝ)))) := cosIntervalBox_sound hN
  have h := trigAt_sound (h0 := Real.pi / (2 * (N : ℝ))) hsh hch j
  have heq : (j : ℝ) * (Real.pi / (2 * (N : ℝ))) =
      Real.pi * (j : ℝ) / (2 * (N : ℝ)) := by
    field_simp [show (2 * (N : ℝ)) ≠ 0 by positivity]
  simpa [gridTrig, heq] using h


/-! ### Antiderivatives of even sine powers and cell moment boxes -/

def antiSinEven : Nat → ℝ → ℝ
  | 0, θ => θ
  | k + 1, θ =>
      - (Real.sin θ ^ (2 * k + 1)) * Real.cos θ / (2 * ((k : ℝ) + 1)) +
        ((2 * k + 1 : ℝ) / (2 * ((k : ℝ) + 1))) * antiSinEven k θ

lemma hasDerivAt_antiSinEven (k : Nat) (θ : ℝ) :
    HasDerivAt (antiSinEven k) (Real.sin θ ^ (2 * k)) θ := by
  induction k with
  | zero =>
      have h := hasDerivAt_id θ
      convert h using 1
      · funext x; simp [antiSinEven]
      · simp [antiSinEven]
  | succ k ih =>
      have hs : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
      have hc : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
      have hu0 : HasDerivAt (fun x : ℝ => Real.sin x ^ (2 * k + 1))
          (((2 * k + 1 : Nat) : ℝ) * Real.sin θ ^ (2 * k + 1 - 1) * Real.cos θ) θ := by
        have h := (hasDerivAt_pow (2 * k + 1) (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
        simpa [Function.comp_def] using h
      have hu : HasDerivAt (fun x : ℝ => Real.sin x ^ (2 * k + 1))
          (((2 * k + 1 : Nat) : ℝ) * Real.sin θ ^ (2 * k) * Real.cos θ) θ := by
        convert hu0 using 1
        rw [show 2 * k + 1 - 1 = 2 * k by omega]
      have hterm : HasDerivAt
          (fun x : ℝ => - (Real.sin x ^ (2 * k + 1)) * Real.cos x /
            (2 * ((k : ℝ) + 1)))
          (- ((((2 * k + 1 : Nat) : ℝ) * Real.sin θ ^ (2 * k) * Real.cos θ) *
              Real.cos θ + Real.sin θ ^ (2 * k + 1) * (-Real.sin θ)) /
            (2 * ((k : ℝ) + 1))) θ := by
        have h := (hu.mul hc).neg.div_const (2 * ((k : ℝ) + 1))
        convert h using 1
        funext x
        dsimp
        ring
      have hscaled : HasDerivAt
          (fun x : ℝ => ((2 * k + 1 : ℝ) / (2 * ((k : ℝ) + 1))) * antiSinEven k x)
          (((2 * k + 1 : ℝ) / (2 * ((k : ℝ) + 1))) * Real.sin θ ^ (2 * k)) θ :=
        ih.const_mul _
      have hsum0 := hterm.add hscaled
      convert hsum0 using 1
      · funext x; simp [antiSinEven]
      · -- derivative equality
        have hsq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        have h2 : (2 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
        have hcastN : ((2 * k + 1 : Nat) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
        have hpow1 : Real.sin θ ^ (2 * k + 1) = Real.sin θ ^ (2 * k) * Real.sin θ := by
          rw [pow_succ]
        have hpow2 : Real.sin θ ^ (2 * (k + 1)) =
            Real.sin θ ^ (2 * k) * Real.sin θ ^ 2 := by
          have hk : 2 * (k + 1) = 2 * k + 2 := by ring
          rw [hk, pow_add]
        rw [hpow1, hpow2, hcastN]
        ring_nf
        have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
        rw [hc2]
        field_simp [h2]
        ring

lemma integral_sin_even_pow (k : Nat) (a b : ℝ) :
    (∫ θ in a..b, Real.sin θ ^ (2 * k)) = antiSinEven k b - antiSinEven k a := by
  have hderiv : deriv (antiSinEven k) = fun θ => Real.sin θ ^ (2 * k) := by
    funext θ; exact (hasDerivAt_antiSinEven k θ).deriv
  have hdiff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (antiSinEven k) x :=
    fun x _ => (hasDerivAt_antiSinEven k x).differentiableAt
  have hcont : ContinuousOn (fun θ : ℝ => Real.sin θ ^ (2 * k)) (Set.uIcc a b) :=
    (Real.continuous_sin.pow (2 * k)).continuousOn
  exact intervalIntegral.integral_deriv_eq_sub' (antiSinEven k) hderiv hdiff hcont

lemma integral_sin_cos_pow (k : Nat) (a b : ℝ) :
    (∫ θ in a..b, Real.sin θ ^ (2 * k) * Real.cos θ) =
      (Real.sin b ^ (2 * k + 1) - Real.sin a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : ℝ) := by
  let F : ℝ → ℝ := fun θ => Real.sin θ ^ (2 * k + 1) / ((2 * k + 1 : Nat) : ℝ)
  have hderivF : ∀ x : ℝ, HasDerivAt F (Real.sin x ^ (2 * k) * Real.cos x) x := by
    intro x
    have hs : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
    have hp := (hs.pow (2 * k + 1)).div_const ((2 * k + 1 : Nat) : ℝ)
    convert hp using 1
    have hne : ((2 * k + 1 : Nat) : ℝ) ≠ 0 := by positivity
    have hsub : ((2 * k + 1 : Nat) - 1) = 2 * k := by omega
    rw [hsub]
    field_simp [hne]
  have hderiv : deriv F = fun x => Real.sin x ^ (2 * k) * Real.cos x := by
    funext x; exact (hderivF x).deriv
  have hdiff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ F x :=
    fun x _ => (hderivF x).differentiableAt
  have hcont : ContinuousOn (fun x => Real.sin x ^ (2 * k) * Real.cos x) (Set.uIcc a b) :=
    ((Real.continuous_sin.pow (2 * k)).mul Real.continuous_cos).continuousOn
  have h := intervalIntegral.integral_deriv_eq_sub' F hderiv hdiff hcont
  have hdiv : Real.sin b ^ (2 * k + 1) / ((2 * k + 1 : Nat) : ℝ) -
      Real.sin a ^ (2 * k + 1) / ((2 * k + 1 : Nat) : ℝ) =
      (Real.sin b ^ (2 * k + 1) - Real.sin a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : ℝ) := by
    field_simp
  rw [hdiv] at h
  simpa [F] using h

/-! ### Moment interval boxes -/

def gridSinBox (N j : Nat) : QBox := (gridTrig N j).1
def gridCosBox (N j : Nat) : QBox := (gridTrig N j).2

def M0Box (N : Nat) : QBox := hBox N

def M1Box (N j : Nat) : QBox :=
  let sa := gridSinBox N j
  let ca := gridCosBox N j
  let sb := gridSinBox N (j+1)
  let cb := gridCosBox N (j+1)
  boxSub (boxMul (M0Box N) (ratBox 1 2))
    (boxMul (boxSub (boxMul sb cb) (boxMul sa ca)) (ratBox 1 2))

def M2Box (N j : Nat) : QBox :=
  let sa := gridSinBox N j
  let ca := gridCosBox N j
  let sb := gridSinBox N (j+1)
  let cb := gridCosBox N (j+1)
  boxAdd
    (boxMul (boxSub (boxMul (powBox sb 3) cb) (boxMul (powBox sa 3) ca)) (ratBox (-1) 4))
    (boxMul (M1Box N j) (ratBox 3 4))

def M3Box (N j : Nat) : QBox :=
  let sa := gridSinBox N j
  let ca := gridCosBox N j
  let sb := gridSinBox N (j+1)
  let cb := gridCosBox N (j+1)
  boxAdd
    (boxMul (boxSub (boxMul (powBox sb 5) cb) (boxMul (powBox sa 5) ca)) (ratBox (-1) 6))
    (boxMul (M2Box N j) (ratBox 5 6))

def K0Box (N j : Nat) : QBox :=
  boxSub (gridSinBox N (j+1)) (gridSinBox N j)

def K1Box (N j : Nat) : QBox :=
  boxMul (boxSub (powBox (gridSinBox N (j+1)) 3) (powBox (gridSinBox N j) 3)) (ratBox 1 3)

def K2Box (N j : Nat) : QBox :=
  boxMul (boxSub (powBox (gridSinBox N (j+1)) 5) (powBox (gridSinBox N j) 5)) (ratBox 1 5)

def K3Box (N j : Nat) : QBox :=
  boxMul (boxSub (powBox (gridSinBox N (j+1)) 7) (powBox (gridSinBox N j) 7)) (ratBox 1 7)

structure MomBoxes where
  m0 : QBox
  m1 : QBox
  m2 : QBox
  m3 : QBox
  k0 : QBox
  k1 : QBox
  k2 : QBox
  k3 : QBox

def momentsAt (N j : Nat) : MomBoxes :=
  ⟨M0Box N, M1Box N j, M2Box N j, M3Box N j,
   K0Box N j, K1Box N j, K2Box N j, K3Box N j⟩

def RMom (j N : Nat) (k : Nat) : ℝ :=
  antiSinEven k (Real.pi * ((j+1 : Nat) : ℝ) / (2 * (N : ℝ))) -
    antiSinEven k (Real.pi * (j : ℝ) / (2 * (N : ℝ)))

def RKm (j N : Nat) (k : Nat) : ℝ :=
  (Real.sin (Real.pi * ((j+1 : Nat) : ℝ) / (2 * (N : ℝ))) ^ (2 * k + 1) -
    Real.sin (Real.pi * (j : ℝ) / (2 * (N : ℝ))) ^ (2 * k + 1)) /
    ((2 * k + 1 : Nat) : ℝ)

lemma momentsAt_sound {N j : Nat} (hN : 2 ≤ N) :
    Sound (momentsAt N j).m0 (RMom j N 0) ∧
    Sound (momentsAt N j).m1 (RMom j N 1) ∧
    Sound (momentsAt N j).m2 (RMom j N 2) ∧
    Sound (momentsAt N j).m3 (RMom j N 3) ∧
    Sound (momentsAt N j).k0 (RKm j N 0) ∧
    Sound (momentsAt N j).k1 (RKm j N 1) ∧
    Sound (momentsAt N j).k2 (RKm j N 2) ∧
    Sound (momentsAt N j).k3 (RKm j N 3) := by
  let aθ : ℝ := Real.pi * (j : ℝ) / (2 * (N : ℝ))
  let bθ : ℝ := Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))
  have ha := gridTrig_sound hN j
  have hb := gridTrig_sound hN (j+1)
  have hsa : Sound (gridSinBox N j) (Real.sin aθ) := by simpa [gridSinBox, aθ] using ha.1
  have hca : Sound (gridCosBox N j) (Real.cos aθ) := by simpa [gridCosBox, aθ] using ha.2
  have hsb : Sound (gridSinBox N (j+1)) (Real.sin bθ) := by simpa [gridSinBox, bθ] using hb.1
  have hcb : Sound (gridCosBox N (j+1)) (Real.cos bθ) := by simpa [gridCosBox, bθ] using hb.2
  have hm0sub : Sound (M0Box N) (bθ - aθ) := by
    have hh := hBox_sound (by omega : 0 < N)
    have heq : bθ - aθ = Real.pi / (2 * (N : ℝ)) := by
      dsimp [aθ, bθ]
      push_cast
      field_simp [show (2 * (N : ℝ)) ≠ 0 by positivity]
      ring
    rw [heq]
    simpa [M0Box] using hh
  have hm0 : Sound (momentsAt N j).m0 (RMom j N 0) := by
    have heq : RMom j N 0 = bθ - aθ := rfl
    simpa [momentsAt, heq] using hm0sub
  have hm1 : Sound (M1Box N j) (RMom j N 1) := by
    have h1 : RMom j N 1 = (bθ - aθ) / 2 - (Real.sin bθ * Real.cos bθ - Real.sin aθ * Real.cos aθ) / 2 := by
      dsimp [RMom, antiSinEven, aθ, bθ]; ring
    rw [h1]
    have hhalf := ratBox_sound (p := 1) (q := 2) (by norm_num)
    have hmm := boxMul_sound hm0sub hhalf
    have hdiff := boxSub_sound (boxMul_sound hsb hcb) (boxMul_sound hsa hca)
    have hstep := boxSub_sound hmm (boxMul_sound hdiff hhalf)
    simpa [M1Box, div_eq_mul_inv] using hstep
  have hm2 : Sound (M2Box N j) (RMom j N 2) := by
    have h1 : RMom j N 2 =
        (Real.sin bθ ^ 3 * Real.cos bθ - Real.sin aθ ^ 3 * Real.cos aθ) * ((-1 : ℝ) / 4) +
          RMom j N 1 * ((3 : ℝ) / 4) := by
      dsimp [RMom, antiSinEven, aθ, bθ]; ring
    rw [h1]
    have hsb3 := powBox_sound hsb 3
    have hsa3 := powBox_sound hsa 3
    have hnum := boxSub_sound (boxMul_sound hsb3 hcb) (boxMul_sound hsa3 hca)
    have hq1 := ratBox_sound (p := -1) (q := 4) (by norm_num)
    have hq3 := ratBox_sound (p := 3) (q := 4) (by norm_num)
    have hfirst := boxMul_sound hnum hq1
    have hsecond := boxMul_sound hm1 hq3
    have hsum := boxAdd_sound hfirst hsecond
    simpa [M2Box] using hsum
  have hm3 : Sound (M3Box N j) (RMom j N 3) := by
    have h1 : RMom j N 3 =
        (Real.sin bθ ^ 5 * Real.cos bθ - Real.sin aθ ^ 5 * Real.cos aθ) * ((-1 : ℝ) / 6) +
          RMom j N 2 * ((5 : ℝ) / 6) := by
      dsimp [RMom, antiSinEven, aθ, bθ]; ring
    rw [h1]
    have hsb5 := powBox_sound hsb 5
    have hsa5 := powBox_sound hsa 5
    have hnum := boxSub_sound (boxMul_sound hsb5 hcb) (boxMul_sound hsa5 hca)
    have hq1 := ratBox_sound (p := -1) (q := 6) (by norm_num)
    have hq5 := ratBox_sound (p := 5) (q := 6) (by norm_num)
    have hfirst := boxMul_sound hnum hq1
    have hsecond := boxMul_sound hm2 hq5
    have hsum := boxAdd_sound hfirst hsecond
    simpa [M3Box] using hsum
  have hk0 : Sound (K0Box N j) (RKm j N 0) := by
    have h := boxSub_sound hsb hsa
    have hr : RKm j N 0 = Real.sin bθ - Real.sin aθ := by dsimp [RKm]; ring
    rw [hr]
    simpa [K0Box] using h
  have hk1 : Sound (K1Box N j) (RKm j N 1) := by
    have hsb3 := powBox_sound hsb 3
    have hsa3 := powBox_sound hsa 3
    have hnum := boxSub_sound hsb3 hsa3
    have h27 := ratBox_sound (p := 1) (q := 3) (by norm_num)
    have h := boxMul_sound hnum h27
    have hr : RKm j N 1 = (Real.sin bθ ^ 3 - Real.sin aθ ^ 3) * ((1 : ℝ) / 3) := by
      dsimp [RKm]; ring
    rw [hr]
    simpa [K1Box] using h
  have hk2 : Sound (K2Box N j) (RKm j N 2) := by
    have hsb5 := powBox_sound hsb 5
    have hsa5 := powBox_sound hsa 5
    have hnum := boxSub_sound hsb5 hsa5
    have h15 := ratBox_sound (p := 1) (q := 5) (by norm_num)
    have h := boxMul_sound hnum h15
    have hr : RKm j N 2 = (Real.sin bθ ^ 5 - Real.sin aθ ^ 5) * ((1 : ℝ) / 5) := by
      dsimp [RKm]; ring
    rw [hr]
    simpa [K2Box] using h
  have hk3 : Sound (K3Box N j) (RKm j N 3) := by
    have hsb7 := powBox_sound hsb 7
    have hsa7 := powBox_sound hsa 7
    have hnum := boxSub_sound hsb7 hsa7
    have h17 := ratBox_sound (p := 1) (q := 7) (by norm_num)
    have h := boxMul_sound hnum h17
    have hr : RKm j N 3 = (Real.sin bθ ^ 7 - Real.sin aθ ^ 7) * ((1 : ℝ) / 7) := by
      dsimp [RKm]; ring
    rw [hr]
    simpa [K3Box] using h
  exact ⟨hm0, hm1, hm2, hm3, hk0, hk1, hk2, hk3⟩


/-! ### Convexity and affine bounds for inverse square roots and square root -/

def fHalf (q : ℝ) : ℝ := 1 / Real.sqrt q
def f3Half (q : ℝ) : ℝ := 1 / (q * Real.sqrt q)

lemma hasDerivAt_fHalf {x : ℝ} (hx : 0 < x) :
    HasDerivAt fHalf (-1 / (2 * x * Real.sqrt x)) x := by
  have hsqd : HasDerivAt (fun q : ℝ => Real.sqrt q) (1 / (2 * Real.sqrt x)) x := by
    have hid : HasDerivAt (fun q : ℝ => q) (1 : ℝ) x := hasDerivAt_id x
    have h := hid.sqrt (ne_of_gt hx)
    simpa using h
  have hsne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h := hsqd.inv hsne
  convert h using 1
  · funext q; simp [fHalf, one_div]
  · field_simp [hsne]
    rw [Real.sq_sqrt hx.le]

lemma hasDerivAt_fHalf' {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun q : ℝ => -1 / (2 * q * Real.sqrt q))
      (3 / (4 * x ^ 2 * Real.sqrt x)) x := by
  have hsqd : HasDerivAt (fun q : ℝ => Real.sqrt q) (1 / (2 * Real.sqrt x)) x := by
    have hid : HasDerivAt (fun q : ℝ => q) (1 : ℝ) x := hasDerivAt_id x
    have h := hid.sqrt (ne_of_gt hx)
    simpa using h
  have hsne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hprod : HasDerivAt (fun q : ℝ => 2 * q * Real.sqrt q)
      (2 * Real.sqrt x + 2 * x * (1 / (2 * Real.sqrt x))) x := by
    have h1 : HasDerivAt (fun q : ℝ => 2 * q) (2 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h := h1.mul hsqd
    convert h using 1
  have hprod_ne : 2 * x * Real.sqrt x ≠ 0 := by positivity
  have hinv := hprod.inv hprod_ne
  have hneg := hinv.const_mul (-1 : ℝ)
  convert hneg using 1
  · funext q; simp [div_eq_mul_inv]
  · -- derivative algebra
    have hsq2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
    have hsne2 : Real.sqrt x ≠ 0 := hsne
    field_simp [hsne2, ne_of_gt hx]
    nlinarith [hsq2]

lemma hasDerivAt_f3Half {x : ℝ} (hx : 0 < x) :
    HasDerivAt f3Half (-3 / (2 * x ^ 2 * Real.sqrt x)) x := by
  have hsqd : HasDerivAt (fun q : ℝ => Real.sqrt q) (1 / (2 * Real.sqrt x)) x := by
    have hid : HasDerivAt (fun q : ℝ => q) (1 : ℝ) x := hasDerivAt_id x
    have h := hid.sqrt (ne_of_gt hx)
    simpa using h
  have hsne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hprod : HasDerivAt (fun q : ℝ => q * Real.sqrt q)
      (Real.sqrt x + x * (1 / (2 * Real.sqrt x))) x := by
    have h := (hasDerivAt_id x).mul hsqd
    convert h using 1
    · funext q; simp
    · simp only [id_eq]; ring
  have hprod_ne : x * Real.sqrt x ≠ 0 := by positivity
  have hinv := hprod.inv hprod_ne
  convert hinv using 1
  · funext q; simp [f3Half, div_eq_mul_inv]
  · have hsq2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
    field_simp [hsne, ne_of_gt hx]
    nlinarith [hsq2]

lemma hasDerivAt_f3Half' {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun q : ℝ => -3 / (2 * q ^ 2 * Real.sqrt q))
      (15 / (4 * x ^ 3 * Real.sqrt x)) x := by
  have hsqd : HasDerivAt (fun q : ℝ => Real.sqrt q) (1 / (2 * Real.sqrt x)) x := by
    have hid : HasDerivAt (fun q : ℝ => q) (1 : ℝ) x := hasDerivAt_id x
    have h := hid.sqrt (ne_of_gt hx)
    simpa using h
  have hsne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hq2 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * x) x := by
    have h := hasDerivAt_pow 2 x
    convert h using 1
    ring
  have hprod : HasDerivAt (fun q : ℝ => 2 * q ^ 2 * Real.sqrt q)
      (2 * (2 * x) * Real.sqrt x + 2 * x ^ 2 * (1 / (2 * Real.sqrt x))) x := by
    have h1 : HasDerivAt (fun q : ℝ => 2 * q ^ 2) (2 * (2 * x)) x := hq2.const_mul 2
    have h := h1.mul hsqd
    convert h using 1
  have hprod_ne : 2 * x ^ 2 * Real.sqrt x ≠ 0 := by positivity
  have hinv := hprod.inv hprod_ne
  have hneg := hinv.const_mul (-3 : ℝ)
  convert hneg using 1
  · funext q; simp [div_eq_mul_inv]
  · have hsq2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
    field_simp [hsne, ne_of_gt hx]
    nlinarith [hsq2]

lemma convexOn_fHalf : ConvexOn ℝ (Set.Ioi 0) fHalf := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (D := Set.Ioi 0) (f := fHalf)
    (f' := fun q : ℝ => -1 / (2 * q * Real.sqrt q))
    (f'' := fun q : ℝ => 3 / (4 * q ^ 2 * Real.sqrt q)) (convex_Ioi 0) ?_ ?_ ?_ ?_
  · have hsqrt : ContinuousOn (fun q : ℝ => Real.sqrt q) (Set.Ioi 0) :=
      Real.continuous_sqrt.continuousOn
    have hne : ∀ q ∈ Set.Ioi (0 : ℝ), Real.sqrt q ≠ 0 := by
      intro q hq; exact (Real.sqrt_pos.mpr hq).ne'
    have hinv := hsqrt.inv₀ hne
    convert hinv using 1
    funext q; simp [fHalf, one_div]
  · intro x hx; have hx0 : 0 < x := by simpa using hx
    exact (hasDerivAt_fHalf hx0).hasDerivWithinAt
  · intro x hx; have hx0 : 0 < x := by simpa using hx
    exact (hasDerivAt_fHalf' hx0).hasDerivWithinAt
  · intro x hx; have hx0 : 0 < x := by simpa using hx
    positivity

lemma convexOn_f3Half : ConvexOn ℝ (Set.Ioi 0) f3Half := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (D := Set.Ioi 0) (f := f3Half)
    (f' := fun q : ℝ => -3 / (2 * q ^ 2 * Real.sqrt q))
    (f'' := fun q : ℝ => 15 / (4 * q ^ 3 * Real.sqrt q)) (convex_Ioi 0) ?_ ?_ ?_ ?_
  · -- continuity
    have hsqrt : ContinuousOn (fun q : ℝ => Real.sqrt q) (Set.Ioi 0) :=
      Real.continuous_sqrt.continuousOn
    have hq : ContinuousOn (fun q : ℝ => q) (Set.Ioi 0) := continuousOn_id
    have hden : ContinuousOn (fun q : ℝ => q * Real.sqrt q) (Set.Ioi 0) := hq.mul hsqrt
    have hne : ∀ q ∈ Set.Ioi (0:ℝ), q * Real.sqrt q ≠ 0 := by
      intro q hq; have : 0<q := hq; positivity
    have hinv := hden.inv₀ hne
    convert hinv using 1
    funext q; simp [f3Half, one_div]
  · intro x hx; have hx0 : 0 < x := by simpa using hx
    exact (hasDerivAt_f3Half hx0).hasDerivWithinAt
  · intro x hx; have hx0 : 0 < x := by simpa using hx
    exact (hasDerivAt_f3Half' hx0).hasDerivWithinAt
  · intro x hx; have hx0 : 0 < x := by simpa using hx
    positivity

lemma convex_tangent_le {f : ℝ → ℝ} {s : Set ℝ} {m d : ℝ}
    (hconv : ConvexOn ℝ s f) (hm : m ∈ s) (hderiv : HasDerivAt f d m) :
    ∀ x ∈ s, f m + d * (x - m) ≤ f x := by
  intro x hx
  rcases lt_trichotomy x m with hxm | rfl | hmx
  · have hslope := hconv.slope_le_of_hasDerivAt hx hm hxm hderiv
    have hpos : 0 < m - x := by linarith
    rw [slope_def_field] at hslope
    have hmul := mul_le_mul_of_nonneg_left hslope hpos.le
    have hcancel : (m - x) * ((f m - f x) / (m - x)) = f m - f x := by
      field_simp [ne_of_gt hpos]
    rw [hcancel] at hmul
    nlinarith
  · simp
  · have hslope := hconv.le_slope_of_hasDerivAt hm hx hmx hderiv
    have hpos : 0 < x - m := by linarith
    rw [slope_def_field] at hslope
    have hmul := mul_le_mul_of_nonneg_left hslope hpos.le
    have hcancel : (x - m) * ((f x - f m) / (x - m)) = f x - f m := by
      field_simp [ne_of_gt hpos]
    rw [hcancel] at hmul
    nlinarith

lemma convex_secant_ge {f : ℝ → ℝ} {s : Set ℝ} {a b x : ℝ}
    (hconv : ConvexOn ℝ s f) (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ s)
    (hax : a ≤ x) (hxb : x ≤ b) (hab : a < b) :
    f x ≤ ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b := by
  have hba : 0 < b - a := by linarith
  have hα0 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith) hba.le
  have hβ0 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) hba.le
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp [ne_of_gt hba]; ring
  have hpt : ((b - x) / (b - a)) * a + ((x - a) / (b - a)) * b = x := by
    field_simp [ne_of_gt hba]; ring
  have h := hconv.2 ha hb hα0 hβ0 hsum
  simpa [smul_eq_mul, hpt] using h


def f5Half (q : ℝ) : ℝ := 1 / (q ^ 2 * Real.sqrt q)

lemma convexOn_negSqrt : ConvexOn ℝ (Set.Ioi 0) (fun q : ℝ => - Real.sqrt q) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (D := Set.Ioi 0)
    (f := fun q : ℝ => - Real.sqrt q)
    (f' := fun q : ℝ => -1 / (2 * Real.sqrt q))
    (f'' := fun q : ℝ => 1 / (4 * q * Real.sqrt q)) (convex_Ioi 0) ?_ ?_ ?_ ?_
  · exact Real.continuous_sqrt.continuousOn.neg
  · intro x hx; have hx0 : 0 < x := by simpa using hx
    have hsqd : HasDerivAt (fun q : ℝ => Real.sqrt q) (1 / (2 * Real.sqrt x)) x := by
      have hid : HasDerivAt (fun q : ℝ => q) (1 : ℝ) x := hasDerivAt_id x
      have h := hid.sqrt (ne_of_gt hx0); simpa using h
    have h := hsqd.neg
    convert h.hasDerivWithinAt using 1
    ring
  · intro x hx; have hx0 : 0 < x := by simpa using hx
    have hsqd : HasDerivAt (fun q : ℝ => Real.sqrt q) (1 / (2 * Real.sqrt x)) x := by
      have hid : HasDerivAt (fun q : ℝ => q) (1 : ℝ) x := hasDerivAt_id x
      have h := hid.sqrt (ne_of_gt hx0); simpa using h
    have hprod : HasDerivAt (fun q : ℝ => 2 * Real.sqrt q)
        (2 * (1 / (2 * Real.sqrt x))) x := hsqd.const_mul 2
    have hprod_ne : 2 * Real.sqrt x ≠ 0 := by positivity
    have hinv := hprod.inv hprod_ne
    convert hinv.neg.hasDerivWithinAt using 1
    · funext q; simp [div_eq_mul_inv]
    · have hsq2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0.le
      have hsne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
      field_simp [hsne, ne_of_gt hx0]
      nlinarith [hsq2]
  · intro x hx; have hx0 : 0 < x := by simpa using hx
    positivity

lemma tangent_fHalf_lower {ql qh m q : ℝ} (hql : 0 < ql) (hqm : ql ≤ m) (hmq : m ≤ qh)
    (hqlq : ql ≤ q) (hqqh : q ≤ qh) :
    ((3 / 2 : ℝ) * fHalf m) + (-((1 / 2 : ℝ) * f3Half m)) * q ≤ fHalf q := by
  have hm0 : 0 < m := lt_of_lt_of_le hql hqm
  have hq0 : 0 < q := lt_of_lt_of_le hql hqlq
  have h:= convex_tangent_le convexOn_fHalf (show m ∈ Set.Ioi (0:ℝ) from hm0)
    (hasDerivAt_fHalf hm0) q (show q ∈ Set.Ioi (0:ℝ) from hq0)
  have heq1 : fHalf m + (-1 / (2 * m * Real.sqrt m)) * (q - m) =
      ((3 / 2 : ℝ) * fHalf m) + (-((1 / 2 : ℝ) * f3Half m)) * q := by
    unfold fHalf f3Half
    field_simp [show Real.sqrt m ≠ 0 from (Real.sqrt_pos.mpr hm0).ne', ne_of_gt hm0]
    ring
  rw [heq1] at h; exact h

lemma secant_fHalf_upper {ql qh q : ℝ} (hqlpos : 0 < ql) (hqhpos : 0 < qh)
    (hlq : ql ≤ q) (hqqh : q ≤ qh) (hlt : ql < qh) :
    fHalf q ≤ (fHalf ql - ((fHalf qh - fHalf ql) / (qh - ql)) * ql) +
      ((fHalf qh - fHalf ql) / (qh - ql)) * q := by
  have hqpos : 0 < q := lt_of_lt_of_le hqlpos hlq
  have h := convex_secant_ge convexOn_fHalf (show ql ∈ Set.Ioi (0:ℝ) from hqlpos)
    (show qh ∈ Set.Ioi (0:ℝ) from hqhpos) (show q ∈ Set.Ioi (0:ℝ) from hqpos) hlq hqqh hlt
  have heq : ((qh - q) / (qh - ql)) * fHalf ql + ((q - ql) / (qh - ql)) * fHalf qh =
      (fHalf ql - ((fHalf qh - fHalf ql) / (qh - ql)) * ql) +
        ((fHalf qh - fHalf ql) / (qh - ql)) * q := by
    have hne : qh - ql ≠ 0 := ne_of_gt (by linarith)
    field_simp [hne]; ring
  rw [heq] at h; exact h

lemma tangent_f3Half_lower {ql qh m q : ℝ} (hql : 0 < ql) (hqm : ql ≤ m) (hmq : m ≤ qh)
    (hqlq : ql ≤ q) (hqqh : q ≤ qh) :
    ((5 / 2 : ℝ) * f3Half m) + (-((3 / 2 : ℝ) * f5Half m)) * q ≤ f3Half q := by
  have hm0 : 0 < m := lt_of_lt_of_le hql hqm
  have hq0 : 0 < q := lt_of_lt_of_le hql hqlq
  have h := convex_tangent_le convexOn_f3Half (show m ∈ Set.Ioi (0:ℝ) from hm0)
    (hasDerivAt_f3Half hm0) q (show q ∈ Set.Ioi (0:ℝ) from hq0)
  have heq1 : f3Half m + (-3 / (2 * m ^ 2 * Real.sqrt m)) * (q - m) =
      ((5 / 2 : ℝ) * f3Half m) + (-((3 / 2 : ℝ) * f5Half m)) * q := by
    unfold f3Half f5Half
    field_simp [show Real.sqrt m ≠ 0 from (Real.sqrt_pos.mpr hm0).ne', ne_of_gt hm0]
    ring
  rw [heq1] at h; exact h

lemma secant_f3Half_upper {ql qh q : ℝ} (hqlpos : 0 < ql) (hqhpos : 0 < qh)
    (hlq : ql ≤ q) (hqqh : q ≤ qh) (hlt : ql < qh) :
    f3Half q ≤ (f3Half ql - ((f3Half qh - f3Half ql) / (qh - ql)) * ql) +
      ((f3Half qh - f3Half ql) / (qh - ql)) * q := by
  have hqpos : 0 < q := lt_of_lt_of_le hqlpos hlq
  have h := convex_secant_ge convexOn_f3Half (show ql ∈ Set.Ioi (0:ℝ) from hqlpos)
    (show qh ∈ Set.Ioi (0:ℝ) from hqhpos) (show q ∈ Set.Ioi (0:ℝ) from hqpos) hlq hqqh hlt
  have heq : ((qh - q) / (qh - ql)) * f3Half ql + ((q - ql) / (qh - ql)) * f3Half qh =
      (f3Half ql - ((f3Half qh - f3Half ql) / (qh - ql)) * ql) +
        ((f3Half qh - f3Half ql) / (qh - ql)) * q := by
    have hne : qh - ql ≠ 0 := ne_of_gt (by linarith)
    field_simp [hne]; ring
  rw [heq] at h; exact h

lemma tangent_sqrt_upper {ql qh m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    Real.sqrt q ≤ ((1 / 2 : ℝ) * Real.sqrt m) + ((1 / 2 : ℝ) * fHalf m) * q := by
  have hsqd : HasDerivAt (fun q : ℝ => Real.sqrt q) (1 / (2 * Real.sqrt m)) m := by
    have hid : HasDerivAt (fun q : ℝ => q) (1 : ℝ) m := hasDerivAt_id m
    have hh := hid.sqrt (ne_of_gt hm); simpa using hh
  have hneg : HasDerivAt (fun q : ℝ => -Real.sqrt q) (-(1 / (2 * Real.sqrt m))) m := by
    convert hsqd.neg using 1
  have h := convex_tangent_le convexOn_negSqrt (show m ∈ Set.Ioi (0:ℝ) from hm)
    hneg q (show q ∈ Set.Ioi (0:ℝ) from hq)
  have heq : -Real.sqrt m + (-(1 / (2 * Real.sqrt m))) * (q - m) =
      -(((1 / 2 : ℝ) * Real.sqrt m) + ((1 / 2 : ℝ) * fHalf m) * q) := by
    unfold fHalf
    field_simp [show Real.sqrt m ≠ 0 from (Real.sqrt_pos.mpr hm).ne']
    rw [Real.sq_sqrt hm.le]
    ring
  rw [heq] at h
  linarith

lemma secant_sqrt_lower {ql qh q : ℝ} (hql : 0 < ql) (hqh : 0 < qh)
    (hlq : ql ≤ q) (hqqh : q ≤ qh) (hlt : ql < qh) :
    (Real.sqrt ql - ((Real.sqrt qh - Real.sqrt ql) / (qh - ql)) * ql) +
      ((Real.sqrt qh - Real.sqrt ql) / (qh - ql)) * q ≤ Real.sqrt q := by
  have hqlq : 0 < q := lt_of_lt_of_le hql hlq
  have h := convex_secant_ge convexOn_negSqrt (show ql ∈ Set.Ioi (0:ℝ) from hql)
    (show qh ∈ Set.Ioi (0:ℝ) from hqh) (show q ∈ Set.Ioi (0:ℝ) from hqlq)
    hlq hqqh hlt
  have heq : ((qh - q) / (qh - ql)) * (-Real.sqrt ql) +
      ((q - ql) / (qh - ql)) * (-Real.sqrt qh) =
      - ((Real.sqrt ql - ((Real.sqrt qh - Real.sqrt ql) / (qh - ql)) * ql) +
          ((Real.sqrt qh - Real.sqrt ql) / (qh - ql)) * q) := by
    have hne : qh - ql ≠ 0 := ne_of_gt (by linarith)
    field_simp [hne]; ring
  rw [heq] at h
  linarith


/-! ### Point power boxes -/

def sqrtPointBox (q : Int) : QBox := boxSqrtPos (boxPoint q)

lemma sqrtPointBox_lo_pos {q : Int} (hq : 0 < q) : 0 < (sqrtPointBox q).1 := by
  dsimp [sqrtPointBox, boxSqrtPos, boxPoint, isqrtInt]
  have hq1 : (1 : Int) ≤ q := by omega
  have hS : ((33554432 : Int) ^ 2) = SCALE := by norm_num [SCALE]
  have hprod : ((33554432 : Int) ^ 2) ≤ q * SCALE := by
    rw [hS]
    have hm : (1 : Int) * SCALE ≤ q * SCALE :=
      mul_le_mul_of_nonneg_right hq1 (le_of_lt SCALE_pos)
    simpa using hm
  have hprod_nonneg : 0 ≤ q * SCALE := mul_nonneg (le_of_lt hq) (le_of_lt SCALE_pos)
  have hto : ((q * SCALE).toNat : Int) = q * SCALE := Int.toNat_of_nonneg hprod_nonneg
  have hnat : (33554432 : Nat) * 33554432 ≤ (q * SCALE).toNat := by
    have hint : (((33554432 : Nat) * 33554432 : Nat) : Int) ≤ ((q * SCALE).toNat : Int) := by
      rw [hto]
      norm_num at hprod ⊢
      exact hprod
    exact_mod_cast hint
  have hle : (33554432 : Nat) ≤ Nat.sqrt (q * SCALE).toNat := (Nat.le_sqrt).2 hnat
  have hposnat : 0 < Nat.sqrt (q * SCALE).toNat :=
    lt_of_lt_of_le (by norm_num : (0 : Nat) < 33554432) hle
  exact_mod_cast hposnat

lemma sqrtPointBox_sound {q : Int} (hq : 0 < q) :
    Sound (sqrtPointBox q) (Real.sqrt (qval q)) := by
  have h := boxSqrtPos_sound (A := boxPoint q) (boxPoint_sound q) (by simpa [boxPoint] using hq)
  simpa [sqrtPointBox, boxPoint] using h

def fHalfPointBox (q : Int) : QBox := boxInvPos (sqrtPointBox q)

lemma fHalfPointBox_sound {q : Int} (hq : 0 < q) :
    Sound (fHalfPointBox q) (fHalf (qval q)) := by
  have h := boxInvPos_sound (sqrtPointBox_sound hq) (sqrtPointBox_lo_pos hq)
  have h' : Sound (fHalfPointBox q) (1 / Real.sqrt (qval q)) := by
    simpa [fHalfPointBox] using h
  simpa [fHalf] using h'

def invPointBox (q : Int) : QBox := boxInvPos (boxPoint q)

lemma invPointBox_sound {q : Int} (hq : 0 < q) :
    Sound (invPointBox q) (1 / qval q) := by
  have h := boxInvPos_sound (boxPoint_sound q) (by simpa [boxPoint] using hq)
  simpa [invPointBox, boxPoint] using h

def f3HalfPointBox (q : Int) : QBox :=
  boxMul (fHalfPointBox q) (invPointBox q)

lemma f3HalfPointBox_sound {q : Int} (hq : 0 < q) :
    Sound (f3HalfPointBox q) (f3Half (qval q)) := by
  have hqpos : 0 < qval q := by
    unfold qval; exact div_pos (by exact_mod_cast hq) RSCALE_pos
  have hsqrtpos : 0 < Real.sqrt (qval q) := Real.sqrt_pos.mpr hqpos
  have h := boxMul_sound (fHalfPointBox_sound hq) (invPointBox_sound hq)
  have heq : fHalf (qval q) * (1 / qval q) = f3Half (qval q) := by
    unfold fHalf f3Half
    field_simp [hsqrtpos.ne', hqpos.ne']
  rw [← heq]
  simpa [f3HalfPointBox] using h

def f5HalfPointBox (q : Int) : QBox :=
  boxMul (f3HalfPointBox q) (invPointBox q)

lemma f5HalfPointBox_sound {q : Int} (hq : 0 < q) :
    Sound (f5HalfPointBox q) (f5Half (qval q)) := by
  have hqpos : 0 < qval q := by
    unfold qval; exact div_pos (by exact_mod_cast hq) RSCALE_pos
  have hsqrtpos : 0 < Real.sqrt (qval q) := Real.sqrt_pos.mpr hqpos
  have h := boxMul_sound (f3HalfPointBox_sound hq) (invPointBox_sound hq)
  have heq : f3Half (qval q) * (1 / qval q) = f5Half (qval q) := by
    unfold f3Half f5Half
    field_simp [hqpos.ne', hsqrtpos.ne']
  rw [← heq]
  simpa [f5HalfPointBox] using h


/-! ### Affine coefficient boxes -/

def tangentFHalfBox (qb : QBox) : QBox × QBox :=
  (boxMul (fHalfPointBox qb.1) (ratBox 3 2),
   boxNeg (boxMul (f3HalfPointBox qb.1) (ratBox 1 2)))

lemma tangentFHalfBox_sound {qb : QBox} (hq : 0 < qb.1) :
    Sound (tangentFHalfBox qb).1 ((3 / 2 : ℝ) * fHalf (qval qb.1)) ∧
    Sound (tangentFHalfBox qb).2 (-((1 / 2 : ℝ) * f3Half (qval qb.1))) := by
  have h1 := boxMul_sound (fHalfPointBox_sound hq) (ratBox_sound (p := 3) (q := 2) (by norm_num))
  have h2 := boxNeg_sound (boxMul_sound (f3HalfPointBox_sound hq)
    (ratBox_sound (p := 1) (q := 2) (by norm_num)))
  have h1' : Sound (boxMul (fHalfPointBox qb.1) (ratBox 3 2))
      ((3 / 2 : ℝ) * fHalf (qval qb.1)) := by
    convert h1 using 1; ring
  have h2' : Sound (boxNeg (boxMul (f3HalfPointBox qb.1) (ratBox 1 2)))
      (-((1 / 2 : ℝ) * f3Half (qval qb.1))) := by
    convert h2 using 1; ring
  exact ⟨h1', h2'⟩

def invDiffBox (qb : QBox) : QBox := boxInvPos (boxPoint (qb.2 - qb.1))

lemma invDiffBox_sound {qb : QBox} (hlt : qb.1 < qb.2) :
    Sound (invDiffBox qb) (1 / (qval qb.2 - qval qb.1)) := by
  have hdiff : 0 < qb.2 - qb.1 := by omega
  have h := boxInvPos_sound (A := boxPoint (qb.2 - qb.1)) (boxPoint_sound _)
    (by simpa [boxPoint] using hdiff)
  have heq : qval (qb.2 - qb.1) = qval qb.2 - qval qb.1 := qval_sub _ _
  have h' : Sound (invDiffBox qb) (1 / qval (qb.2 - qb.1)) := by simpa [invDiffBox] using h
  rwa [heq] at h'

def slopeBox (fqlo fqhi : QBox) (qb : QBox) : QBox :=
  boxMul (boxSub fqhi fqlo) (invDiffBox qb)

lemma slopeBox_sound {fqlo fqhi : QBox} {yl yh xl xh : ℝ} {qb : QBox}
    (hlo : Sound fqlo yl) (hhi : Sound fqhi yh)
    (hql : qval qb.1 = xl) (hqh : qval qb.2 = xh) (hlt : qb.1 < qb.2) :
    Sound (slopeBox fqlo fqhi qb) ((yh - yl) / (xh - xl)) := by
  have hinvd := invDiffBox_sound hlt
  have hsub := boxSub_sound hhi hlo
  have hmul := boxMul_sound hsub hinvd
  have heq : (yh - yl) * (1 / (qval qb.2 - qval qb.1)) = (yh - yl) / (xh - xl) := by
    rw [← hql, ← hqh]; field_simp
  have h' : Sound (slopeBox fqlo fqhi qb) ((yh - yl) * (1 / (qval qb.2 - qval qb.1))) := by
    simpa [slopeBox] using hmul
  rwa [heq] at h'

def slopeFHalfBox (qb : QBox) : QBox :=
  slopeBox (fHalfPointBox qb.1) (fHalfPointBox qb.2) qb

def secantFHalfBox (qb : QBox) : QBox × QBox :=
  (boxSub (fHalfPointBox qb.1) (boxMul (slopeFHalfBox qb) (boxPoint qb.1)),
   slopeFHalfBox qb)

lemma secantFHalfBox_sound {qb : QBox} (hql : 0 < qb.1) (hqh : 0 < qb.2)
    (hlt : qb.1 < qb.2) :
    Sound (secantFHalfBox qb).1
        (fHalf (qval qb.1) - ((fHalf (qval qb.2) - fHalf (qval qb.1)) /
          (qval qb.2 - qval qb.1)) * qval qb.1) ∧
    Sound (secantFHalfBox qb).2
        ((fHalf (qval qb.2) - fHalf (qval qb.1)) / (qval qb.2 - qval qb.1)) := by
  have hsl := slopeBox_sound (fqlo := fHalfPointBox qb.1) (fqhi := fHalfPointBox qb.2)
    (yl := fHalf (qval qb.1)) (yh := fHalf (qval qb.2)) (xl := qval qb.1) (xh := qval qb.2)
    (fHalfPointBox_sound hql) (fHalfPointBox_sound hqh) rfl rfl hlt
  have hA := boxSub_sound (fHalfPointBox_sound hql)
    (boxMul_sound hsl (boxPoint_sound qb.1))
  have hA' : Sound (secantFHalfBox qb).1
      (fHalf (qval qb.1) - ((fHalf (qval qb.2) - fHalf (qval qb.1)) /
        (qval qb.2 - qval qb.1)) * qval qb.1) := by
    simpa [secantFHalfBox, slopeFHalfBox] using hA
  exact ⟨hA', hsl⟩

def tangentF3HalfBox (qb : QBox) : QBox × QBox :=
  (boxMul (f3HalfPointBox qb.1) (ratBox 5 2),
   boxNeg (boxMul (f5HalfPointBox qb.1) (ratBox 3 2)))

lemma tangentF3HalfBox_sound {qb : QBox} (hq : 0 < qb.1) :
    Sound (tangentF3HalfBox qb).1 ((5 / 2 : ℝ) * f3Half (qval qb.1)) ∧
    Sound (tangentF3HalfBox qb).2 (-((3 / 2 : ℝ) * f5Half (qval qb.1))) := by
  have h1 := boxMul_sound (f3HalfPointBox_sound hq) (ratBox_sound (p := 5) (q := 2) (by norm_num))
  have h2 := boxNeg_sound (boxMul_sound (f5HalfPointBox_sound hq)
    (ratBox_sound (p := 3) (q := 2) (by norm_num)))
  have h1' : Sound (boxMul (f3HalfPointBox qb.1) (ratBox 5 2))
      ((5 / 2 : ℝ) * f3Half (qval qb.1)) := by
    convert h1 using 1; ring
  have h2' : Sound (boxNeg (boxMul (f5HalfPointBox qb.1) (ratBox 3 2)))
      (-((3 / 2 : ℝ) * f5Half (qval qb.1))) := by
    convert h2 using 1; ring
  exact ⟨h1', h2'⟩


def slopeF3HalfBox (qb : QBox) : QBox :=
  slopeBox (f3HalfPointBox qb.1) (f3HalfPointBox qb.2) qb

def secantF3HalfBox (qb : QBox) : QBox × QBox :=
  (boxSub (f3HalfPointBox qb.1) (boxMul (slopeF3HalfBox qb) (boxPoint qb.1)),
   slopeF3HalfBox qb)

lemma secantF3HalfBox_sound {qb : QBox} (hql : 0 < qb.1) (hqh : 0 < qb.2)
    (hlt : qb.1 < qb.2) :
    Sound (secantF3HalfBox qb).1
        (f3Half (qval qb.1) - ((f3Half (qval qb.2) - f3Half (qval qb.1)) /
          (qval qb.2 - qval qb.1)) * qval qb.1) ∧
    Sound (secantF3HalfBox qb).2
        ((f3Half (qval qb.2) - f3Half (qval qb.1)) / (qval qb.2 - qval qb.1)) := by
  have hsl := slopeBox_sound (fqlo := f3HalfPointBox qb.1) (fqhi := f3HalfPointBox qb.2)
    (yl := f3Half (qval qb.1)) (yh := f3Half (qval qb.2)) (xl := qval qb.1) (xh := qval qb.2)
    (f3HalfPointBox_sound hql) (f3HalfPointBox_sound hqh) rfl rfl hlt
  have hA := boxSub_sound (f3HalfPointBox_sound hql)
    (boxMul_sound hsl (boxPoint_sound qb.1))
  have hA' : Sound (secantF3HalfBox qb).1
      (f3Half (qval qb.1) - ((f3Half (qval qb.2) - f3Half (qval qb.1)) /
        (qval qb.2 - qval qb.1)) * qval qb.1) := by
    simpa [secantF3HalfBox, slopeF3HalfBox] using hA
  exact ⟨hA', hsl⟩

def tangentSqrtBox (qb : QBox) : QBox × QBox :=
  (boxMul (sqrtPointBox qb.1) (ratBox 1 2),
   boxMul (fHalfPointBox qb.1) (ratBox 1 2))

lemma tangentSqrtBox_sound {qb : QBox} (hq : 0 < qb.1) :
    Sound (tangentSqrtBox qb).1 ((1 / 2 : ℝ) * Real.sqrt (qval qb.1)) ∧
    Sound (tangentSqrtBox qb).2 ((1 / 2 : ℝ) * fHalf (qval qb.1)) := by
  have h1 := boxMul_sound (sqrtPointBox_sound hq) (ratBox_sound (p := 1) (q := 2) (by norm_num))
  have h2 := boxMul_sound (fHalfPointBox_sound hq) (ratBox_sound (p := 1) (q := 2) (by norm_num))
  have h1' : Sound (boxMul (sqrtPointBox qb.1) (ratBox 1 2))
      ((1 / 2 : ℝ) * Real.sqrt (qval qb.1)) := by
    convert h1 using 1; ring
  have h2' : Sound (boxMul (fHalfPointBox qb.1) (ratBox 1 2))
      ((1 / 2 : ℝ) * fHalf (qval qb.1)) := by
    convert h2 using 1; ring
  exact ⟨h1', h2'⟩

def slopeSqrtBox (qb : QBox) : QBox :=
  slopeBox (sqrtPointBox qb.1) (sqrtPointBox qb.2) qb

def secantSqrtBox (qb : QBox) : QBox × QBox :=
  (boxSub (sqrtPointBox qb.1) (boxMul (slopeSqrtBox qb) (boxPoint qb.1)),
   slopeSqrtBox qb)

lemma secantSqrtBox_sound {qb : QBox} (hql : 0 < qb.1) (hqh : 0 < qb.2)
    (hlt : qb.1 < qb.2) :
    Sound (secantSqrtBox qb).1
        (Real.sqrt (qval qb.1) - ((Real.sqrt (qval qb.2) - Real.sqrt (qval qb.1)) /
          (qval qb.2 - qval qb.1)) * qval qb.1) ∧
    Sound (secantSqrtBox qb).2
        ((Real.sqrt (qval qb.2) - Real.sqrt (qval qb.1)) / (qval qb.2 - qval qb.1)) := by
  have hsl := slopeBox_sound (fqlo := sqrtPointBox qb.1) (fqhi := sqrtPointBox qb.2)
    (yl := Real.sqrt (qval qb.1)) (yh := Real.sqrt (qval qb.2)) (xl := qval qb.1) (xh := qval qb.2)
    (sqrtPointBox_sound hql) (sqrtPointBox_sound hqh) rfl rfl hlt
  have hA := boxSub_sound (sqrtPointBox_sound hql)
    (boxMul_sound hsl (boxPoint_sound qb.1))
  have hA' : Sound (secantSqrtBox qb).1
      (Real.sqrt (qval qb.1) - ((Real.sqrt (qval qb.2) - Real.sqrt (qval qb.1)) /
        (qval qb.2 - qval qb.1)) * qval qb.1) := by
    simpa [secantSqrtBox, slopeSqrtBox] using hA
  exact ⟨hA', hsl⟩


/-! ### Polynomial box helpers and linear-integral formulas -/

def poly123Box (C1 C2 C3 : QBox) (mb : MomBoxes) : QBox :=
  boxAdd (boxMul C1 mb.m1) (boxAdd (boxMul C2 mb.m2) (boxMul C3 mb.m3))

lemma poly123Box_sound {C1 C2 C3 : QBox} {x1 x2 x3 : ℝ} {mb : MomBoxes} {y1 y2 y3 : ℝ}
    (h1 : Sound C1 x1) (h2 : Sound C2 x2) (h3 : Sound C3 x3)
    (hm1 : Sound mb.m1 y1) (hm2 : Sound mb.m2 y2) (hm3 : Sound mb.m3 y3) :
    Sound (poly123Box C1 C2 C3 mb) (x1 * y1 + x2 * y2 + x3 * y3) := by
  have h := boxAdd_sound (boxMul_sound h1 hm1)
    (boxAdd_sound (boxMul_sound h2 hm2) (boxMul_sound h3 hm3))
  simpa [poly123Box, add_assoc] using h

def poly012Box (C0 C1 C2 : QBox) (mb : MomBoxes) : QBox :=
  boxAdd (boxMul C0 mb.m0) (boxAdd (boxMul C1 mb.m1) (boxMul C2 mb.m2))

lemma poly012Box_sound {C0 C1 C2 : QBox} {x0 x1 x2 : ℝ} {mb : MomBoxes} {y0 y1 y2 : ℝ}
    (h0 : Sound C0 x0) (h1 : Sound C1 x1) (h2 : Sound C2 x2)
    (hm0 : Sound mb.m0 y0) (hm1 : Sound mb.m1 y1) (hm2 : Sound mb.m2 y2) :
    Sound (poly012Box C0 C1 C2 mb) (x0 * y0 + x1 * y1 + x2 * y2) := by
  have h := boxAdd_sound (boxMul_sound h0 hm0)
    (boxAdd_sound (boxMul_sound h1 hm1) (boxMul_sound h2 hm2))
  simpa [poly012Box, add_assoc] using h

def cosPolyBox (C0 C1 C2 C3 : QBox) (mb : MomBoxes) : QBox :=
  boxAdd (boxMul C0 mb.k0) (boxAdd (boxMul C1 mb.k1)
    (boxAdd (boxMul C2 mb.k2) (boxMul C3 mb.k3)))

lemma cosPolyBox_sound {C0 C1 C2 C3 : QBox} {x0 x1 x2 x3 : ℝ}
    {mb : MomBoxes} {y0 y1 y2 y3 : ℝ}
    (h0 : Sound C0 x0) (h1 : Sound C1 x1) (h2 : Sound C2 x2) (h3 : Sound C3 x3)
    (hk0 : Sound mb.k0 y0) (hk1 : Sound mb.k1 y1) (hk2 : Sound mb.k2 y2) (hk3 : Sound mb.k3 y3) :
    Sound (cosPolyBox C0 C1 C2 C3 mb) (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) := by
  have h := boxAdd_sound (boxMul_sound h0 hk0)
    (boxAdd_sound (boxMul_sound h1 hk1)
      (boxAdd_sound (boxMul_sound h2 hk2) (boxMul_sound h3 hk3)))
  simpa [cosPolyBox, add_assoc] using h

lemma continuous_sin_pow (k : Nat) : Continuous (fun θ : ℝ => Real.sin θ ^ k) :=
  Real.continuous_sin.pow k

lemma continuous_sin_cos_pow (k : Nat) :
    Continuous (fun θ : ℝ => Real.sin θ ^ (2 * k) * Real.cos θ) :=
  (Real.continuous_sin.pow _).mul Real.continuous_cos

lemma integral_poly_sin3 (a b c1 c2 c3 : ℝ) (hab : a ≤ b) :
    (∫ θ in a..b, c1 * Real.sin θ ^ 2 + c2 * Real.sin θ ^ 4 + c3 * Real.sin θ ^ 6) =
      c1 * (antiSinEven 1 b - antiSinEven 1 a) +
      c2 * (antiSinEven 2 b - antiSinEven 2 a) +
      c3 * (antiSinEven 3 b - antiSinEven 3 a) := by
  have hint2 : IntervalIntegrable (fun θ : ℝ => c1 * Real.sin θ ^ 2) volume a b :=
    ((continuous_sin_pow 2).const_mul c1).continuousOn.intervalIntegrable_of_Icc (μ := volume) hab
  have hint4 : IntervalIntegrable (fun θ : ℝ => c2 * Real.sin θ ^ 4) volume a b :=
    ((continuous_sin_pow 4).const_mul c2).continuousOn.intervalIntegrable_of_Icc (μ := volume) hab
  have hint6 : IntervalIntegrable (fun θ : ℝ => c3 * Real.sin θ ^ 6) volume a b :=
    ((continuous_sin_pow 6).const_mul c3).continuousOn.intervalIntegrable_of_Icc (μ := volume) hab
  have hsplit : (fun θ : ℝ => c1 * Real.sin θ ^ 2 + c2 * Real.sin θ ^ 4 + c3 * Real.sin θ ^ 6) =
      fun θ : ℝ => (c1 * Real.sin θ ^ 2) + (c2 * Real.sin θ ^ 4 + c3 * Real.sin θ ^ 6) := by
    funext θ; ring
  rw [hsplit, intervalIntegral.integral_add hint2 (hint4.add hint6),
    intervalIntegral.integral_add hint4 hint6]
  have heq1 : ∀ c : ℝ, (fun θ : ℝ => c * Real.sin θ ^ 2) = fun θ : ℝ => c * (Real.sin θ ^ 2) := by intro c; rfl
  have h1 : (∫ θ in a..b, c1 * Real.sin θ ^ 2) = c1 * (antiSinEven 1 b - antiSinEven 1 a) := by
    rw [intervalIntegral.integral_const_mul, integral_sin_even_pow 1 a b]
  have h2 : (∫ θ in a..b, c2 * Real.sin θ ^ 4) = c2 * (antiSinEven 2 b - antiSinEven 2 a) := by
    rw [show (fun θ : ℝ => c2 * Real.sin θ ^ 4) = fun θ : ℝ => c2 * (Real.sin θ ^ (2 * 2)) by rfl]
    rw [intervalIntegral.integral_const_mul, integral_sin_even_pow 2 a b]
  have h3 : (∫ θ in a..b, c3 * Real.sin θ ^ 6) = c3 * (antiSinEven 3 b - antiSinEven 3 a) := by
    rw [show (fun θ : ℝ => c3 * Real.sin θ ^ 6) = fun θ : ℝ => c3 * (Real.sin θ ^ (2 * 3)) by rfl]
    rw [intervalIntegral.integral_const_mul, integral_sin_even_pow 3 a b]
  rw [h1, h2, h3]
  ring

lemma integral_poly_sin2 (a b c0 c1 c2 : ℝ) (hab : a ≤ b) :
    (∫ θ in a..b, c0 + c1 * Real.sin θ ^ 2 + c2 * Real.sin θ ^ 4) =
      c0 * (b - a) + c1 * (antiSinEven 1 b - antiSinEven 1 a) +
        c2 * (antiSinEven 2 b - antiSinEven 2 a) := by
  have hint0 : IntervalIntegrable (fun _ : ℝ => c0) volume a b := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun θ : ℝ => c1 * Real.sin θ ^ 2) volume a b :=
    ((continuous_sin_pow 2).const_mul c1).continuousOn.intervalIntegrable_of_Icc (μ := volume) hab
  have hint4 : IntervalIntegrable (fun θ : ℝ => c2 * Real.sin θ ^ 4) volume a b :=
    ((continuous_sin_pow 4).const_mul c2).continuousOn.intervalIntegrable_of_Icc (μ := volume) hab
  have hsplit : (fun θ : ℝ => c0 + c1 * Real.sin θ ^ 2 + c2 * Real.sin θ ^ 4) =
      fun θ : ℝ => c0 + (c1 * Real.sin θ ^ 2 + c2 * Real.sin θ ^ 4) := by
    funext θ; ring
  rw [hsplit, intervalIntegral.integral_add hint0 (hint2.add hint4),
    intervalIntegral.integral_add hint2 hint4, intervalIntegral.integral_const]
  have h1 : (∫ θ in a..b, c1 * Real.sin θ ^ 2) = c1 * (antiSinEven 1 b - antiSinEven 1 a) := by
    rw [intervalIntegral.integral_const_mul, integral_sin_even_pow 1 a b]
  have h2 : (∫ θ in a..b, c2 * Real.sin θ ^ 4) = c2 * (antiSinEven 2 b - antiSinEven 2 a) := by
    rw [show (fun θ : ℝ => c2 * Real.sin θ ^ 4) = fun θ : ℝ => c2 * (Real.sin θ ^ (2 * 2)) by rfl]
    rw [intervalIntegral.integral_const_mul, integral_sin_even_pow 2 a b]
  rw [h1, h2]
  simp [smul_eq_mul]
  ring

lemma integral_poly_cos3 (a b c0 c1 c2 c3 : ℝ) (hab : a ≤ b) :
    (∫ θ in a..b, c0 * Real.cos θ + c1 * (Real.sin θ ^ 2 * Real.cos θ) +
      c2 * (Real.sin θ ^ 4 * Real.cos θ) + c3 * (Real.sin θ ^ 6 * Real.cos θ)) =
      c0 * ((Real.sin b - Real.sin a) / ((2 * 0 + 1 : Nat) : ℝ)) +
      c1 * ((Real.sin b ^ 3 - Real.sin a ^ 3) / ((2 * 1 + 1 : Nat) : ℝ)) +
      c2 * ((Real.sin b ^ 5 - Real.sin a ^ 5) / ((2 * 2 + 1 : Nat) : ℝ)) +
      c3 * ((Real.sin b ^ 7 - Real.sin a ^ 7) / ((2 * 3 + 1 : Nat) : ℝ)) := by
  have hint k : IntervalIntegrable (fun θ : ℝ => Real.sin θ ^ (2 * k) * Real.cos θ) volume a b :=
    (continuous_sin_cos_pow k).continuousOn.intervalIntegrable_of_Icc (μ := volume) hab
  have h0 : IntervalIntegrable (fun θ : ℝ => c0 * (Real.sin θ ^ (2 * 0) * Real.cos θ)) volume a b :=
    (hint 0).const_mul c0
  have h1 : IntervalIntegrable (fun θ : ℝ => c1 * (Real.sin θ ^ (2 * 1) * Real.cos θ)) volume a b :=
    (hint 1).const_mul c1
  have h2 : IntervalIntegrable (fun θ : ℝ => c2 * (Real.sin θ ^ (2 * 2) * Real.cos θ)) volume a b :=
    (hint 2).const_mul c2
  have h3 : IntervalIntegrable (fun θ : ℝ => c3 * (Real.sin θ ^ (2 * 3) * Real.cos θ)) volume a b :=
    (hint 3).const_mul c3
  have hsplit : (fun θ : ℝ => c0 * Real.cos θ + c1 * (Real.sin θ ^ 2 * Real.cos θ) +
      c2 * (Real.sin θ ^ 4 * Real.cos θ) + c3 * (Real.sin θ ^ 6 * Real.cos θ)) =
      fun θ : ℝ => c0 * (Real.sin θ ^ (2 * 0) * Real.cos θ) +
        (c1 * (Real.sin θ ^ (2 * 1) * Real.cos θ) +
          (c2 * (Real.sin θ ^ (2 * 2) * Real.cos θ) + c3 * (Real.sin θ ^ (2 * 3) * Real.cos θ))) := by
    funext θ; norm_num; ring
  rw [hsplit, intervalIntegral.integral_add h0 (h1.add (h2.add h3)),
    intervalIntegral.integral_add h1 (h2.add h3), intervalIntegral.integral_add h2 h3]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_sin_cos_pow 0 a b, integral_sin_cos_pow 1 a b,
      integral_sin_cos_pow 2 a b, integral_sin_cos_pow 3 a b]
  norm_num
  ring


/-! ### Safe Q boxes and the `I`-type cell boxes -/

lemma qval_scale : qval SCALE = 1 := by
  unfold qval RSCALE
  field_simp [show (SCALE : ℝ) ≠ 0 by exact_mod_cast SCALE_pos.ne']

def qSafeBox (qb : QBox) : QBox :=
  let lo := max SCALE qb.1
  (lo, max (lo + 1) qb.2)

lemma qSafeBox_sound {qb : QBox} {x : ℝ} (hqb : Sound qb x) (hx1 : 1 ≤ x) :
    Sound (qSafeBox qb) x := by
  constructor
  · dsimp [qSafeBox]
    have hmax : max SCALE qb.1 = SCALE ∨ max SCALE qb.1 = qb.1 := by omega
    rcases hmax with h | h
    · rw [h, qval_scale]; exact hx1
    · rw [h]; exact hqb.1
  · dsimp [qSafeBox]
    have hle : qb.2 ≤ max (max SCALE qb.1 + 1) qb.2 := le_max_right _ _
    exact le_trans hqb.2 (qval_mono hle)

lemma qSafeBox_lt (qb : QBox) : (qSafeBox qb).1 < (qSafeBox qb).2 := by
  dsimp [qSafeBox]
  have h1 : max SCALE qb.1 + 1 ≤ max (max SCALE qb.1 + 1) qb.2 := le_max_left _ _
  omega

lemma qSafeBox_lo_pos (qb : QBox) : 0 < (qSafeBox qb).1 := by
  dsimp [qSafeBox]
  have hS : 0 < SCALE := SCALE_pos
  have : SCALE ≤ max SCALE qb.1 := le_max_left _ _
  linarith

def QI_poly (cb Ab : QBox) : QBox × QBox × QBox :=
  let d := boxSub (boxConst (-1)) cb
  (boxMul (boxSub cb Ab) (boxSub (boxConst 1) cb),
   boxMul d (boxSub (boxAdd (boxConst 1) Ab) (boxMul (boxConst 2) cb)),
   boxNeg (boxMul d d))

lemma QI_poly_sound {cb Ab : QBox} {c A : ℝ} (hc : Sound cb c) (hA : Sound Ab A) :
    Sound (QI_poly cb Ab).1 ((c - A) * (1 - c)) ∧
    Sound (QI_poly cb Ab).2.1 ((-1 - c) * (1 - 2 * c + A)) ∧
    Sound (QI_poly cb Ab).2.2 (-(-1 - c) ^ 2) := by
  dsimp [QI_poly]
  have hd : Sound (boxSub (boxConst (-1)) cb) (-1 - c) := by
    have h := boxSub_sound (boxConst_sound (-1)) hc
    convert h using 1; ring
  have h1 := boxMul_sound (boxSub_sound hc hA) (boxSub_sound (boxConst_sound 1) hc)
  have h2 := boxMul_sound hd (boxSub_sound (boxAdd_sound (boxConst_sound 1) hA)
    (boxMul_sound (boxConst_sound 2) hc))
  have h3 := boxNeg_sound (boxMul_sound hd hd)
  refine ⟨?_, ?_, ?_⟩
  · convert h1 using 1; ring
  · convert h2 using 1; ring
  · convert h3 using 1; ring

def QI_cell (cb Ab yb : QBox) : QBox :=
  let d := boxSub (boxConst (-1)) cb
  let tA := boxAdd (boxSub cb Ab) (boxMul d yb)
  let opos := boxSub (boxSub (boxConst 1) cb) (boxMul d yb)
  boxMul tA opos

lemma QI_cell_sound {cb Ab yb : QBox} {c A y : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hy : Sound yb y) :
    Sound (QI_cell cb Ab yb) ((c - A + (-1 - c) * y) * (1 - c - (-1 - c) * y)) := by
  dsimp [QI_cell]
  have hd : Sound (boxSub (boxConst (-1)) cb) (-1 - c) := by
    have h := boxSub_sound (boxConst_sound (-1)) hc
    convert h using 1; ring
  have htA := boxAdd_sound (boxSub_sound hc hA) (boxMul_sound hd hy)
  have hop := boxSub_sound (boxSub_sound (boxConst_sound 1) hc) (boxMul_sound hd hy)
  have h := boxMul_sound htA hop
  convert h using 1; ring

def sqPointBox (q : Int) : QBox := boxMul (boxPoint q) (boxPoint q)

def yCellBox (N j : Nat) : QBox :=
  let slo := max 0 (gridSinBox N j).1
  let shi := (gridSinBox N (j+1)).2
  ((sqPointBox slo).1, (sqPointBox shi).2)

lemma yCellBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi * (j : ℝ) / (2 * (N : ℝ)))
      (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ)))) :
    Sound (yCellBox N j) (Real.sin θ ^ 2) := by
  have hNpos : 0 < N := by omega
  have hjN : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  have hpi := pi_bounds
  have hθ0 : 0 ≤ θ := by
    have : 0 ≤ Real.pi * (j : ℝ) / (2 * (N : ℝ)) := by positivity
    exact le_trans this hθ.1
  have hb_pi0 : Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (N : ℝ))]
    rw [Nat.cast_add, Nat.cast_one]
    have h : Real.pi * ((j : ℝ) + 1) ≤ Real.pi * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hjN (le_of_lt Real.pi_pos)
    have he : Real.pi / 2 * (2 * (N : ℝ)) = Real.pi * (N : ℝ) := by ring
    linarith
  have hθpi2 : θ ≤ Real.pi / 2 := le_trans hθ.2 hb_pi0
  have ha_le_θ : Real.pi * (j : ℝ) / (2 * (N : ℝ)) ≤ θ := hθ.1
  have hθ_le_b : θ ≤ Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ)) := hθ.2
  have ha0 : 0 ≤ Real.pi * (j : ℝ) / (2 * (N : ℝ)) := by positivity
  have ha_pi : Real.pi * (j : ℝ) / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
    have hjle : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hj
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (N : ℝ))]
    have h := mul_le_mul_of_nonneg_left hjle (le_of_lt Real.pi_pos)
    have he : Real.pi / 2 * (2 * (N : ℝ)) = Real.pi * (N : ℝ) := by ring
    linarith
  have hb_pi : Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (N : ℝ))]
    have h : (j : ℝ) + 1 ≤ (N : ℝ) := hjN
    have h2 := mul_le_mul_of_nonneg_left h (le_of_lt Real.pi_pos)
    have he : Real.pi / 2 * (2 * (N : ℝ)) = Real.pi * (N : ℝ) := by ring
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hθ_pi : θ ≤ Real.pi / 2 := hθpi2
  have hθ_sin_mem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ0, Real.pi_pos], hθ_pi⟩
  have ha_sin_mem : Real.pi * (j : ℝ) / (2 * (N : ℝ)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [ha0, Real.pi_pos], ha_pi⟩
  have hb_sin_mem : Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [show (0:ℝ) ≤ Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ)) by positivity, Real.pi_pos], hb_pi⟩
  have hsin_mono_a : Real.sin (Real.pi * (j : ℝ) / (2 * (N : ℝ))) ≤ Real.sin θ :=
    Real.monotoneOn_sin ha_sin_mem hθ_sin_mem ha_le_θ
  have hsin_mono_b : Real.sin θ ≤ Real.sin (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))) :=
    Real.monotoneOn_sin hθ_sin_mem hb_sin_mem hθ_le_b
  have ha := gridTrig_sound hN j
  have hb := gridTrig_sound hN (j+1)
  have hsa : Sound (gridSinBox N j) (Real.sin (Real.pi * (j : ℝ) / (2 * (N : ℝ)))) := by
    simpa [gridSinBox] using ha.1
  have hsb : Sound (gridSinBox N (j+1)) (Real.sin (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ)))) := by
    simpa [gridSinBox] using hb.1
  have hsinθ_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hsl : qval (max 0 (gridSinBox N j).1) ≤ Real.sin θ := by
    by_cases h0 : (0 : Int) ≤ (gridSinBox N j).1
    · have hmax : max 0 (gridSinBox N j).1 = (gridSinBox N j).1 := max_eq_right h0
      rw [hmax]
      exact le_trans hsa.1 hsin_mono_a
    · have hmax : max 0 (gridSinBox N j).1 = 0 := max_eq_left (le_of_not_ge h0)
      rw [hmax, qval_zero]
      exact hsinθ_nonneg
  have hsu : Real.sin θ ≤ qval (gridSinBox N (j+1)).2 :=
    le_trans hsin_mono_b hsb.2
  have hsl_nonneg : 0 ≤ qval (max 0 (gridSinBox N j).1) := by
    rw [qval]; exact div_nonneg (by exact_mod_cast (le_max_left 0 (gridSinBox N j).1)) (le_of_lt RSCALE_pos)
  have hsu_nonneg : 0 ≤ qval (gridSinBox N (j+1)).2 := le_trans hsinθ_nonneg hsu
  have hsqlo : qval (sqPointBox (max 0 (gridSinBox N j).1)).1 ≤
      (qval (max 0 (gridSinBox N j).1)) ^ 2 := by
    have h := (boxMul_sound (boxPoint_sound (max 0 (gridSinBox N j).1))
      (boxPoint_sound (max 0 (gridSinBox N j).1))).1
    have h' := h
    simpa [sqPointBox, boxPoint, pow_two] using h'
  have hsqhi : (qval (gridSinBox N (j+1)).2) ^ 2 ≤
      qval (sqPointBox (gridSinBox N (j+1)).2).2 := by
    have h := (boxMul_sound (boxPoint_sound (gridSinBox N (j+1)).2)
      (boxPoint_sound (gridSinBox N (j+1)).2)).2
    have h' := h
    simpa [sqPointBox, boxPoint, pow_two] using h'
  have hsin_sq_low : (qval (max 0 (gridSinBox N j).1)) ^ 2 ≤ Real.sin θ ^ 2 := by
    exact sq_le_sq' (by linarith) hsl
  have hsin_sq_high : Real.sin θ ^ 2 ≤ (qval (gridSinBox N (j+1)).2) ^ 2 := by
    exact sq_le_sq' (by linarith) hsu
  constructor
  · dsimp [yCellBox]
    exact le_trans hsqlo hsin_sq_low
  · dsimp [yCellBox]
    exact le_trans hsin_sq_high hsqhi


/-! ### The `I` integral cell boxes -/

def I_cellQBox (N j : Nat) (cb Ab : QBox) : QBox :=
  qSafeBox (QI_cell cb Ab (yCellBox N j))

def I_polyAffine (twoD q0 q1 q2 Aq Bq : QBox) : QBox × QBox × QBox :=
  (boxMul twoD (boxAdd Aq (boxMul Bq q0)),
   boxMul twoD (boxMul Bq q1),
   boxMul twoD (boxMul Bq q2))

lemma I_polyAffine_sound {twoD q0 q1 q2 Aq Bq : QBox} {td q0v q1v q2v A0 B0 : ℝ}
    (h2d : Sound twoD td) (hq0 : Sound q0 q0v) (hq1 : Sound q1 q1v)
    (hq2 : Sound q2 q2v) (hA : Sound Aq A0) (hB : Sound Bq B0) :
    Sound (I_polyAffine twoD q0 q1 q2 Aq Bq).1 (td * (A0 + B0 * q0v)) ∧
    Sound (I_polyAffine twoD q0 q1 q2 Aq Bq).2.1 (td * (B0 * q1v)) ∧
    Sound (I_polyAffine twoD q0 q1 q2 Aq Bq).2.2 (td * (B0 * q2v)) := by
  dsimp [I_polyAffine]
  have h1 := boxMul_sound h2d (boxAdd_sound hA (boxMul_sound hB hq0))
  have h2 := boxMul_sound h2d (boxMul_sound hB hq1)
  have h3 := boxMul_sound h2d (boxMul_sound hB hq2)
  refine ⟨?_, ?_, ?_⟩
  · convert h1 using 1
  · convert h2 using 1
  · convert h3 using 1

def I_cellLow (N j : Nat) (cb Ab : QBox) : QBox :=
  let qb := I_cellQBox N j cb Ab
  let d := boxSub (boxConst (-1)) cb
  let twoD := boxMul (boxConst 2) d
  let qq := QI_poly cb Ab
  let tF := tangentFHalfBox qb
  let cc := I_polyAffine twoD qq.1 qq.2.1 qq.2.2 tF.1 tF.2
  poly123Box cc.1 cc.2.1 cc.2.2 (momentsAt N j)

def I_cellHigh (N j : Nat) (cb Ab : QBox) : QBox :=
  let qb := I_cellQBox N j cb Ab
  let d := boxSub (boxConst (-1)) cb
  let twoD := boxMul (boxConst 2) d
  let qq := QI_poly cb Ab
  let sF := secantFHalfBox qb
  let cc := I_polyAffine twoD qq.1 qq.2.1 qq.2.2 sF.1 sF.2
  poly123Box cc.1 cc.2.1 cc.2.2 (momentsAt N j)

def Qreal (c A θ : ℝ) : ℝ :=
  (c - A + (-1 - c) * Real.sin θ ^ 2) * (1 - c - (-1 - c) * Real.sin θ ^ 2)

def giGen (c A θ : ℝ) : ℝ :=
  2 * (-1 - c) * Real.sin θ ^ 2 / Real.sqrt (Qreal c A θ)

lemma Qreal_eq_poly (c A θ : ℝ) :
    Qreal c A θ =
      (c - A) * (1 - c) + ((-1 - c) * (1 - 2 * c + A)) * Real.sin θ ^ 2 +
        (-(-1 - c) ^ 2) * (Real.sin θ ^ 4) := by
  unfold Qreal
  ring

lemma cell_grid_basic {N j : Nat} (hN : 2 ≤ N) (hj : j < N) :
    let a : ℝ := Real.pi * (j : ℝ) / (2 * (N : ℝ))
    let b : ℝ := Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))
    a ≤ b ∧ 0 ≤ a ∧ b ≤ Real.pi / 2 := by
  intro a b
  have hNpos : 0 < N := by omega
  have hjN : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  constructor
  · dsimp [a, b]
    apply div_le_div_of_nonneg_right _ (le_of_lt (by positivity : (0:ℝ) < 2 * (N : ℝ)))
    apply mul_le_mul_of_nonneg_left _ (le_of_lt Real.pi_pos)
    push_cast; linarith
  constructor
  · dsimp [a]; positivity
  · dsimp [b]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (N : ℝ))]
    rw [Nat.cast_add, Nat.cast_one]
    have h : Real.pi * ((j : ℝ) + 1) ≤ Real.pi * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hjN (le_of_lt Real.pi_pos)
    have he : Real.pi / 2 * (2 * (N : ℝ)) = Real.pi * (N : ℝ) := by ring
    linarith

lemma giGen_continuousOn {c A a b : ℝ} (hQge : ∀ θ ∈ Set.Icc a b, 1 ≤ Qreal c A θ)
    (hab : a ≤ b) : ContinuousOn (fun θ : ℝ => giGen c A θ) (Set.Icc a b) := by
  have hQcont : Continuous (fun θ : ℝ => Qreal c A θ) := by unfold Qreal; fun_prop
  have hnum : Continuous (fun θ : ℝ => 2 * (-1 - c) * Real.sin θ ^ 2) := by fun_prop
  have hden : ContinuousOn (fun θ : ℝ => Real.sqrt (Qreal c A θ)) (Set.Icc a b) :=
    hQcont.continuousOn.sqrt
  have hne : ∀ θ ∈ Set.Icc a b, Real.sqrt (Qreal c A θ) ≠ 0 := by
    intro θ hθ
    exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (hQge θ hθ))).ne'
  exact (hnum.continuousOn).div hden hne

lemma I_cell_lower_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab : QBox} {c A : ℝ} (hc : Sound cb c) (hA : Sound Ab A) (hcneg : c < -1)
    (hQge : ∀ θ ∈ Set.Icc (Real.pi * (j : ℝ) / (2 * (N : ℝ)))
      (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))), 1 ≤ Qreal c A θ) :
    qval (I_cellLow N j cb Ab).1 ≤
      ∫ θ in (Real.pi * (j : ℝ) / (2 * (N : ℝ)))..(Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))),
        giGen c A θ := by
  let a : ℝ := Real.pi * (j : ℝ) / (2 * (N : ℝ))
  let b : ℝ := Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))
  have hbasic := cell_grid_basic hN hj
  have hab : a ≤ b := hbasic.1
  have hQge' : ∀ θ ∈ Set.Icc a b, 1 ≤ Qreal c A θ := by
    intro θ hθ; exact hQge θ (by simpa [a, b] using hθ)
  have hy := fun θ (hθ : θ ∈ Set.Icc a b) =>
    yCellBox_sound hN hj (θ := θ) (by simpa [a, b] using hθ)
  have hqraw : ∀ θ ∈ Set.Icc a b, Sound (QI_cell cb Ab (yCellBox N j)) (Qreal c A θ) := by
    intro θ hθ
    have h := QI_cell_sound hc hA (hy θ hθ)
    simpa [Qreal] using h
  have hqsafe : ∀ θ ∈ Set.Icc a b, Sound (I_cellQBox N j cb Ab) (Qreal c A θ) := by
    intro θ hθ
    have h := qSafeBox_sound (hqraw θ hθ) (hQge' θ hθ)
    simpa [I_cellQBox] using h
  let qb := I_cellQBox N j cb Ab
  have hlt : qb.1 < qb.2 := qSafeBox_lt _
  have hposint : 0 < qb.1 := qSafeBox_lo_pos _
  have hqlpos : 0 < qval qb.1 := by
    unfold qval; exact div_pos (by exact_mod_cast hposint) RSCALE_pos
  have htcoef := tangentFHalfBox_sound (qb := qb) hposint
  have hdq : Sound (boxSub (boxConst (-1)) cb) (-1 - c) := by
    have h := boxSub_sound (boxConst_sound (-1)) hc
    convert h using 1; ring
  have h2d : Sound (boxMul (boxConst 2) (boxSub (boxConst (-1)) cb)) (2 * (-1 - c)) := by
    have h := boxMul_sound (boxConst_sound 2) hdq
    convert h using 1
  have hpoly := QI_poly_sound hc hA
  let cc := I_polyAffine (boxMul (boxConst 2) (boxSub (boxConst (-1)) cb))
    (QI_poly cb Ab).1 (QI_poly cb Ab).2.1 (QI_poly cb Ab).2.2
    (tangentFHalfBox qb).1 (tangentFHalfBox qb).2
  have hcc := I_polyAffine_sound (twoD := boxMul (boxConst 2) (boxSub (boxConst (-1)) cb))
    (q0 := (QI_poly cb Ab).1) (q1 := (QI_poly cb Ab).2.1) (q2 := (QI_poly cb Ab).2.2)
    (Aq := (tangentFHalfBox qb).1) (Bq := (tangentFHalfBox qb).2)
    (td := 2 * (-1 - c)) (q0v := (c - A) * (1 - c))
    (q1v := (-1 - c) * (1 - 2 * c + A)) (q2v := -(-1 - c) ^ 2)
    (A0 := (3 / 2 : ℝ) * fHalf (qval qb.1))
    (B0 := -((1 / 2 : ℝ) * f3Half (qval qb.1)))
    h2d hpoly.1 hpoly.2.1 hpoly.2.2 htcoef.1 htcoef.2
  have hmb := momentsAt_sound (N := N) (j := j) hN
  have hpbox := poly123Box_sound
    (C1 := cc.1) (C2 := cc.2.1) (C3 := cc.2.2)
    (x1 := (2 * (-1 - c)) * ((3 / 2 : ℝ) * fHalf (qval qb.1) +
      (-((1 / 2 : ℝ) * f3Half (qval qb.1))) * ((c - A) * (1 - c))))
    (x2 := (2 * (-1 - c)) * ((-((1 / 2 : ℝ) * f3Half (qval qb.1))) *
      ((-1 - c) * (1 - 2 * c + A))))
    (x3 := (2 * (-1 - c)) * ((-((1 / 2 : ℝ) * f3Half (qval qb.1))) * (-(-1 - c) ^ 2)))
    (y1 := RMom j N 1) (y2 := RMom j N 2) (y3 := RMom j N 3)
    hcc.1 hcc.2.1 hcc.2.2 hmb.2.1 hmb.2.2.1 hmb.2.2.2.1
  -- pointwise integrand lower bound by the lower polynomial
  let c1 : ℝ := (2 * (-1 - c)) * ((3 / 2 : ℝ) * fHalf (qval qb.1) +
    (-((1 / 2 : ℝ) * f3Half (qval qb.1))) * ((c - A) * (1 - c)))
  let c2 : ℝ := (2 * (-1 - c)) * ((-((1 / 2 : ℝ) * f3Half (qval qb.1))) *
    ((-1 - c) * (1 - 2 * c + A)))
  let c3 : ℝ := (2 * (-1 - c)) * ((-((1 / 2 : ℝ) * f3Half (qval qb.1))) * (-(-1 - c) ^ 2))
  have hwt : 0 ≤ 2 * (-1 - c) := by linarith
  have hpt : ∀ θ ∈ Set.Icc a b,
      c1 * Real.sin θ ^ 2 + c2 * Real.sin θ ^ 4 + c3 * Real.sin θ ^ 6 ≤ giGen c A θ := by
    intro θ hθ
    have hqmem := hqsafe θ hθ
    have hqle_real : qval qb.1 ≤ qval qb.2 := qval_mono (le_of_lt hlt)
    have htan := tangent_fHalf_lower (ql := qval qb.1) (qh := qval qb.2)
      (m := qval qb.1) (q := Qreal c A θ) hqlpos (le_refl _) hqle_real
      hqmem.1 hqmem.2
    have hQpos : 0 < Qreal c A θ := lt_of_lt_of_le (by norm_num) (hQge' θ hθ)
    have hsqrtpos : 0 < Real.sqrt (Qreal c A θ) := Real.sqrt_pos.mpr hQpos
    have hweight_nonneg : 0 ≤ 2 * (-1 - c) * Real.sin θ ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left htan hweight_nonneg
    have hf : fHalf (Qreal c A θ) = 1 / Real.sqrt (Qreal c A θ) := rfl
    have hrhs : giGen c A θ = 2 * (-1 - c) * Real.sin θ ^ 2 * fHalf (Qreal c A θ) := by
      unfold giGen; rw [hf]; ring
    rw [hrhs]
    convert h1 using 1
    have hQpoly := Qreal_eq_poly c A θ
    dsimp [c1, c2, c3]
    rw [hQpoly]
    ring
  let P : ℝ → ℝ := fun θ => c1 * Real.sin θ ^ 2 + c2 * Real.sin θ ^ 4 + c3 * Real.sin θ ^ 6
  have hPcont : ContinuousOn P (Set.Icc a b) := by
    dsimp [P]
    exact ((((Real.continuous_sin.pow 2).const_mul c1).add
      ((Real.continuous_sin.pow 4).const_mul c2)).add
      ((Real.continuous_sin.pow 6).const_mul c3)).continuousOn
  have hPint : IntervalIntegrable P volume a b :=
    hPcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hGcont : ContinuousOn (fun θ : ℝ => giGen c A θ) (Set.Icc a b) :=
    giGen_continuousOn hQge' hab
  have hGint : IntervalIntegrable (fun θ : ℝ => giGen c A θ) volume a b :=
    hGcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hmono := intervalIntegral.integral_mono_on hab hPint hGint hpt
  have hPval := integral_poly_sin3 a b c1 c2 c3 hab
  have hRM : RMom j N 1 = antiSinEven 1 b - antiSinEven 1 a ∧
      RMom j N 2 = antiSinEven 2 b - antiSinEven 2 a ∧
      RMom j N 3 = antiSinEven 3 b - antiSinEven 3 a := by
    dsimp [RMom, a, b]; constructor <;> [rfl; constructor <;> [rfl; rfl]]
  have hpb : Sound (poly123Box cc.1 cc.2.1 cc.2.2 (momentsAt N j))
      (c1 * (antiSinEven 1 b - antiSinEven 1 a) +
       c2 * (antiSinEven 2 b - antiSinEven 2 a) +
       c3 * (antiSinEven 3 b - antiSinEven 3 a)) := by
    have h := hpbox
    rw [hRM.1, hRM.2.1, hRM.2.2] at h
    convert h using 1
  have hfin : qval (I_cellLow N j cb Ab).1 ≤
      c1 * (antiSinEven 1 b - antiSinEven 1 a) +
       c2 * (antiSinEven 2 b - antiSinEven 2 a) +
       c3 * (antiSinEven 3 b - antiSinEven 3 a) := by
    have hboxdef : I_cellLow N j cb Ab = poly123Box cc.1 cc.2.1 cc.2.2 (momentsAt N j) := by
      dsimp [I_cellLow, qb, cc, I_polyAffine]
    rw [hboxdef]
    exact hpb.1
  have hgoalP : qval (I_cellLow N j cb Ab).1 ≤ ∫ θ in a..b, P θ := by
    rw [hPval]
    exact hfin
  exact hgoalP.trans (by simpa [a, b] using hmono)

lemma I_cell_upper_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab : QBox} {c A : ℝ} (hc : Sound cb c) (hA : Sound Ab A) (hcneg : c < -1)
    (hQge : ∀ θ ∈ Set.Icc (Real.pi * (j : ℝ) / (2 * (N : ℝ)))
      (Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))), 1 ≤ Qreal c A θ) :
    (∫ θ in (Real.pi * (j : ℝ) / (2 * (N : ℝ)))..(Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))),
        giGen c A θ) ≤ qval (I_cellHigh N j cb Ab).2 := by
  let a : ℝ := Real.pi * (j : ℝ) / (2 * (N : ℝ))
  let b : ℝ := Real.pi * ((j + 1 : Nat) : ℝ) / (2 * (N : ℝ))
  have hbasic := cell_grid_basic hN hj
  have hab : a ≤ b := hbasic.1
  have hQge' : ∀ θ ∈ Set.Icc a b, 1 ≤ Qreal c A θ := by
    intro θ hθ; exact hQge θ (by simpa [a, b] using hθ)
  have hy := fun θ (hθ : θ ∈ Set.Icc a b) =>
    yCellBox_sound hN hj (θ := θ) (by simpa [a, b] using hθ)
  have hqraw : ∀ θ ∈ Set.Icc a b, Sound (QI_cell cb Ab (yCellBox N j)) (Qreal c A θ) := by
    intro θ hθ
    have h := QI_cell_sound hc hA (hy θ hθ)
    simpa [Qreal] using h
  have hqsafe : ∀ θ ∈ Set.Icc a b, Sound (I_cellQBox N j cb Ab) (Qreal c A θ) := by
    intro θ hθ
    have h := qSafeBox_sound (hqraw θ hθ) (hQge' θ hθ)
    simpa [I_cellQBox] using h
  let qb := I_cellQBox N j cb Ab
  have hlt : qb.1 < qb.2 := qSafeBox_lt _
  have hposint : 0 < qb.1 := qSafeBox_lo_pos _
  have hpos2 : 0 < qb.2 := lt_trans hposint hlt
  have hqlpos : 0 < qval qb.1 := by
    unfold qval; exact div_pos (by exact_mod_cast hposint) RSCALE_pos
  have hqhpos : 0 < qval qb.2 := by
    unfold qval; exact div_pos (by exact_mod_cast hpos2) RSCALE_pos
  have hqle_real : qval qb.1 ≤ qval qb.2 := qval_mono (le_of_lt hlt)
  have hlt_real : qval qb.1 < qval qb.2 := by
    unfold qval
    exact div_lt_div_of_pos_right (by exact_mod_cast hlt) RSCALE_pos
  have hscoef := secantFHalfBox_sound (qb := qb) hposint hpos2 hlt
  have hdq : Sound (boxSub (boxConst (-1)) cb) (-1 - c) := by
    have h := boxSub_sound (boxConst_sound (-1)) hc
    convert h using 1; ring
  have h2d : Sound (boxMul (boxConst 2) (boxSub (boxConst (-1)) cb)) (2 * (-1 - c)) := by
    have h := boxMul_sound (boxConst_sound 2) hdq
    convert h using 1
  have hpoly := QI_poly_sound hc hA
  let B0 : ℝ := (fHalf (qval qb.2) - fHalf (qval qb.1)) / (qval qb.2 - qval qb.1)
  let A0 : ℝ := fHalf (qval qb.1) - B0 * qval qb.1
  have hA0 : Sound (secantFHalfBox qb).1 A0 := hscoef.1
  have hB0 : Sound (secantFHalfBox qb).2 B0 := hscoef.2
  let cc := I_polyAffine (boxMul (boxConst 2) (boxSub (boxConst (-1)) cb))
    (QI_poly cb Ab).1 (QI_poly cb Ab).2.1 (QI_poly cb Ab).2.2
    (secantFHalfBox qb).1 (secantFHalfBox qb).2
  have hcc := I_polyAffine_sound (twoD := boxMul (boxConst 2) (boxSub (boxConst (-1)) cb))
    (q0 := (QI_poly cb Ab).1) (q1 := (QI_poly cb Ab).2.1) (q2 := (QI_poly cb Ab).2.2)
    (Aq := (secantFHalfBox qb).1) (Bq := (secantFHalfBox qb).2)
    (td := 2 * (-1 - c)) (q0v := (c - A) * (1 - c))
    (q1v := (-1 - c) * (1 - 2 * c + A)) (q2v := -(-1 - c) ^ 2)
    (A0 := A0) (B0 := B0) h2d hpoly.1 hpoly.2.1 hpoly.2.2 hA0 hB0
  have hmb := momentsAt_sound (N := N) (j := j) hN
  let c1 : ℝ := (2 * (-1 - c)) * (A0 + B0 * ((c - A) * (1 - c)))
  let c2 : ℝ := (2 * (-1 - c)) * (B0 * ((-1 - c) * (1 - 2 * c + A)))
  let c3 : ℝ := (2 * (-1 - c)) * (B0 * (-(-1 - c) ^ 2))
  have hpbox := poly123Box_sound
    (C1 := cc.1) (C2 := cc.2.1) (C3 := cc.2.2)
    (x1 := c1) (x2 := c2) (x3 := c3)
    (y1 := RMom j N 1) (y2 := RMom j N 2) (y3 := RMom j N 3)
    hcc.1 hcc.2.1 hcc.2.2 hmb.2.1 hmb.2.2.1 hmb.2.2.2.1
  have hwt : 0 ≤ 2 * (-1 - c) := by linarith
  have hpt : ∀ θ ∈ Set.Icc a b,
      giGen c A θ ≤ c1 * Real.sin θ ^ 2 + c2 * Real.sin θ ^ 4 + c3 * Real.sin θ ^ 6 := by
    intro θ hθ
    have hqmem := hqsafe θ hθ
    have hsec := secant_fHalf_upper (ql := qval qb.1) (qh := qval qb.2)
      (q := Qreal c A θ) hqlpos hqhpos hqmem.1 hqmem.2 hlt_real
    · have hweight_nonneg : 0 ≤ 2 * (-1 - c) * Real.sin θ ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hsec hweight_nonneg
      have hQpos : 0 < Qreal c A θ := lt_of_lt_of_le (by norm_num) (hQge' θ hθ)
      have hsqrtpos : 0 < Real.sqrt (Qreal c A θ) := Real.sqrt_pos.mpr hQpos
      have hf : fHalf (Qreal c A θ) = 1 / Real.sqrt (Qreal c A θ) := rfl
      have hlhs : giGen c A θ = 2 * (-1 - c) * Real.sin θ ^ 2 * fHalf (Qreal c A θ) := by
        unfold giGen; rw [hf]; ring
      rw [hlhs]
      convert h1 using 1
      have hQpoly := Qreal_eq_poly c A θ
      dsimp [c1, c2, c3, A0, B0]
      rw [hQpoly]
      ring
  let P : ℝ → ℝ := fun θ => c1 * Real.sin θ ^ 2 + c2 * Real.sin θ ^ 4 + c3 * Real.sin θ ^ 6
  have hPcont : ContinuousOn P (Set.Icc a b) := by
    dsimp [P]
    exact ((((Real.continuous_sin.pow 2).const_mul c1).add
      ((Real.continuous_sin.pow 4).const_mul c2)).add
      ((Real.continuous_sin.pow 6).const_mul c3)).continuousOn
  have hPint : IntervalIntegrable P volume a b :=
    hPcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hGcont : ContinuousOn (fun θ : ℝ => giGen c A θ) (Set.Icc a b) :=
    giGen_continuousOn hQge' hab
  have hGint : IntervalIntegrable (fun θ : ℝ => giGen c A θ) volume a b :=
    hGcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hmono := intervalIntegral.integral_mono_on hab hGint hPint hpt
  have hPval := integral_poly_sin3 a b c1 c2 c3 hab
  have hpb : Sound (poly123Box cc.1 cc.2.1 cc.2.2 (momentsAt N j))
      (c1 * (antiSinEven 1 b - antiSinEven 1 a) +
       c2 * (antiSinEven 2 b - antiSinEven 2 a) +
       c3 * (antiSinEven 3 b - antiSinEven 3 a)) := by
    have hRM1 : RMom j N 1 = antiSinEven 1 b - antiSinEven 1 a := rfl
    have hRM2 : RMom j N 2 = antiSinEven 2 b - antiSinEven 2 a := rfl
    have hRM3 : RMom j N 3 = antiSinEven 3 b - antiSinEven 3 a := rfl
    rw [← hRM1, ← hRM2, ← hRM3]
    exact hpbox
  have hhigh : c1 * (antiSinEven 1 b - antiSinEven 1 a) +
       c2 * (antiSinEven 2 b - antiSinEven 2 a) +
       c3 * (antiSinEven 3 b - antiSinEven 3 a) ≤ qval (I_cellHigh N j cb Ab).2 := by
    have hboxdef : I_cellHigh N j cb Ab = poly123Box cc.1 cc.2.1 cc.2.2 (momentsAt N j) := by
      dsimp [I_cellHigh, qb, cc, I_polyAffine]
    rw [hboxdef]
    exact hpb.2
  have htarget : (∫ θ in a..b, giGen c A θ) ≤
      c1 * (antiSinEven 1 b - antiSinEven 1 a) +
       c2 * (antiSinEven 2 b - antiSinEven 2 a) +
       c3 * (antiSinEven 3 b - antiSinEven 3 a) := by
    rw [← hPval]
    exact hmono
  exact htarget.trans hhigh
def gridAng (N k : Nat) : ℝ := Real.pi * (k : ℝ) / (2 * (N : ℝ))

lemma gridAng_zero (N : Nat) : gridAng N 0 = 0 := by simp [gridAng]
lemma gridAng_N {N : Nat} (hN : 0 < N) : gridAng N N = Real.pi / 2 := by
  dsimp [gridAng]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNne]

lemma qval_sum {α : Type*} (s : Finset α) (f : α → Int) :
    qval (∑ i ∈ s, f i) = ∑ i ∈ s, qval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qval_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, qval_add, ih]

lemma gIth_eq_giGen (c s θ : ℝ) : gIth c s θ = giGen c (Abar s) θ := by
  unfold gIth giGen Qreal
  have hsin : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hfac : 2 + (-1 - c) * Real.cos θ ^ 2 =
      1 - c - (-1 - c) * Real.sin θ ^ 2 := by
    have h1 : (2 + (-1 - c) * Real.cos θ ^ 2) -
        (1 - c - (-1 - c) * Real.sin θ ^ 2) =
        (-1 - c) * (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) := by ring
    rw [hsin] at h1
    linarith
  rw [hfac]
  congr 1
  congr 1
  ring

lemma Is_grid_bounds {N : Nat} (hN : 2 ≤ N) {cb Ab : QBox} {c A : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hcneg : c < -1)
    (hQge : ∀ j < N, ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j+1)),
      1 ≤ Qreal c A θ) :
    qval (∑ j ∈ Finset.range N, (I_cellLow N j cb Ab).1) ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 2), giGen c A θ ∧
      (∫ θ in (0 : ℝ)..(Real.pi / 2), giGen c A θ) ≤
        qval (∑ j ∈ Finset.range N, (I_cellHigh N j cb Ab).2) := by
  have hNpos : 0 < N := by omega
  have hlow_cell : ∀ j < N, qval (I_cellLow N j cb Ab).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j+1)), giGen c A θ := by
    intro j hj
    have h := I_cell_lower_sound hN hj hc hA hcneg (hQge j hj)
    simpa [gridAng] using h
  have high_cell : ∀ j < N,
      (∫ θ in (gridAng N j)..(gridAng N (j+1)), giGen c A θ) ≤
        qval (I_cellHigh N j cb Ab).2 := by
    intro j hj
    have h := I_cell_upper_sound hN hj hc hA hcneg (hQge j hj)
    simpa [gridAng] using h
  have hint : ∀ j < N, IntervalIntegrable (fun θ : ℝ => giGen c A θ) volume
      (gridAng N j) (gridAng N (j+1)) := by
    intro j hj
    have hb := cell_grid_basic hN hj
    have hab : gridAng N j ≤ gridAng N (j+1) := by simpa [gridAng] using hb.1
    have hcont := giGen_continuousOn (a := gridAng N j) (b := gridAng N (j+1))
      (hQge j hj) hab
    exact hcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hsumint := intervalIntegral.sum_integral_adjacent_intervals
    (a := gridAng N) (n := N) (f := fun θ : ℝ => giGen c A θ) (μ := volume) hint
  have h0 : gridAng N 0 = 0 := gridAng_zero N
  have hNend : gridAng N N = Real.pi / 2 := gridAng_N hNpos
  rw [h0, hNend] at hsumint
  constructor
  · have hsumlow : qval (∑ j ∈ Finset.range N, (I_cellLow N j cb Ab).1) =
        ∑ j ∈ Finset.range N, qval (I_cellLow N j cb Ab).1 := qval_sum _ _
    rw [hsumlow]
    calc ∑ j ∈ Finset.range N, qval (I_cellLow N j cb Ab).1
        ≤ ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j+1)), giGen c A θ :=
          Finset.sum_le_sum (fun j hj => hlow_cell j (Finset.mem_range.mp hj))
      _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), giGen c A θ := hsumint
  · have hsumhigh : qval (∑ j ∈ Finset.range N, (I_cellHigh N j cb Ab).2) =
        ∑ j ∈ Finset.range N, qval (I_cellHigh N j cb Ab).2 := qval_sum _ _
    rw [hsumhigh]
    calc (∫ θ in (0 : ℝ)..(Real.pi / 2), giGen c A θ)
        = ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j+1)), giGen c A θ := hsumint.symm
      _ ≤ ∑ j ∈ Finset.range N, qval (I_cellHigh N j cb Ab).2 :=
          Finset.sum_le_sum (fun j hj => high_cell j (Finset.mem_range.mp hj))

lemma Is_bounds {N : Nat} (hN : 2 ≤ N) {cb Ab : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hAlt : Abar s < c) (hcneg : c < -1)
    (hQge : ∀ j < N, ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j+1)),
      1 ≤ Qreal c (Abar s) θ) :
    qval (∑ j ∈ Finset.range N, (I_cellLow N j cb Ab).1) ≤ Is c s ∧
      Is c s ≤ qval (∑ j ∈ Finset.range N, (I_cellHigh N j cb Ab).2) := by
  have hg := Is_grid_bounds hN hc hA hcneg hQge
  have hIs : Is c s = ∫ θ in (0 : ℝ)..(Real.pi / 2), giGen c (Abar s) θ := by
    rw [Is_eq_theta c s hcneg hAlt]
    apply intervalIntegral.integral_congr
    intro θ _
    exact gIth_eq_giGen c s θ
  rw [hIs]
  exact hg


lemma ratBox_hi_le {p q : Int} (hq : 0 < q) :
    qval (ratBox p q).2 ≤ (p : ℝ) / q + 1 / RSCALE := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have ht : (ratBox p q).2 = (p * SCALE) / q + 1 := rfl
  rw [ht]
  have he := Int.ediv_mul_le (p * SCALE) (Int.ne_of_gt hq)
  have heR : (((p * SCALE) / q : Int) : ℝ) * (q : ℝ) ≤ (p : ℝ) * RSCALE := by
    have hc : (((p * SCALE) / q : Int) : ℝ) * (q : ℝ) ≤ ((p * SCALE : Int) : ℝ) := by
      exact_mod_cast he
    have hS : (SCALE : ℝ) = RSCALE := rfl
    rw [Int.cast_mul, hS] at hc
    exact hc
  have hfrac : (((p * SCALE) / q : Int) : ℝ) / RSCALE ≤ (p : ℝ) / q := by
    rw [div_le_div_iff₀ RSCALE_pos hqR]
    linarith [heR]
  have hval : qval ((p * SCALE) / q + 1) =
      (((p * SCALE) / q : Int) : ℝ) / RSCALE + 1 / RSCALE := by
    unfold qval; rw [Int.cast_add, Int.cast_one, add_div]
  rw [hval]
  linarith

lemma Qreal_ge_one {cb Ab : QBox} {c A : ℝ} (hc : Sound cb c) (hA : Sound Ab A)
    (hcneg : c < -1) (hca : 1 ≤ qval cb.1 - qval Ab.2) :
    ∀ θ : ℝ, 1 ≤ Qreal c A θ := by
  intro θ
  have hca' : 1 ≤ c - A := by
    have hcge : qval cb.1 ≤ c := hc.1
    have hAle : A ≤ qval Ab.2 := hA.2
    linarith
  have hd : 0 ≤ -1 - c := by linarith
  have hsin_nonneg : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hsin_le_one : Real.sin θ ^ 2 ≤ 1 := by
    have h := Real.sin_sq_add_cos_sq θ
    have := sq_nonneg (Real.cos θ)
    linarith
  have hfirst : 1 ≤ c - A + (-1 - c) * Real.sin θ ^ 2 := by
    have : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := mul_nonneg hd hsin_nonneg
    linarith
  have hsecond : 2 ≤ 1 - c - (-1 - c) * Real.sin θ ^ 2 := by
    have heq : 1 - c - (-1 - c) * Real.sin θ ^ 2 =
        2 + (-1 - c) * (1 - Real.sin θ ^ 2) := by ring
    rw [heq]
    have : 0 ≤ (-1 - c) * (1 - Real.sin θ ^ 2) := mul_nonneg hd (by linarith)
    linarith
  unfold Qreal
  nlinarith

end CD005Interval
