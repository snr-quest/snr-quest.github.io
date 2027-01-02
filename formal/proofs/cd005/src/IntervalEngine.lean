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
import GridTrigTables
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

def gridTrigSlow (N j : Nat) : QBox × QBox :=
  trigAt (sinHBox N) (cosHBox N) j

lemma gtab128_e0 : gtab128 0 = gridTrigSlow 128 0 := by decide +kernel
lemma gtab128_e1 : gtab128 1 = gridTrigSlow 128 1 := by
  have h : gtab128 1 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 0) := by decide +kernel
  rw [h, gtab128_e0]; rfl
lemma gtab128_e2 : gtab128 2 = gridTrigSlow 128 2 := by
  have h : gtab128 2 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 1) := by decide +kernel
  rw [h, gtab128_e1]; rfl
lemma gtab128_e3 : gtab128 3 = gridTrigSlow 128 3 := by
  have h : gtab128 3 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 2) := by decide +kernel
  rw [h, gtab128_e2]; rfl
lemma gtab128_e4 : gtab128 4 = gridTrigSlow 128 4 := by
  have h : gtab128 4 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 3) := by decide +kernel
  rw [h, gtab128_e3]; rfl
lemma gtab128_e5 : gtab128 5 = gridTrigSlow 128 5 := by
  have h : gtab128 5 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 4) := by decide +kernel
  rw [h, gtab128_e4]; rfl
lemma gtab128_e6 : gtab128 6 = gridTrigSlow 128 6 := by
  have h : gtab128 6 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 5) := by decide +kernel
  rw [h, gtab128_e5]; rfl
lemma gtab128_e7 : gtab128 7 = gridTrigSlow 128 7 := by
  have h : gtab128 7 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 6) := by decide +kernel
  rw [h, gtab128_e6]; rfl
lemma gtab128_e8 : gtab128 8 = gridTrigSlow 128 8 := by
  have h : gtab128 8 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 7) := by decide +kernel
  rw [h, gtab128_e7]; rfl
lemma gtab128_e9 : gtab128 9 = gridTrigSlow 128 9 := by
  have h : gtab128 9 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 8) := by decide +kernel
  rw [h, gtab128_e8]; rfl
lemma gtab128_e10 : gtab128 10 = gridTrigSlow 128 10 := by
  have h : gtab128 10 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 9) := by decide +kernel
  rw [h, gtab128_e9]; rfl
lemma gtab128_e11 : gtab128 11 = gridTrigSlow 128 11 := by
  have h : gtab128 11 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 10) := by decide +kernel
  rw [h, gtab128_e10]; rfl
lemma gtab128_e12 : gtab128 12 = gridTrigSlow 128 12 := by
  have h : gtab128 12 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 11) := by decide +kernel
  rw [h, gtab128_e11]; rfl
lemma gtab128_e13 : gtab128 13 = gridTrigSlow 128 13 := by
  have h : gtab128 13 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 12) := by decide +kernel
  rw [h, gtab128_e12]; rfl
lemma gtab128_e14 : gtab128 14 = gridTrigSlow 128 14 := by
  have h : gtab128 14 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 13) := by decide +kernel
  rw [h, gtab128_e13]; rfl
lemma gtab128_e15 : gtab128 15 = gridTrigSlow 128 15 := by
  have h : gtab128 15 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 14) := by decide +kernel
  rw [h, gtab128_e14]; rfl
lemma gtab128_e16 : gtab128 16 = gridTrigSlow 128 16 := by
  have h : gtab128 16 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 15) := by decide +kernel
  rw [h, gtab128_e15]; rfl
lemma gtab128_e17 : gtab128 17 = gridTrigSlow 128 17 := by
  have h : gtab128 17 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 16) := by decide +kernel
  rw [h, gtab128_e16]; rfl
lemma gtab128_e18 : gtab128 18 = gridTrigSlow 128 18 := by
  have h : gtab128 18 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 17) := by decide +kernel
  rw [h, gtab128_e17]; rfl
lemma gtab128_e19 : gtab128 19 = gridTrigSlow 128 19 := by
  have h : gtab128 19 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 18) := by decide +kernel
  rw [h, gtab128_e18]; rfl
lemma gtab128_e20 : gtab128 20 = gridTrigSlow 128 20 := by
  have h : gtab128 20 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 19) := by decide +kernel
  rw [h, gtab128_e19]; rfl
lemma gtab128_e21 : gtab128 21 = gridTrigSlow 128 21 := by
  have h : gtab128 21 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 20) := by decide +kernel
  rw [h, gtab128_e20]; rfl
lemma gtab128_e22 : gtab128 22 = gridTrigSlow 128 22 := by
  have h : gtab128 22 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 21) := by decide +kernel
  rw [h, gtab128_e21]; rfl
lemma gtab128_e23 : gtab128 23 = gridTrigSlow 128 23 := by
  have h : gtab128 23 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 22) := by decide +kernel
  rw [h, gtab128_e22]; rfl
lemma gtab128_e24 : gtab128 24 = gridTrigSlow 128 24 := by
  have h : gtab128 24 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 23) := by decide +kernel
  rw [h, gtab128_e23]; rfl
lemma gtab128_e25 : gtab128 25 = gridTrigSlow 128 25 := by
  have h : gtab128 25 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 24) := by decide +kernel
  rw [h, gtab128_e24]; rfl
lemma gtab128_e26 : gtab128 26 = gridTrigSlow 128 26 := by
  have h : gtab128 26 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 25) := by decide +kernel
  rw [h, gtab128_e25]; rfl
lemma gtab128_e27 : gtab128 27 = gridTrigSlow 128 27 := by
  have h : gtab128 27 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 26) := by decide +kernel
  rw [h, gtab128_e26]; rfl
lemma gtab128_e28 : gtab128 28 = gridTrigSlow 128 28 := by
  have h : gtab128 28 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 27) := by decide +kernel
  rw [h, gtab128_e27]; rfl
lemma gtab128_e29 : gtab128 29 = gridTrigSlow 128 29 := by
  have h : gtab128 29 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 28) := by decide +kernel
  rw [h, gtab128_e28]; rfl
lemma gtab128_e30 : gtab128 30 = gridTrigSlow 128 30 := by
  have h : gtab128 30 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 29) := by decide +kernel
  rw [h, gtab128_e29]; rfl
lemma gtab128_e31 : gtab128 31 = gridTrigSlow 128 31 := by
  have h : gtab128 31 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 30) := by decide +kernel
  rw [h, gtab128_e30]; rfl
lemma gtab128_e32 : gtab128 32 = gridTrigSlow 128 32 := by
  have h : gtab128 32 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 31) := by decide +kernel
  rw [h, gtab128_e31]; rfl
lemma gtab128_e33 : gtab128 33 = gridTrigSlow 128 33 := by
  have h : gtab128 33 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 32) := by decide +kernel
  rw [h, gtab128_e32]; rfl
lemma gtab128_e34 : gtab128 34 = gridTrigSlow 128 34 := by
  have h : gtab128 34 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 33) := by decide +kernel
  rw [h, gtab128_e33]; rfl
lemma gtab128_e35 : gtab128 35 = gridTrigSlow 128 35 := by
  have h : gtab128 35 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 34) := by decide +kernel
  rw [h, gtab128_e34]; rfl
lemma gtab128_e36 : gtab128 36 = gridTrigSlow 128 36 := by
  have h : gtab128 36 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 35) := by decide +kernel
  rw [h, gtab128_e35]; rfl
lemma gtab128_e37 : gtab128 37 = gridTrigSlow 128 37 := by
  have h : gtab128 37 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 36) := by decide +kernel
  rw [h, gtab128_e36]; rfl
lemma gtab128_e38 : gtab128 38 = gridTrigSlow 128 38 := by
  have h : gtab128 38 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 37) := by decide +kernel
  rw [h, gtab128_e37]; rfl
lemma gtab128_e39 : gtab128 39 = gridTrigSlow 128 39 := by
  have h : gtab128 39 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 38) := by decide +kernel
  rw [h, gtab128_e38]; rfl
lemma gtab128_e40 : gtab128 40 = gridTrigSlow 128 40 := by
  have h : gtab128 40 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 39) := by decide +kernel
  rw [h, gtab128_e39]; rfl
lemma gtab128_e41 : gtab128 41 = gridTrigSlow 128 41 := by
  have h : gtab128 41 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 40) := by decide +kernel
  rw [h, gtab128_e40]; rfl
lemma gtab128_e42 : gtab128 42 = gridTrigSlow 128 42 := by
  have h : gtab128 42 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 41) := by decide +kernel
  rw [h, gtab128_e41]; rfl
lemma gtab128_e43 : gtab128 43 = gridTrigSlow 128 43 := by
  have h : gtab128 43 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 42) := by decide +kernel
  rw [h, gtab128_e42]; rfl
lemma gtab128_e44 : gtab128 44 = gridTrigSlow 128 44 := by
  have h : gtab128 44 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 43) := by decide +kernel
  rw [h, gtab128_e43]; rfl
lemma gtab128_e45 : gtab128 45 = gridTrigSlow 128 45 := by
  have h : gtab128 45 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 44) := by decide +kernel
  rw [h, gtab128_e44]; rfl
lemma gtab128_e46 : gtab128 46 = gridTrigSlow 128 46 := by
  have h : gtab128 46 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 45) := by decide +kernel
  rw [h, gtab128_e45]; rfl
lemma gtab128_e47 : gtab128 47 = gridTrigSlow 128 47 := by
  have h : gtab128 47 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 46) := by decide +kernel
  rw [h, gtab128_e46]; rfl
lemma gtab128_e48 : gtab128 48 = gridTrigSlow 128 48 := by
  have h : gtab128 48 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 47) := by decide +kernel
  rw [h, gtab128_e47]; rfl
lemma gtab128_e49 : gtab128 49 = gridTrigSlow 128 49 := by
  have h : gtab128 49 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 48) := by decide +kernel
  rw [h, gtab128_e48]; rfl
lemma gtab128_e50 : gtab128 50 = gridTrigSlow 128 50 := by
  have h : gtab128 50 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 49) := by decide +kernel
  rw [h, gtab128_e49]; rfl
lemma gtab128_e51 : gtab128 51 = gridTrigSlow 128 51 := by
  have h : gtab128 51 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 50) := by decide +kernel
  rw [h, gtab128_e50]; rfl
lemma gtab128_e52 : gtab128 52 = gridTrigSlow 128 52 := by
  have h : gtab128 52 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 51) := by decide +kernel
  rw [h, gtab128_e51]; rfl
lemma gtab128_e53 : gtab128 53 = gridTrigSlow 128 53 := by
  have h : gtab128 53 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 52) := by decide +kernel
  rw [h, gtab128_e52]; rfl
lemma gtab128_e54 : gtab128 54 = gridTrigSlow 128 54 := by
  have h : gtab128 54 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 53) := by decide +kernel
  rw [h, gtab128_e53]; rfl
lemma gtab128_e55 : gtab128 55 = gridTrigSlow 128 55 := by
  have h : gtab128 55 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 54) := by decide +kernel
  rw [h, gtab128_e54]; rfl
lemma gtab128_e56 : gtab128 56 = gridTrigSlow 128 56 := by
  have h : gtab128 56 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 55) := by decide +kernel
  rw [h, gtab128_e55]; rfl
lemma gtab128_e57 : gtab128 57 = gridTrigSlow 128 57 := by
  have h : gtab128 57 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 56) := by decide +kernel
  rw [h, gtab128_e56]; rfl
lemma gtab128_e58 : gtab128 58 = gridTrigSlow 128 58 := by
  have h : gtab128 58 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 57) := by decide +kernel
  rw [h, gtab128_e57]; rfl
lemma gtab128_e59 : gtab128 59 = gridTrigSlow 128 59 := by
  have h : gtab128 59 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 58) := by decide +kernel
  rw [h, gtab128_e58]; rfl
lemma gtab128_e60 : gtab128 60 = gridTrigSlow 128 60 := by
  have h : gtab128 60 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 59) := by decide +kernel
  rw [h, gtab128_e59]; rfl
lemma gtab128_e61 : gtab128 61 = gridTrigSlow 128 61 := by
  have h : gtab128 61 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 60) := by decide +kernel
  rw [h, gtab128_e60]; rfl
lemma gtab128_e62 : gtab128 62 = gridTrigSlow 128 62 := by
  have h : gtab128 62 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 61) := by decide +kernel
  rw [h, gtab128_e61]; rfl
lemma gtab128_e63 : gtab128 63 = gridTrigSlow 128 63 := by
  have h : gtab128 63 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 62) := by decide +kernel
  rw [h, gtab128_e62]; rfl
lemma gtab128_e64 : gtab128 64 = gridTrigSlow 128 64 := by
  have h : gtab128 64 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 63) := by decide +kernel
  rw [h, gtab128_e63]; rfl
lemma gtab128_e65 : gtab128 65 = gridTrigSlow 128 65 := by
  have h : gtab128 65 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 64) := by decide +kernel
  rw [h, gtab128_e64]; rfl
lemma gtab128_e66 : gtab128 66 = gridTrigSlow 128 66 := by
  have h : gtab128 66 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 65) := by decide +kernel
  rw [h, gtab128_e65]; rfl
lemma gtab128_e67 : gtab128 67 = gridTrigSlow 128 67 := by
  have h : gtab128 67 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 66) := by decide +kernel
  rw [h, gtab128_e66]; rfl
lemma gtab128_e68 : gtab128 68 = gridTrigSlow 128 68 := by
  have h : gtab128 68 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 67) := by decide +kernel
  rw [h, gtab128_e67]; rfl
lemma gtab128_e69 : gtab128 69 = gridTrigSlow 128 69 := by
  have h : gtab128 69 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 68) := by decide +kernel
  rw [h, gtab128_e68]; rfl
lemma gtab128_e70 : gtab128 70 = gridTrigSlow 128 70 := by
  have h : gtab128 70 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 69) := by decide +kernel
  rw [h, gtab128_e69]; rfl
lemma gtab128_e71 : gtab128 71 = gridTrigSlow 128 71 := by
  have h : gtab128 71 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 70) := by decide +kernel
  rw [h, gtab128_e70]; rfl
lemma gtab128_e72 : gtab128 72 = gridTrigSlow 128 72 := by
  have h : gtab128 72 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 71) := by decide +kernel
  rw [h, gtab128_e71]; rfl
lemma gtab128_e73 : gtab128 73 = gridTrigSlow 128 73 := by
  have h : gtab128 73 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 72) := by decide +kernel
  rw [h, gtab128_e72]; rfl
lemma gtab128_e74 : gtab128 74 = gridTrigSlow 128 74 := by
  have h : gtab128 74 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 73) := by decide +kernel
  rw [h, gtab128_e73]; rfl
lemma gtab128_e75 : gtab128 75 = gridTrigSlow 128 75 := by
  have h : gtab128 75 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 74) := by decide +kernel
  rw [h, gtab128_e74]; rfl
lemma gtab128_e76 : gtab128 76 = gridTrigSlow 128 76 := by
  have h : gtab128 76 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 75) := by decide +kernel
  rw [h, gtab128_e75]; rfl
lemma gtab128_e77 : gtab128 77 = gridTrigSlow 128 77 := by
  have h : gtab128 77 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 76) := by decide +kernel
  rw [h, gtab128_e76]; rfl
lemma gtab128_e78 : gtab128 78 = gridTrigSlow 128 78 := by
  have h : gtab128 78 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 77) := by decide +kernel
  rw [h, gtab128_e77]; rfl
lemma gtab128_e79 : gtab128 79 = gridTrigSlow 128 79 := by
  have h : gtab128 79 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 78) := by decide +kernel
  rw [h, gtab128_e78]; rfl
lemma gtab128_e80 : gtab128 80 = gridTrigSlow 128 80 := by
  have h : gtab128 80 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 79) := by decide +kernel
  rw [h, gtab128_e79]; rfl
lemma gtab128_e81 : gtab128 81 = gridTrigSlow 128 81 := by
  have h : gtab128 81 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 80) := by decide +kernel
  rw [h, gtab128_e80]; rfl
lemma gtab128_e82 : gtab128 82 = gridTrigSlow 128 82 := by
  have h : gtab128 82 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 81) := by decide +kernel
  rw [h, gtab128_e81]; rfl
lemma gtab128_e83 : gtab128 83 = gridTrigSlow 128 83 := by
  have h : gtab128 83 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 82) := by decide +kernel
  rw [h, gtab128_e82]; rfl
lemma gtab128_e84 : gtab128 84 = gridTrigSlow 128 84 := by
  have h : gtab128 84 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 83) := by decide +kernel
  rw [h, gtab128_e83]; rfl
lemma gtab128_e85 : gtab128 85 = gridTrigSlow 128 85 := by
  have h : gtab128 85 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 84) := by decide +kernel
  rw [h, gtab128_e84]; rfl
lemma gtab128_e86 : gtab128 86 = gridTrigSlow 128 86 := by
  have h : gtab128 86 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 85) := by decide +kernel
  rw [h, gtab128_e85]; rfl
lemma gtab128_e87 : gtab128 87 = gridTrigSlow 128 87 := by
  have h : gtab128 87 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 86) := by decide +kernel
  rw [h, gtab128_e86]; rfl
lemma gtab128_e88 : gtab128 88 = gridTrigSlow 128 88 := by
  have h : gtab128 88 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 87) := by decide +kernel
  rw [h, gtab128_e87]; rfl
lemma gtab128_e89 : gtab128 89 = gridTrigSlow 128 89 := by
  have h : gtab128 89 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 88) := by decide +kernel
  rw [h, gtab128_e88]; rfl
lemma gtab128_e90 : gtab128 90 = gridTrigSlow 128 90 := by
  have h : gtab128 90 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 89) := by decide +kernel
  rw [h, gtab128_e89]; rfl
lemma gtab128_e91 : gtab128 91 = gridTrigSlow 128 91 := by
  have h : gtab128 91 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 90) := by decide +kernel
  rw [h, gtab128_e90]; rfl
lemma gtab128_e92 : gtab128 92 = gridTrigSlow 128 92 := by
  have h : gtab128 92 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 91) := by decide +kernel
  rw [h, gtab128_e91]; rfl
lemma gtab128_e93 : gtab128 93 = gridTrigSlow 128 93 := by
  have h : gtab128 93 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 92) := by decide +kernel
  rw [h, gtab128_e92]; rfl
lemma gtab128_e94 : gtab128 94 = gridTrigSlow 128 94 := by
  have h : gtab128 94 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 93) := by decide +kernel
  rw [h, gtab128_e93]; rfl
lemma gtab128_e95 : gtab128 95 = gridTrigSlow 128 95 := by
  have h : gtab128 95 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 94) := by decide +kernel
  rw [h, gtab128_e94]; rfl
lemma gtab128_e96 : gtab128 96 = gridTrigSlow 128 96 := by
  have h : gtab128 96 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 95) := by decide +kernel
  rw [h, gtab128_e95]; rfl
lemma gtab128_e97 : gtab128 97 = gridTrigSlow 128 97 := by
  have h : gtab128 97 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 96) := by decide +kernel
  rw [h, gtab128_e96]; rfl
lemma gtab128_e98 : gtab128 98 = gridTrigSlow 128 98 := by
  have h : gtab128 98 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 97) := by decide +kernel
  rw [h, gtab128_e97]; rfl
lemma gtab128_e99 : gtab128 99 = gridTrigSlow 128 99 := by
  have h : gtab128 99 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 98) := by decide +kernel
  rw [h, gtab128_e98]; rfl
lemma gtab128_e100 : gtab128 100 = gridTrigSlow 128 100 := by
  have h : gtab128 100 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 99) := by decide +kernel
  rw [h, gtab128_e99]; rfl
lemma gtab128_e101 : gtab128 101 = gridTrigSlow 128 101 := by
  have h : gtab128 101 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 100) := by decide +kernel
  rw [h, gtab128_e100]; rfl
lemma gtab128_e102 : gtab128 102 = gridTrigSlow 128 102 := by
  have h : gtab128 102 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 101) := by decide +kernel
  rw [h, gtab128_e101]; rfl
lemma gtab128_e103 : gtab128 103 = gridTrigSlow 128 103 := by
  have h : gtab128 103 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 102) := by decide +kernel
  rw [h, gtab128_e102]; rfl
lemma gtab128_e104 : gtab128 104 = gridTrigSlow 128 104 := by
  have h : gtab128 104 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 103) := by decide +kernel
  rw [h, gtab128_e103]; rfl
lemma gtab128_e105 : gtab128 105 = gridTrigSlow 128 105 := by
  have h : gtab128 105 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 104) := by decide +kernel
  rw [h, gtab128_e104]; rfl
lemma gtab128_e106 : gtab128 106 = gridTrigSlow 128 106 := by
  have h : gtab128 106 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 105) := by decide +kernel
  rw [h, gtab128_e105]; rfl
lemma gtab128_e107 : gtab128 107 = gridTrigSlow 128 107 := by
  have h : gtab128 107 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 106) := by decide +kernel
  rw [h, gtab128_e106]; rfl
lemma gtab128_e108 : gtab128 108 = gridTrigSlow 128 108 := by
  have h : gtab128 108 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 107) := by decide +kernel
  rw [h, gtab128_e107]; rfl
lemma gtab128_e109 : gtab128 109 = gridTrigSlow 128 109 := by
  have h : gtab128 109 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 108) := by decide +kernel
  rw [h, gtab128_e108]; rfl
lemma gtab128_e110 : gtab128 110 = gridTrigSlow 128 110 := by
  have h : gtab128 110 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 109) := by decide +kernel
  rw [h, gtab128_e109]; rfl
lemma gtab128_e111 : gtab128 111 = gridTrigSlow 128 111 := by
  have h : gtab128 111 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 110) := by decide +kernel
  rw [h, gtab128_e110]; rfl
lemma gtab128_e112 : gtab128 112 = gridTrigSlow 128 112 := by
  have h : gtab128 112 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 111) := by decide +kernel
  rw [h, gtab128_e111]; rfl
lemma gtab128_e113 : gtab128 113 = gridTrigSlow 128 113 := by
  have h : gtab128 113 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 112) := by decide +kernel
  rw [h, gtab128_e112]; rfl
lemma gtab128_e114 : gtab128 114 = gridTrigSlow 128 114 := by
  have h : gtab128 114 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 113) := by decide +kernel
  rw [h, gtab128_e113]; rfl
lemma gtab128_e115 : gtab128 115 = gridTrigSlow 128 115 := by
  have h : gtab128 115 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 114) := by decide +kernel
  rw [h, gtab128_e114]; rfl
lemma gtab128_e116 : gtab128 116 = gridTrigSlow 128 116 := by
  have h : gtab128 116 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 115) := by decide +kernel
  rw [h, gtab128_e115]; rfl
lemma gtab128_e117 : gtab128 117 = gridTrigSlow 128 117 := by
  have h : gtab128 117 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 116) := by decide +kernel
  rw [h, gtab128_e116]; rfl
lemma gtab128_e118 : gtab128 118 = gridTrigSlow 128 118 := by
  have h : gtab128 118 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 117) := by decide +kernel
  rw [h, gtab128_e117]; rfl
lemma gtab128_e119 : gtab128 119 = gridTrigSlow 128 119 := by
  have h : gtab128 119 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 118) := by decide +kernel
  rw [h, gtab128_e118]; rfl
lemma gtab128_e120 : gtab128 120 = gridTrigSlow 128 120 := by
  have h : gtab128 120 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 119) := by decide +kernel
  rw [h, gtab128_e119]; rfl
lemma gtab128_e121 : gtab128 121 = gridTrigSlow 128 121 := by
  have h : gtab128 121 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 120) := by decide +kernel
  rw [h, gtab128_e120]; rfl
lemma gtab128_e122 : gtab128 122 = gridTrigSlow 128 122 := by
  have h : gtab128 122 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 121) := by decide +kernel
  rw [h, gtab128_e121]; rfl
lemma gtab128_e123 : gtab128 123 = gridTrigSlow 128 123 := by
  have h : gtab128 123 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 122) := by decide +kernel
  rw [h, gtab128_e122]; rfl
lemma gtab128_e124 : gtab128 124 = gridTrigSlow 128 124 := by
  have h : gtab128 124 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 123) := by decide +kernel
  rw [h, gtab128_e123]; rfl
lemma gtab128_e125 : gtab128 125 = gridTrigSlow 128 125 := by
  have h : gtab128 125 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 124) := by decide +kernel
  rw [h, gtab128_e124]; rfl
lemma gtab128_e126 : gtab128 126 = gridTrigSlow 128 126 := by
  have h : gtab128 126 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 125) := by decide +kernel
  rw [h, gtab128_e125]; rfl
lemma gtab128_e127 : gtab128 127 = gridTrigSlow 128 127 := by
  have h : gtab128 127 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 126) := by decide +kernel
  rw [h, gtab128_e126]; rfl
lemma gtab128_e128 : gtab128 128 = gridTrigSlow 128 128 := by
  have h : gtab128 128 = trigStep (sinHBox 128) (cosHBox 128) (gtab128 127) := by decide +kernel
  rw [h, gtab128_e127]; rfl
lemma gtab128_eq : ∀ j, j < 129 → gtab128 j = gridTrigSlow 128 j
  | 0, _ => gtab128_e0
  | 1, _ => gtab128_e1
  | 2, _ => gtab128_e2
  | 3, _ => gtab128_e3
  | 4, _ => gtab128_e4
  | 5, _ => gtab128_e5
  | 6, _ => gtab128_e6
  | 7, _ => gtab128_e7
  | 8, _ => gtab128_e8
  | 9, _ => gtab128_e9
  | 10, _ => gtab128_e10
  | 11, _ => gtab128_e11
  | 12, _ => gtab128_e12
  | 13, _ => gtab128_e13
  | 14, _ => gtab128_e14
  | 15, _ => gtab128_e15
  | 16, _ => gtab128_e16
  | 17, _ => gtab128_e17
  | 18, _ => gtab128_e18
  | 19, _ => gtab128_e19
  | 20, _ => gtab128_e20
  | 21, _ => gtab128_e21
  | 22, _ => gtab128_e22
  | 23, _ => gtab128_e23
  | 24, _ => gtab128_e24
  | 25, _ => gtab128_e25
  | 26, _ => gtab128_e26
  | 27, _ => gtab128_e27
  | 28, _ => gtab128_e28
  | 29, _ => gtab128_e29
  | 30, _ => gtab128_e30
  | 31, _ => gtab128_e31
  | 32, _ => gtab128_e32
  | 33, _ => gtab128_e33
  | 34, _ => gtab128_e34
  | 35, _ => gtab128_e35
  | 36, _ => gtab128_e36
  | 37, _ => gtab128_e37
  | 38, _ => gtab128_e38
  | 39, _ => gtab128_e39
  | 40, _ => gtab128_e40
  | 41, _ => gtab128_e41
  | 42, _ => gtab128_e42
  | 43, _ => gtab128_e43
  | 44, _ => gtab128_e44
  | 45, _ => gtab128_e45
  | 46, _ => gtab128_e46
  | 47, _ => gtab128_e47
  | 48, _ => gtab128_e48
  | 49, _ => gtab128_e49
  | 50, _ => gtab128_e50
  | 51, _ => gtab128_e51
  | 52, _ => gtab128_e52
  | 53, _ => gtab128_e53
  | 54, _ => gtab128_e54
  | 55, _ => gtab128_e55
  | 56, _ => gtab128_e56
  | 57, _ => gtab128_e57
  | 58, _ => gtab128_e58
  | 59, _ => gtab128_e59
  | 60, _ => gtab128_e60
  | 61, _ => gtab128_e61
  | 62, _ => gtab128_e62
  | 63, _ => gtab128_e63
  | 64, _ => gtab128_e64
  | 65, _ => gtab128_e65
  | 66, _ => gtab128_e66
  | 67, _ => gtab128_e67
  | 68, _ => gtab128_e68
  | 69, _ => gtab128_e69
  | 70, _ => gtab128_e70
  | 71, _ => gtab128_e71
  | 72, _ => gtab128_e72
  | 73, _ => gtab128_e73
  | 74, _ => gtab128_e74
  | 75, _ => gtab128_e75
  | 76, _ => gtab128_e76
  | 77, _ => gtab128_e77
  | 78, _ => gtab128_e78
  | 79, _ => gtab128_e79
  | 80, _ => gtab128_e80
  | 81, _ => gtab128_e81
  | 82, _ => gtab128_e82
  | 83, _ => gtab128_e83
  | 84, _ => gtab128_e84
  | 85, _ => gtab128_e85
  | 86, _ => gtab128_e86
  | 87, _ => gtab128_e87
  | 88, _ => gtab128_e88
  | 89, _ => gtab128_e89
  | 90, _ => gtab128_e90
  | 91, _ => gtab128_e91
  | 92, _ => gtab128_e92
  | 93, _ => gtab128_e93
  | 94, _ => gtab128_e94
  | 95, _ => gtab128_e95
  | 96, _ => gtab128_e96
  | 97, _ => gtab128_e97
  | 98, _ => gtab128_e98
  | 99, _ => gtab128_e99
  | 100, _ => gtab128_e100
  | 101, _ => gtab128_e101
  | 102, _ => gtab128_e102
  | 103, _ => gtab128_e103
  | 104, _ => gtab128_e104
  | 105, _ => gtab128_e105
  | 106, _ => gtab128_e106
  | 107, _ => gtab128_e107
  | 108, _ => gtab128_e108
  | 109, _ => gtab128_e109
  | 110, _ => gtab128_e110
  | 111, _ => gtab128_e111
  | 112, _ => gtab128_e112
  | 113, _ => gtab128_e113
  | 114, _ => gtab128_e114
  | 115, _ => gtab128_e115
  | 116, _ => gtab128_e116
  | 117, _ => gtab128_e117
  | 118, _ => gtab128_e118
  | 119, _ => gtab128_e119
  | 120, _ => gtab128_e120
  | 121, _ => gtab128_e121
  | 122, _ => gtab128_e122
  | 123, _ => gtab128_e123
  | 124, _ => gtab128_e124
  | 125, _ => gtab128_e125
  | 126, _ => gtab128_e126
  | 127, _ => gtab128_e127
  | 128, _ => gtab128_e128
  | k + 129, h => absurd h (by omega)

lemma gtab192_e0 : gtab192 0 = gridTrigSlow 192 0 := by decide +kernel
lemma gtab192_e1 : gtab192 1 = gridTrigSlow 192 1 := by
  have h : gtab192 1 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 0) := by decide +kernel
  rw [h, gtab192_e0]; rfl
lemma gtab192_e2 : gtab192 2 = gridTrigSlow 192 2 := by
  have h : gtab192 2 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 1) := by decide +kernel
  rw [h, gtab192_e1]; rfl
lemma gtab192_e3 : gtab192 3 = gridTrigSlow 192 3 := by
  have h : gtab192 3 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 2) := by decide +kernel
  rw [h, gtab192_e2]; rfl
lemma gtab192_e4 : gtab192 4 = gridTrigSlow 192 4 := by
  have h : gtab192 4 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 3) := by decide +kernel
  rw [h, gtab192_e3]; rfl
lemma gtab192_e5 : gtab192 5 = gridTrigSlow 192 5 := by
  have h : gtab192 5 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 4) := by decide +kernel
  rw [h, gtab192_e4]; rfl
lemma gtab192_e6 : gtab192 6 = gridTrigSlow 192 6 := by
  have h : gtab192 6 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 5) := by decide +kernel
  rw [h, gtab192_e5]; rfl
lemma gtab192_e7 : gtab192 7 = gridTrigSlow 192 7 := by
  have h : gtab192 7 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 6) := by decide +kernel
  rw [h, gtab192_e6]; rfl
lemma gtab192_e8 : gtab192 8 = gridTrigSlow 192 8 := by
  have h : gtab192 8 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 7) := by decide +kernel
  rw [h, gtab192_e7]; rfl
lemma gtab192_e9 : gtab192 9 = gridTrigSlow 192 9 := by
  have h : gtab192 9 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 8) := by decide +kernel
  rw [h, gtab192_e8]; rfl
lemma gtab192_e10 : gtab192 10 = gridTrigSlow 192 10 := by
  have h : gtab192 10 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 9) := by decide +kernel
  rw [h, gtab192_e9]; rfl
lemma gtab192_e11 : gtab192 11 = gridTrigSlow 192 11 := by
  have h : gtab192 11 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 10) := by decide +kernel
  rw [h, gtab192_e10]; rfl
lemma gtab192_e12 : gtab192 12 = gridTrigSlow 192 12 := by
  have h : gtab192 12 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 11) := by decide +kernel
  rw [h, gtab192_e11]; rfl
lemma gtab192_e13 : gtab192 13 = gridTrigSlow 192 13 := by
  have h : gtab192 13 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 12) := by decide +kernel
  rw [h, gtab192_e12]; rfl
lemma gtab192_e14 : gtab192 14 = gridTrigSlow 192 14 := by
  have h : gtab192 14 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 13) := by decide +kernel
  rw [h, gtab192_e13]; rfl
lemma gtab192_e15 : gtab192 15 = gridTrigSlow 192 15 := by
  have h : gtab192 15 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 14) := by decide +kernel
  rw [h, gtab192_e14]; rfl
lemma gtab192_e16 : gtab192 16 = gridTrigSlow 192 16 := by
  have h : gtab192 16 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 15) := by decide +kernel
  rw [h, gtab192_e15]; rfl
lemma gtab192_e17 : gtab192 17 = gridTrigSlow 192 17 := by
  have h : gtab192 17 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 16) := by decide +kernel
  rw [h, gtab192_e16]; rfl
lemma gtab192_e18 : gtab192 18 = gridTrigSlow 192 18 := by
  have h : gtab192 18 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 17) := by decide +kernel
  rw [h, gtab192_e17]; rfl
lemma gtab192_e19 : gtab192 19 = gridTrigSlow 192 19 := by
  have h : gtab192 19 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 18) := by decide +kernel
  rw [h, gtab192_e18]; rfl
lemma gtab192_e20 : gtab192 20 = gridTrigSlow 192 20 := by
  have h : gtab192 20 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 19) := by decide +kernel
  rw [h, gtab192_e19]; rfl
lemma gtab192_e21 : gtab192 21 = gridTrigSlow 192 21 := by
  have h : gtab192 21 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 20) := by decide +kernel
  rw [h, gtab192_e20]; rfl
lemma gtab192_e22 : gtab192 22 = gridTrigSlow 192 22 := by
  have h : gtab192 22 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 21) := by decide +kernel
  rw [h, gtab192_e21]; rfl
lemma gtab192_e23 : gtab192 23 = gridTrigSlow 192 23 := by
  have h : gtab192 23 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 22) := by decide +kernel
  rw [h, gtab192_e22]; rfl
lemma gtab192_e24 : gtab192 24 = gridTrigSlow 192 24 := by
  have h : gtab192 24 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 23) := by decide +kernel
  rw [h, gtab192_e23]; rfl
lemma gtab192_e25 : gtab192 25 = gridTrigSlow 192 25 := by
  have h : gtab192 25 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 24) := by decide +kernel
  rw [h, gtab192_e24]; rfl
lemma gtab192_e26 : gtab192 26 = gridTrigSlow 192 26 := by
  have h : gtab192 26 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 25) := by decide +kernel
  rw [h, gtab192_e25]; rfl
lemma gtab192_e27 : gtab192 27 = gridTrigSlow 192 27 := by
  have h : gtab192 27 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 26) := by decide +kernel
  rw [h, gtab192_e26]; rfl
lemma gtab192_e28 : gtab192 28 = gridTrigSlow 192 28 := by
  have h : gtab192 28 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 27) := by decide +kernel
  rw [h, gtab192_e27]; rfl
lemma gtab192_e29 : gtab192 29 = gridTrigSlow 192 29 := by
  have h : gtab192 29 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 28) := by decide +kernel
  rw [h, gtab192_e28]; rfl
lemma gtab192_e30 : gtab192 30 = gridTrigSlow 192 30 := by
  have h : gtab192 30 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 29) := by decide +kernel
  rw [h, gtab192_e29]; rfl
lemma gtab192_e31 : gtab192 31 = gridTrigSlow 192 31 := by
  have h : gtab192 31 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 30) := by decide +kernel
  rw [h, gtab192_e30]; rfl
lemma gtab192_e32 : gtab192 32 = gridTrigSlow 192 32 := by
  have h : gtab192 32 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 31) := by decide +kernel
  rw [h, gtab192_e31]; rfl
lemma gtab192_e33 : gtab192 33 = gridTrigSlow 192 33 := by
  have h : gtab192 33 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 32) := by decide +kernel
  rw [h, gtab192_e32]; rfl
lemma gtab192_e34 : gtab192 34 = gridTrigSlow 192 34 := by
  have h : gtab192 34 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 33) := by decide +kernel
  rw [h, gtab192_e33]; rfl
lemma gtab192_e35 : gtab192 35 = gridTrigSlow 192 35 := by
  have h : gtab192 35 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 34) := by decide +kernel
  rw [h, gtab192_e34]; rfl
lemma gtab192_e36 : gtab192 36 = gridTrigSlow 192 36 := by
  have h : gtab192 36 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 35) := by decide +kernel
  rw [h, gtab192_e35]; rfl
lemma gtab192_e37 : gtab192 37 = gridTrigSlow 192 37 := by
  have h : gtab192 37 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 36) := by decide +kernel
  rw [h, gtab192_e36]; rfl
lemma gtab192_e38 : gtab192 38 = gridTrigSlow 192 38 := by
  have h : gtab192 38 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 37) := by decide +kernel
  rw [h, gtab192_e37]; rfl
lemma gtab192_e39 : gtab192 39 = gridTrigSlow 192 39 := by
  have h : gtab192 39 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 38) := by decide +kernel
  rw [h, gtab192_e38]; rfl
lemma gtab192_e40 : gtab192 40 = gridTrigSlow 192 40 := by
  have h : gtab192 40 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 39) := by decide +kernel
  rw [h, gtab192_e39]; rfl
lemma gtab192_e41 : gtab192 41 = gridTrigSlow 192 41 := by
  have h : gtab192 41 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 40) := by decide +kernel
  rw [h, gtab192_e40]; rfl
lemma gtab192_e42 : gtab192 42 = gridTrigSlow 192 42 := by
  have h : gtab192 42 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 41) := by decide +kernel
  rw [h, gtab192_e41]; rfl
lemma gtab192_e43 : gtab192 43 = gridTrigSlow 192 43 := by
  have h : gtab192 43 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 42) := by decide +kernel
  rw [h, gtab192_e42]; rfl
lemma gtab192_e44 : gtab192 44 = gridTrigSlow 192 44 := by
  have h : gtab192 44 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 43) := by decide +kernel
  rw [h, gtab192_e43]; rfl
lemma gtab192_e45 : gtab192 45 = gridTrigSlow 192 45 := by
  have h : gtab192 45 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 44) := by decide +kernel
  rw [h, gtab192_e44]; rfl
lemma gtab192_e46 : gtab192 46 = gridTrigSlow 192 46 := by
  have h : gtab192 46 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 45) := by decide +kernel
  rw [h, gtab192_e45]; rfl
lemma gtab192_e47 : gtab192 47 = gridTrigSlow 192 47 := by
  have h : gtab192 47 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 46) := by decide +kernel
  rw [h, gtab192_e46]; rfl
lemma gtab192_e48 : gtab192 48 = gridTrigSlow 192 48 := by
  have h : gtab192 48 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 47) := by decide +kernel
  rw [h, gtab192_e47]; rfl
lemma gtab192_e49 : gtab192 49 = gridTrigSlow 192 49 := by
  have h : gtab192 49 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 48) := by decide +kernel
  rw [h, gtab192_e48]; rfl
lemma gtab192_e50 : gtab192 50 = gridTrigSlow 192 50 := by
  have h : gtab192 50 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 49) := by decide +kernel
  rw [h, gtab192_e49]; rfl
lemma gtab192_e51 : gtab192 51 = gridTrigSlow 192 51 := by
  have h : gtab192 51 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 50) := by decide +kernel
  rw [h, gtab192_e50]; rfl
lemma gtab192_e52 : gtab192 52 = gridTrigSlow 192 52 := by
  have h : gtab192 52 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 51) := by decide +kernel
  rw [h, gtab192_e51]; rfl
lemma gtab192_e53 : gtab192 53 = gridTrigSlow 192 53 := by
  have h : gtab192 53 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 52) := by decide +kernel
  rw [h, gtab192_e52]; rfl
lemma gtab192_e54 : gtab192 54 = gridTrigSlow 192 54 := by
  have h : gtab192 54 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 53) := by decide +kernel
  rw [h, gtab192_e53]; rfl
lemma gtab192_e55 : gtab192 55 = gridTrigSlow 192 55 := by
  have h : gtab192 55 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 54) := by decide +kernel
  rw [h, gtab192_e54]; rfl
lemma gtab192_e56 : gtab192 56 = gridTrigSlow 192 56 := by
  have h : gtab192 56 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 55) := by decide +kernel
  rw [h, gtab192_e55]; rfl
lemma gtab192_e57 : gtab192 57 = gridTrigSlow 192 57 := by
  have h : gtab192 57 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 56) := by decide +kernel
  rw [h, gtab192_e56]; rfl
lemma gtab192_e58 : gtab192 58 = gridTrigSlow 192 58 := by
  have h : gtab192 58 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 57) := by decide +kernel
  rw [h, gtab192_e57]; rfl
lemma gtab192_e59 : gtab192 59 = gridTrigSlow 192 59 := by
  have h : gtab192 59 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 58) := by decide +kernel
  rw [h, gtab192_e58]; rfl
lemma gtab192_e60 : gtab192 60 = gridTrigSlow 192 60 := by
  have h : gtab192 60 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 59) := by decide +kernel
  rw [h, gtab192_e59]; rfl
lemma gtab192_e61 : gtab192 61 = gridTrigSlow 192 61 := by
  have h : gtab192 61 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 60) := by decide +kernel
  rw [h, gtab192_e60]; rfl
lemma gtab192_e62 : gtab192 62 = gridTrigSlow 192 62 := by
  have h : gtab192 62 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 61) := by decide +kernel
  rw [h, gtab192_e61]; rfl
lemma gtab192_e63 : gtab192 63 = gridTrigSlow 192 63 := by
  have h : gtab192 63 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 62) := by decide +kernel
  rw [h, gtab192_e62]; rfl
lemma gtab192_e64 : gtab192 64 = gridTrigSlow 192 64 := by
  have h : gtab192 64 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 63) := by decide +kernel
  rw [h, gtab192_e63]; rfl
lemma gtab192_e65 : gtab192 65 = gridTrigSlow 192 65 := by
  have h : gtab192 65 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 64) := by decide +kernel
  rw [h, gtab192_e64]; rfl
lemma gtab192_e66 : gtab192 66 = gridTrigSlow 192 66 := by
  have h : gtab192 66 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 65) := by decide +kernel
  rw [h, gtab192_e65]; rfl
lemma gtab192_e67 : gtab192 67 = gridTrigSlow 192 67 := by
  have h : gtab192 67 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 66) := by decide +kernel
  rw [h, gtab192_e66]; rfl
lemma gtab192_e68 : gtab192 68 = gridTrigSlow 192 68 := by
  have h : gtab192 68 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 67) := by decide +kernel
  rw [h, gtab192_e67]; rfl
lemma gtab192_e69 : gtab192 69 = gridTrigSlow 192 69 := by
  have h : gtab192 69 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 68) := by decide +kernel
  rw [h, gtab192_e68]; rfl
lemma gtab192_e70 : gtab192 70 = gridTrigSlow 192 70 := by
  have h : gtab192 70 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 69) := by decide +kernel
  rw [h, gtab192_e69]; rfl
lemma gtab192_e71 : gtab192 71 = gridTrigSlow 192 71 := by
  have h : gtab192 71 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 70) := by decide +kernel
  rw [h, gtab192_e70]; rfl
lemma gtab192_e72 : gtab192 72 = gridTrigSlow 192 72 := by
  have h : gtab192 72 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 71) := by decide +kernel
  rw [h, gtab192_e71]; rfl
lemma gtab192_e73 : gtab192 73 = gridTrigSlow 192 73 := by
  have h : gtab192 73 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 72) := by decide +kernel
  rw [h, gtab192_e72]; rfl
lemma gtab192_e74 : gtab192 74 = gridTrigSlow 192 74 := by
  have h : gtab192 74 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 73) := by decide +kernel
  rw [h, gtab192_e73]; rfl
lemma gtab192_e75 : gtab192 75 = gridTrigSlow 192 75 := by
  have h : gtab192 75 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 74) := by decide +kernel
  rw [h, gtab192_e74]; rfl
lemma gtab192_e76 : gtab192 76 = gridTrigSlow 192 76 := by
  have h : gtab192 76 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 75) := by decide +kernel
  rw [h, gtab192_e75]; rfl
lemma gtab192_e77 : gtab192 77 = gridTrigSlow 192 77 := by
  have h : gtab192 77 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 76) := by decide +kernel
  rw [h, gtab192_e76]; rfl
lemma gtab192_e78 : gtab192 78 = gridTrigSlow 192 78 := by
  have h : gtab192 78 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 77) := by decide +kernel
  rw [h, gtab192_e77]; rfl
lemma gtab192_e79 : gtab192 79 = gridTrigSlow 192 79 := by
  have h : gtab192 79 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 78) := by decide +kernel
  rw [h, gtab192_e78]; rfl
lemma gtab192_e80 : gtab192 80 = gridTrigSlow 192 80 := by
  have h : gtab192 80 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 79) := by decide +kernel
  rw [h, gtab192_e79]; rfl
lemma gtab192_e81 : gtab192 81 = gridTrigSlow 192 81 := by
  have h : gtab192 81 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 80) := by decide +kernel
  rw [h, gtab192_e80]; rfl
lemma gtab192_e82 : gtab192 82 = gridTrigSlow 192 82 := by
  have h : gtab192 82 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 81) := by decide +kernel
  rw [h, gtab192_e81]; rfl
lemma gtab192_e83 : gtab192 83 = gridTrigSlow 192 83 := by
  have h : gtab192 83 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 82) := by decide +kernel
  rw [h, gtab192_e82]; rfl
lemma gtab192_e84 : gtab192 84 = gridTrigSlow 192 84 := by
  have h : gtab192 84 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 83) := by decide +kernel
  rw [h, gtab192_e83]; rfl
lemma gtab192_e85 : gtab192 85 = gridTrigSlow 192 85 := by
  have h : gtab192 85 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 84) := by decide +kernel
  rw [h, gtab192_e84]; rfl
lemma gtab192_e86 : gtab192 86 = gridTrigSlow 192 86 := by
  have h : gtab192 86 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 85) := by decide +kernel
  rw [h, gtab192_e85]; rfl
lemma gtab192_e87 : gtab192 87 = gridTrigSlow 192 87 := by
  have h : gtab192 87 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 86) := by decide +kernel
  rw [h, gtab192_e86]; rfl
lemma gtab192_e88 : gtab192 88 = gridTrigSlow 192 88 := by
  have h : gtab192 88 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 87) := by decide +kernel
  rw [h, gtab192_e87]; rfl
lemma gtab192_e89 : gtab192 89 = gridTrigSlow 192 89 := by
  have h : gtab192 89 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 88) := by decide +kernel
  rw [h, gtab192_e88]; rfl
lemma gtab192_e90 : gtab192 90 = gridTrigSlow 192 90 := by
  have h : gtab192 90 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 89) := by decide +kernel
  rw [h, gtab192_e89]; rfl
lemma gtab192_e91 : gtab192 91 = gridTrigSlow 192 91 := by
  have h : gtab192 91 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 90) := by decide +kernel
  rw [h, gtab192_e90]; rfl
lemma gtab192_e92 : gtab192 92 = gridTrigSlow 192 92 := by
  have h : gtab192 92 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 91) := by decide +kernel
  rw [h, gtab192_e91]; rfl
lemma gtab192_e93 : gtab192 93 = gridTrigSlow 192 93 := by
  have h : gtab192 93 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 92) := by decide +kernel
  rw [h, gtab192_e92]; rfl
lemma gtab192_e94 : gtab192 94 = gridTrigSlow 192 94 := by
  have h : gtab192 94 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 93) := by decide +kernel
  rw [h, gtab192_e93]; rfl
lemma gtab192_e95 : gtab192 95 = gridTrigSlow 192 95 := by
  have h : gtab192 95 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 94) := by decide +kernel
  rw [h, gtab192_e94]; rfl
lemma gtab192_e96 : gtab192 96 = gridTrigSlow 192 96 := by
  have h : gtab192 96 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 95) := by decide +kernel
  rw [h, gtab192_e95]; rfl
lemma gtab192_e97 : gtab192 97 = gridTrigSlow 192 97 := by
  have h : gtab192 97 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 96) := by decide +kernel
  rw [h, gtab192_e96]; rfl
lemma gtab192_e98 : gtab192 98 = gridTrigSlow 192 98 := by
  have h : gtab192 98 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 97) := by decide +kernel
  rw [h, gtab192_e97]; rfl
lemma gtab192_e99 : gtab192 99 = gridTrigSlow 192 99 := by
  have h : gtab192 99 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 98) := by decide +kernel
  rw [h, gtab192_e98]; rfl
lemma gtab192_e100 : gtab192 100 = gridTrigSlow 192 100 := by
  have h : gtab192 100 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 99) := by decide +kernel
  rw [h, gtab192_e99]; rfl
lemma gtab192_e101 : gtab192 101 = gridTrigSlow 192 101 := by
  have h : gtab192 101 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 100) := by decide +kernel
  rw [h, gtab192_e100]; rfl
lemma gtab192_e102 : gtab192 102 = gridTrigSlow 192 102 := by
  have h : gtab192 102 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 101) := by decide +kernel
  rw [h, gtab192_e101]; rfl
lemma gtab192_e103 : gtab192 103 = gridTrigSlow 192 103 := by
  have h : gtab192 103 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 102) := by decide +kernel
  rw [h, gtab192_e102]; rfl
lemma gtab192_e104 : gtab192 104 = gridTrigSlow 192 104 := by
  have h : gtab192 104 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 103) := by decide +kernel
  rw [h, gtab192_e103]; rfl
lemma gtab192_e105 : gtab192 105 = gridTrigSlow 192 105 := by
  have h : gtab192 105 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 104) := by decide +kernel
  rw [h, gtab192_e104]; rfl
lemma gtab192_e106 : gtab192 106 = gridTrigSlow 192 106 := by
  have h : gtab192 106 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 105) := by decide +kernel
  rw [h, gtab192_e105]; rfl
lemma gtab192_e107 : gtab192 107 = gridTrigSlow 192 107 := by
  have h : gtab192 107 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 106) := by decide +kernel
  rw [h, gtab192_e106]; rfl
lemma gtab192_e108 : gtab192 108 = gridTrigSlow 192 108 := by
  have h : gtab192 108 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 107) := by decide +kernel
  rw [h, gtab192_e107]; rfl
lemma gtab192_e109 : gtab192 109 = gridTrigSlow 192 109 := by
  have h : gtab192 109 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 108) := by decide +kernel
  rw [h, gtab192_e108]; rfl
lemma gtab192_e110 : gtab192 110 = gridTrigSlow 192 110 := by
  have h : gtab192 110 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 109) := by decide +kernel
  rw [h, gtab192_e109]; rfl
lemma gtab192_e111 : gtab192 111 = gridTrigSlow 192 111 := by
  have h : gtab192 111 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 110) := by decide +kernel
  rw [h, gtab192_e110]; rfl
lemma gtab192_e112 : gtab192 112 = gridTrigSlow 192 112 := by
  have h : gtab192 112 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 111) := by decide +kernel
  rw [h, gtab192_e111]; rfl
lemma gtab192_e113 : gtab192 113 = gridTrigSlow 192 113 := by
  have h : gtab192 113 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 112) := by decide +kernel
  rw [h, gtab192_e112]; rfl
lemma gtab192_e114 : gtab192 114 = gridTrigSlow 192 114 := by
  have h : gtab192 114 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 113) := by decide +kernel
  rw [h, gtab192_e113]; rfl
lemma gtab192_e115 : gtab192 115 = gridTrigSlow 192 115 := by
  have h : gtab192 115 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 114) := by decide +kernel
  rw [h, gtab192_e114]; rfl
lemma gtab192_e116 : gtab192 116 = gridTrigSlow 192 116 := by
  have h : gtab192 116 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 115) := by decide +kernel
  rw [h, gtab192_e115]; rfl
lemma gtab192_e117 : gtab192 117 = gridTrigSlow 192 117 := by
  have h : gtab192 117 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 116) := by decide +kernel
  rw [h, gtab192_e116]; rfl
lemma gtab192_e118 : gtab192 118 = gridTrigSlow 192 118 := by
  have h : gtab192 118 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 117) := by decide +kernel
  rw [h, gtab192_e117]; rfl
lemma gtab192_e119 : gtab192 119 = gridTrigSlow 192 119 := by
  have h : gtab192 119 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 118) := by decide +kernel
  rw [h, gtab192_e118]; rfl
lemma gtab192_e120 : gtab192 120 = gridTrigSlow 192 120 := by
  have h : gtab192 120 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 119) := by decide +kernel
  rw [h, gtab192_e119]; rfl
lemma gtab192_e121 : gtab192 121 = gridTrigSlow 192 121 := by
  have h : gtab192 121 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 120) := by decide +kernel
  rw [h, gtab192_e120]; rfl
lemma gtab192_e122 : gtab192 122 = gridTrigSlow 192 122 := by
  have h : gtab192 122 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 121) := by decide +kernel
  rw [h, gtab192_e121]; rfl
lemma gtab192_e123 : gtab192 123 = gridTrigSlow 192 123 := by
  have h : gtab192 123 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 122) := by decide +kernel
  rw [h, gtab192_e122]; rfl
lemma gtab192_e124 : gtab192 124 = gridTrigSlow 192 124 := by
  have h : gtab192 124 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 123) := by decide +kernel
  rw [h, gtab192_e123]; rfl
lemma gtab192_e125 : gtab192 125 = gridTrigSlow 192 125 := by
  have h : gtab192 125 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 124) := by decide +kernel
  rw [h, gtab192_e124]; rfl
lemma gtab192_e126 : gtab192 126 = gridTrigSlow 192 126 := by
  have h : gtab192 126 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 125) := by decide +kernel
  rw [h, gtab192_e125]; rfl
lemma gtab192_e127 : gtab192 127 = gridTrigSlow 192 127 := by
  have h : gtab192 127 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 126) := by decide +kernel
  rw [h, gtab192_e126]; rfl
lemma gtab192_e128 : gtab192 128 = gridTrigSlow 192 128 := by
  have h : gtab192 128 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 127) := by decide +kernel
  rw [h, gtab192_e127]; rfl
lemma gtab192_e129 : gtab192 129 = gridTrigSlow 192 129 := by
  have h : gtab192 129 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 128) := by decide +kernel
  rw [h, gtab192_e128]; rfl
lemma gtab192_e130 : gtab192 130 = gridTrigSlow 192 130 := by
  have h : gtab192 130 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 129) := by decide +kernel
  rw [h, gtab192_e129]; rfl
lemma gtab192_e131 : gtab192 131 = gridTrigSlow 192 131 := by
  have h : gtab192 131 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 130) := by decide +kernel
  rw [h, gtab192_e130]; rfl
lemma gtab192_e132 : gtab192 132 = gridTrigSlow 192 132 := by
  have h : gtab192 132 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 131) := by decide +kernel
  rw [h, gtab192_e131]; rfl
lemma gtab192_e133 : gtab192 133 = gridTrigSlow 192 133 := by
  have h : gtab192 133 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 132) := by decide +kernel
  rw [h, gtab192_e132]; rfl
lemma gtab192_e134 : gtab192 134 = gridTrigSlow 192 134 := by
  have h : gtab192 134 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 133) := by decide +kernel
  rw [h, gtab192_e133]; rfl
lemma gtab192_e135 : gtab192 135 = gridTrigSlow 192 135 := by
  have h : gtab192 135 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 134) := by decide +kernel
  rw [h, gtab192_e134]; rfl
lemma gtab192_e136 : gtab192 136 = gridTrigSlow 192 136 := by
  have h : gtab192 136 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 135) := by decide +kernel
  rw [h, gtab192_e135]; rfl
lemma gtab192_e137 : gtab192 137 = gridTrigSlow 192 137 := by
  have h : gtab192 137 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 136) := by decide +kernel
  rw [h, gtab192_e136]; rfl
lemma gtab192_e138 : gtab192 138 = gridTrigSlow 192 138 := by
  have h : gtab192 138 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 137) := by decide +kernel
  rw [h, gtab192_e137]; rfl
lemma gtab192_e139 : gtab192 139 = gridTrigSlow 192 139 := by
  have h : gtab192 139 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 138) := by decide +kernel
  rw [h, gtab192_e138]; rfl
lemma gtab192_e140 : gtab192 140 = gridTrigSlow 192 140 := by
  have h : gtab192 140 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 139) := by decide +kernel
  rw [h, gtab192_e139]; rfl
lemma gtab192_e141 : gtab192 141 = gridTrigSlow 192 141 := by
  have h : gtab192 141 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 140) := by decide +kernel
  rw [h, gtab192_e140]; rfl
lemma gtab192_e142 : gtab192 142 = gridTrigSlow 192 142 := by
  have h : gtab192 142 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 141) := by decide +kernel
  rw [h, gtab192_e141]; rfl
lemma gtab192_e143 : gtab192 143 = gridTrigSlow 192 143 := by
  have h : gtab192 143 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 142) := by decide +kernel
  rw [h, gtab192_e142]; rfl
lemma gtab192_e144 : gtab192 144 = gridTrigSlow 192 144 := by
  have h : gtab192 144 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 143) := by decide +kernel
  rw [h, gtab192_e143]; rfl
lemma gtab192_e145 : gtab192 145 = gridTrigSlow 192 145 := by
  have h : gtab192 145 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 144) := by decide +kernel
  rw [h, gtab192_e144]; rfl
lemma gtab192_e146 : gtab192 146 = gridTrigSlow 192 146 := by
  have h : gtab192 146 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 145) := by decide +kernel
  rw [h, gtab192_e145]; rfl
lemma gtab192_e147 : gtab192 147 = gridTrigSlow 192 147 := by
  have h : gtab192 147 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 146) := by decide +kernel
  rw [h, gtab192_e146]; rfl
lemma gtab192_e148 : gtab192 148 = gridTrigSlow 192 148 := by
  have h : gtab192 148 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 147) := by decide +kernel
  rw [h, gtab192_e147]; rfl
lemma gtab192_e149 : gtab192 149 = gridTrigSlow 192 149 := by
  have h : gtab192 149 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 148) := by decide +kernel
  rw [h, gtab192_e148]; rfl
lemma gtab192_e150 : gtab192 150 = gridTrigSlow 192 150 := by
  have h : gtab192 150 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 149) := by decide +kernel
  rw [h, gtab192_e149]; rfl
lemma gtab192_e151 : gtab192 151 = gridTrigSlow 192 151 := by
  have h : gtab192 151 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 150) := by decide +kernel
  rw [h, gtab192_e150]; rfl
lemma gtab192_e152 : gtab192 152 = gridTrigSlow 192 152 := by
  have h : gtab192 152 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 151) := by decide +kernel
  rw [h, gtab192_e151]; rfl
lemma gtab192_e153 : gtab192 153 = gridTrigSlow 192 153 := by
  have h : gtab192 153 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 152) := by decide +kernel
  rw [h, gtab192_e152]; rfl
lemma gtab192_e154 : gtab192 154 = gridTrigSlow 192 154 := by
  have h : gtab192 154 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 153) := by decide +kernel
  rw [h, gtab192_e153]; rfl
lemma gtab192_e155 : gtab192 155 = gridTrigSlow 192 155 := by
  have h : gtab192 155 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 154) := by decide +kernel
  rw [h, gtab192_e154]; rfl
lemma gtab192_e156 : gtab192 156 = gridTrigSlow 192 156 := by
  have h : gtab192 156 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 155) := by decide +kernel
  rw [h, gtab192_e155]; rfl
lemma gtab192_e157 : gtab192 157 = gridTrigSlow 192 157 := by
  have h : gtab192 157 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 156) := by decide +kernel
  rw [h, gtab192_e156]; rfl
lemma gtab192_e158 : gtab192 158 = gridTrigSlow 192 158 := by
  have h : gtab192 158 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 157) := by decide +kernel
  rw [h, gtab192_e157]; rfl
lemma gtab192_e159 : gtab192 159 = gridTrigSlow 192 159 := by
  have h : gtab192 159 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 158) := by decide +kernel
  rw [h, gtab192_e158]; rfl
lemma gtab192_e160 : gtab192 160 = gridTrigSlow 192 160 := by
  have h : gtab192 160 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 159) := by decide +kernel
  rw [h, gtab192_e159]; rfl
lemma gtab192_e161 : gtab192 161 = gridTrigSlow 192 161 := by
  have h : gtab192 161 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 160) := by decide +kernel
  rw [h, gtab192_e160]; rfl
lemma gtab192_e162 : gtab192 162 = gridTrigSlow 192 162 := by
  have h : gtab192 162 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 161) := by decide +kernel
  rw [h, gtab192_e161]; rfl
lemma gtab192_e163 : gtab192 163 = gridTrigSlow 192 163 := by
  have h : gtab192 163 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 162) := by decide +kernel
  rw [h, gtab192_e162]; rfl
lemma gtab192_e164 : gtab192 164 = gridTrigSlow 192 164 := by
  have h : gtab192 164 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 163) := by decide +kernel
  rw [h, gtab192_e163]; rfl
lemma gtab192_e165 : gtab192 165 = gridTrigSlow 192 165 := by
  have h : gtab192 165 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 164) := by decide +kernel
  rw [h, gtab192_e164]; rfl
lemma gtab192_e166 : gtab192 166 = gridTrigSlow 192 166 := by
  have h : gtab192 166 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 165) := by decide +kernel
  rw [h, gtab192_e165]; rfl
lemma gtab192_e167 : gtab192 167 = gridTrigSlow 192 167 := by
  have h : gtab192 167 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 166) := by decide +kernel
  rw [h, gtab192_e166]; rfl
lemma gtab192_e168 : gtab192 168 = gridTrigSlow 192 168 := by
  have h : gtab192 168 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 167) := by decide +kernel
  rw [h, gtab192_e167]; rfl
lemma gtab192_e169 : gtab192 169 = gridTrigSlow 192 169 := by
  have h : gtab192 169 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 168) := by decide +kernel
  rw [h, gtab192_e168]; rfl
lemma gtab192_e170 : gtab192 170 = gridTrigSlow 192 170 := by
  have h : gtab192 170 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 169) := by decide +kernel
  rw [h, gtab192_e169]; rfl
lemma gtab192_e171 : gtab192 171 = gridTrigSlow 192 171 := by
  have h : gtab192 171 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 170) := by decide +kernel
  rw [h, gtab192_e170]; rfl
lemma gtab192_e172 : gtab192 172 = gridTrigSlow 192 172 := by
  have h : gtab192 172 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 171) := by decide +kernel
  rw [h, gtab192_e171]; rfl
lemma gtab192_e173 : gtab192 173 = gridTrigSlow 192 173 := by
  have h : gtab192 173 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 172) := by decide +kernel
  rw [h, gtab192_e172]; rfl
lemma gtab192_e174 : gtab192 174 = gridTrigSlow 192 174 := by
  have h : gtab192 174 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 173) := by decide +kernel
  rw [h, gtab192_e173]; rfl
lemma gtab192_e175 : gtab192 175 = gridTrigSlow 192 175 := by
  have h : gtab192 175 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 174) := by decide +kernel
  rw [h, gtab192_e174]; rfl
lemma gtab192_e176 : gtab192 176 = gridTrigSlow 192 176 := by
  have h : gtab192 176 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 175) := by decide +kernel
  rw [h, gtab192_e175]; rfl
lemma gtab192_e177 : gtab192 177 = gridTrigSlow 192 177 := by
  have h : gtab192 177 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 176) := by decide +kernel
  rw [h, gtab192_e176]; rfl
lemma gtab192_e178 : gtab192 178 = gridTrigSlow 192 178 := by
  have h : gtab192 178 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 177) := by decide +kernel
  rw [h, gtab192_e177]; rfl
lemma gtab192_e179 : gtab192 179 = gridTrigSlow 192 179 := by
  have h : gtab192 179 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 178) := by decide +kernel
  rw [h, gtab192_e178]; rfl
lemma gtab192_e180 : gtab192 180 = gridTrigSlow 192 180 := by
  have h : gtab192 180 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 179) := by decide +kernel
  rw [h, gtab192_e179]; rfl
lemma gtab192_e181 : gtab192 181 = gridTrigSlow 192 181 := by
  have h : gtab192 181 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 180) := by decide +kernel
  rw [h, gtab192_e180]; rfl
lemma gtab192_e182 : gtab192 182 = gridTrigSlow 192 182 := by
  have h : gtab192 182 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 181) := by decide +kernel
  rw [h, gtab192_e181]; rfl
lemma gtab192_e183 : gtab192 183 = gridTrigSlow 192 183 := by
  have h : gtab192 183 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 182) := by decide +kernel
  rw [h, gtab192_e182]; rfl
lemma gtab192_e184 : gtab192 184 = gridTrigSlow 192 184 := by
  have h : gtab192 184 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 183) := by decide +kernel
  rw [h, gtab192_e183]; rfl
lemma gtab192_e185 : gtab192 185 = gridTrigSlow 192 185 := by
  have h : gtab192 185 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 184) := by decide +kernel
  rw [h, gtab192_e184]; rfl
lemma gtab192_e186 : gtab192 186 = gridTrigSlow 192 186 := by
  have h : gtab192 186 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 185) := by decide +kernel
  rw [h, gtab192_e185]; rfl
lemma gtab192_e187 : gtab192 187 = gridTrigSlow 192 187 := by
  have h : gtab192 187 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 186) := by decide +kernel
  rw [h, gtab192_e186]; rfl
lemma gtab192_e188 : gtab192 188 = gridTrigSlow 192 188 := by
  have h : gtab192 188 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 187) := by decide +kernel
  rw [h, gtab192_e187]; rfl
lemma gtab192_e189 : gtab192 189 = gridTrigSlow 192 189 := by
  have h : gtab192 189 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 188) := by decide +kernel
  rw [h, gtab192_e188]; rfl
lemma gtab192_e190 : gtab192 190 = gridTrigSlow 192 190 := by
  have h : gtab192 190 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 189) := by decide +kernel
  rw [h, gtab192_e189]; rfl
lemma gtab192_e191 : gtab192 191 = gridTrigSlow 192 191 := by
  have h : gtab192 191 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 190) := by decide +kernel
  rw [h, gtab192_e190]; rfl
lemma gtab192_e192 : gtab192 192 = gridTrigSlow 192 192 := by
  have h : gtab192 192 = trigStep (sinHBox 192) (cosHBox 192) (gtab192 191) := by decide +kernel
  rw [h, gtab192_e191]; rfl
lemma gtab192_eq : ∀ j, j < 193 → gtab192 j = gridTrigSlow 192 j
  | 0, _ => gtab192_e0
  | 1, _ => gtab192_e1
  | 2, _ => gtab192_e2
  | 3, _ => gtab192_e3
  | 4, _ => gtab192_e4
  | 5, _ => gtab192_e5
  | 6, _ => gtab192_e6
  | 7, _ => gtab192_e7
  | 8, _ => gtab192_e8
  | 9, _ => gtab192_e9
  | 10, _ => gtab192_e10
  | 11, _ => gtab192_e11
  | 12, _ => gtab192_e12
  | 13, _ => gtab192_e13
  | 14, _ => gtab192_e14
  | 15, _ => gtab192_e15
  | 16, _ => gtab192_e16
  | 17, _ => gtab192_e17
  | 18, _ => gtab192_e18
  | 19, _ => gtab192_e19
  | 20, _ => gtab192_e20
  | 21, _ => gtab192_e21
  | 22, _ => gtab192_e22
  | 23, _ => gtab192_e23
  | 24, _ => gtab192_e24
  | 25, _ => gtab192_e25
  | 26, _ => gtab192_e26
  | 27, _ => gtab192_e27
  | 28, _ => gtab192_e28
  | 29, _ => gtab192_e29
  | 30, _ => gtab192_e30
  | 31, _ => gtab192_e31
  | 32, _ => gtab192_e32
  | 33, _ => gtab192_e33
  | 34, _ => gtab192_e34
  | 35, _ => gtab192_e35
  | 36, _ => gtab192_e36
  | 37, _ => gtab192_e37
  | 38, _ => gtab192_e38
  | 39, _ => gtab192_e39
  | 40, _ => gtab192_e40
  | 41, _ => gtab192_e41
  | 42, _ => gtab192_e42
  | 43, _ => gtab192_e43
  | 44, _ => gtab192_e44
  | 45, _ => gtab192_e45
  | 46, _ => gtab192_e46
  | 47, _ => gtab192_e47
  | 48, _ => gtab192_e48
  | 49, _ => gtab192_e49
  | 50, _ => gtab192_e50
  | 51, _ => gtab192_e51
  | 52, _ => gtab192_e52
  | 53, _ => gtab192_e53
  | 54, _ => gtab192_e54
  | 55, _ => gtab192_e55
  | 56, _ => gtab192_e56
  | 57, _ => gtab192_e57
  | 58, _ => gtab192_e58
  | 59, _ => gtab192_e59
  | 60, _ => gtab192_e60
  | 61, _ => gtab192_e61
  | 62, _ => gtab192_e62
  | 63, _ => gtab192_e63
  | 64, _ => gtab192_e64
  | 65, _ => gtab192_e65
  | 66, _ => gtab192_e66
  | 67, _ => gtab192_e67
  | 68, _ => gtab192_e68
  | 69, _ => gtab192_e69
  | 70, _ => gtab192_e70
  | 71, _ => gtab192_e71
  | 72, _ => gtab192_e72
  | 73, _ => gtab192_e73
  | 74, _ => gtab192_e74
  | 75, _ => gtab192_e75
  | 76, _ => gtab192_e76
  | 77, _ => gtab192_e77
  | 78, _ => gtab192_e78
  | 79, _ => gtab192_e79
  | 80, _ => gtab192_e80
  | 81, _ => gtab192_e81
  | 82, _ => gtab192_e82
  | 83, _ => gtab192_e83
  | 84, _ => gtab192_e84
  | 85, _ => gtab192_e85
  | 86, _ => gtab192_e86
  | 87, _ => gtab192_e87
  | 88, _ => gtab192_e88
  | 89, _ => gtab192_e89
  | 90, _ => gtab192_e90
  | 91, _ => gtab192_e91
  | 92, _ => gtab192_e92
  | 93, _ => gtab192_e93
  | 94, _ => gtab192_e94
  | 95, _ => gtab192_e95
  | 96, _ => gtab192_e96
  | 97, _ => gtab192_e97
  | 98, _ => gtab192_e98
  | 99, _ => gtab192_e99
  | 100, _ => gtab192_e100
  | 101, _ => gtab192_e101
  | 102, _ => gtab192_e102
  | 103, _ => gtab192_e103
  | 104, _ => gtab192_e104
  | 105, _ => gtab192_e105
  | 106, _ => gtab192_e106
  | 107, _ => gtab192_e107
  | 108, _ => gtab192_e108
  | 109, _ => gtab192_e109
  | 110, _ => gtab192_e110
  | 111, _ => gtab192_e111
  | 112, _ => gtab192_e112
  | 113, _ => gtab192_e113
  | 114, _ => gtab192_e114
  | 115, _ => gtab192_e115
  | 116, _ => gtab192_e116
  | 117, _ => gtab192_e117
  | 118, _ => gtab192_e118
  | 119, _ => gtab192_e119
  | 120, _ => gtab192_e120
  | 121, _ => gtab192_e121
  | 122, _ => gtab192_e122
  | 123, _ => gtab192_e123
  | 124, _ => gtab192_e124
  | 125, _ => gtab192_e125
  | 126, _ => gtab192_e126
  | 127, _ => gtab192_e127
  | 128, _ => gtab192_e128
  | 129, _ => gtab192_e129
  | 130, _ => gtab192_e130
  | 131, _ => gtab192_e131
  | 132, _ => gtab192_e132
  | 133, _ => gtab192_e133
  | 134, _ => gtab192_e134
  | 135, _ => gtab192_e135
  | 136, _ => gtab192_e136
  | 137, _ => gtab192_e137
  | 138, _ => gtab192_e138
  | 139, _ => gtab192_e139
  | 140, _ => gtab192_e140
  | 141, _ => gtab192_e141
  | 142, _ => gtab192_e142
  | 143, _ => gtab192_e143
  | 144, _ => gtab192_e144
  | 145, _ => gtab192_e145
  | 146, _ => gtab192_e146
  | 147, _ => gtab192_e147
  | 148, _ => gtab192_e148
  | 149, _ => gtab192_e149
  | 150, _ => gtab192_e150
  | 151, _ => gtab192_e151
  | 152, _ => gtab192_e152
  | 153, _ => gtab192_e153
  | 154, _ => gtab192_e154
  | 155, _ => gtab192_e155
  | 156, _ => gtab192_e156
  | 157, _ => gtab192_e157
  | 158, _ => gtab192_e158
  | 159, _ => gtab192_e159
  | 160, _ => gtab192_e160
  | 161, _ => gtab192_e161
  | 162, _ => gtab192_e162
  | 163, _ => gtab192_e163
  | 164, _ => gtab192_e164
  | 165, _ => gtab192_e165
  | 166, _ => gtab192_e166
  | 167, _ => gtab192_e167
  | 168, _ => gtab192_e168
  | 169, _ => gtab192_e169
  | 170, _ => gtab192_e170
  | 171, _ => gtab192_e171
  | 172, _ => gtab192_e172
  | 173, _ => gtab192_e173
  | 174, _ => gtab192_e174
  | 175, _ => gtab192_e175
  | 176, _ => gtab192_e176
  | 177, _ => gtab192_e177
  | 178, _ => gtab192_e178
  | 179, _ => gtab192_e179
  | 180, _ => gtab192_e180
  | 181, _ => gtab192_e181
  | 182, _ => gtab192_e182
  | 183, _ => gtab192_e183
  | 184, _ => gtab192_e184
  | 185, _ => gtab192_e185
  | 186, _ => gtab192_e186
  | 187, _ => gtab192_e187
  | 188, _ => gtab192_e188
  | 189, _ => gtab192_e189
  | 190, _ => gtab192_e190
  | 191, _ => gtab192_e191
  | 192, _ => gtab192_e192
  | k + 193, h => absurd h (by omega)

lemma gtab512_e0 : gtab512 0 = gridTrigSlow 512 0 := by decide +kernel
lemma gtab512_e1 : gtab512 1 = gridTrigSlow 512 1 := by
  have h : gtab512 1 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 0) := by decide +kernel
  rw [h, gtab512_e0]; rfl
lemma gtab512_e2 : gtab512 2 = gridTrigSlow 512 2 := by
  have h : gtab512 2 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 1) := by decide +kernel
  rw [h, gtab512_e1]; rfl
lemma gtab512_e3 : gtab512 3 = gridTrigSlow 512 3 := by
  have h : gtab512 3 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 2) := by decide +kernel
  rw [h, gtab512_e2]; rfl
lemma gtab512_e4 : gtab512 4 = gridTrigSlow 512 4 := by
  have h : gtab512 4 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 3) := by decide +kernel
  rw [h, gtab512_e3]; rfl
lemma gtab512_e5 : gtab512 5 = gridTrigSlow 512 5 := by
  have h : gtab512 5 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 4) := by decide +kernel
  rw [h, gtab512_e4]; rfl
lemma gtab512_e6 : gtab512 6 = gridTrigSlow 512 6 := by
  have h : gtab512 6 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 5) := by decide +kernel
  rw [h, gtab512_e5]; rfl
lemma gtab512_e7 : gtab512 7 = gridTrigSlow 512 7 := by
  have h : gtab512 7 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 6) := by decide +kernel
  rw [h, gtab512_e6]; rfl
lemma gtab512_e8 : gtab512 8 = gridTrigSlow 512 8 := by
  have h : gtab512 8 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 7) := by decide +kernel
  rw [h, gtab512_e7]; rfl
lemma gtab512_e9 : gtab512 9 = gridTrigSlow 512 9 := by
  have h : gtab512 9 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 8) := by decide +kernel
  rw [h, gtab512_e8]; rfl
lemma gtab512_e10 : gtab512 10 = gridTrigSlow 512 10 := by
  have h : gtab512 10 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 9) := by decide +kernel
  rw [h, gtab512_e9]; rfl
lemma gtab512_e11 : gtab512 11 = gridTrigSlow 512 11 := by
  have h : gtab512 11 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 10) := by decide +kernel
  rw [h, gtab512_e10]; rfl
lemma gtab512_e12 : gtab512 12 = gridTrigSlow 512 12 := by
  have h : gtab512 12 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 11) := by decide +kernel
  rw [h, gtab512_e11]; rfl
lemma gtab512_e13 : gtab512 13 = gridTrigSlow 512 13 := by
  have h : gtab512 13 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 12) := by decide +kernel
  rw [h, gtab512_e12]; rfl
lemma gtab512_e14 : gtab512 14 = gridTrigSlow 512 14 := by
  have h : gtab512 14 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 13) := by decide +kernel
  rw [h, gtab512_e13]; rfl
lemma gtab512_e15 : gtab512 15 = gridTrigSlow 512 15 := by
  have h : gtab512 15 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 14) := by decide +kernel
  rw [h, gtab512_e14]; rfl
lemma gtab512_e16 : gtab512 16 = gridTrigSlow 512 16 := by
  have h : gtab512 16 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 15) := by decide +kernel
  rw [h, gtab512_e15]; rfl
lemma gtab512_e17 : gtab512 17 = gridTrigSlow 512 17 := by
  have h : gtab512 17 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 16) := by decide +kernel
  rw [h, gtab512_e16]; rfl
lemma gtab512_e18 : gtab512 18 = gridTrigSlow 512 18 := by
  have h : gtab512 18 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 17) := by decide +kernel
  rw [h, gtab512_e17]; rfl
lemma gtab512_e19 : gtab512 19 = gridTrigSlow 512 19 := by
  have h : gtab512 19 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 18) := by decide +kernel
  rw [h, gtab512_e18]; rfl
lemma gtab512_e20 : gtab512 20 = gridTrigSlow 512 20 := by
  have h : gtab512 20 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 19) := by decide +kernel
  rw [h, gtab512_e19]; rfl
lemma gtab512_e21 : gtab512 21 = gridTrigSlow 512 21 := by
  have h : gtab512 21 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 20) := by decide +kernel
  rw [h, gtab512_e20]; rfl
lemma gtab512_e22 : gtab512 22 = gridTrigSlow 512 22 := by
  have h : gtab512 22 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 21) := by decide +kernel
  rw [h, gtab512_e21]; rfl
lemma gtab512_e23 : gtab512 23 = gridTrigSlow 512 23 := by
  have h : gtab512 23 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 22) := by decide +kernel
  rw [h, gtab512_e22]; rfl
lemma gtab512_e24 : gtab512 24 = gridTrigSlow 512 24 := by
  have h : gtab512 24 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 23) := by decide +kernel
  rw [h, gtab512_e23]; rfl
lemma gtab512_e25 : gtab512 25 = gridTrigSlow 512 25 := by
  have h : gtab512 25 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 24) := by decide +kernel
  rw [h, gtab512_e24]; rfl
lemma gtab512_e26 : gtab512 26 = gridTrigSlow 512 26 := by
  have h : gtab512 26 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 25) := by decide +kernel
  rw [h, gtab512_e25]; rfl
lemma gtab512_e27 : gtab512 27 = gridTrigSlow 512 27 := by
  have h : gtab512 27 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 26) := by decide +kernel
  rw [h, gtab512_e26]; rfl
lemma gtab512_e28 : gtab512 28 = gridTrigSlow 512 28 := by
  have h : gtab512 28 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 27) := by decide +kernel
  rw [h, gtab512_e27]; rfl
lemma gtab512_e29 : gtab512 29 = gridTrigSlow 512 29 := by
  have h : gtab512 29 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 28) := by decide +kernel
  rw [h, gtab512_e28]; rfl
lemma gtab512_e30 : gtab512 30 = gridTrigSlow 512 30 := by
  have h : gtab512 30 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 29) := by decide +kernel
  rw [h, gtab512_e29]; rfl
lemma gtab512_e31 : gtab512 31 = gridTrigSlow 512 31 := by
  have h : gtab512 31 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 30) := by decide +kernel
  rw [h, gtab512_e30]; rfl
lemma gtab512_e32 : gtab512 32 = gridTrigSlow 512 32 := by
  have h : gtab512 32 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 31) := by decide +kernel
  rw [h, gtab512_e31]; rfl
lemma gtab512_e33 : gtab512 33 = gridTrigSlow 512 33 := by
  have h : gtab512 33 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 32) := by decide +kernel
  rw [h, gtab512_e32]; rfl
lemma gtab512_e34 : gtab512 34 = gridTrigSlow 512 34 := by
  have h : gtab512 34 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 33) := by decide +kernel
  rw [h, gtab512_e33]; rfl
lemma gtab512_e35 : gtab512 35 = gridTrigSlow 512 35 := by
  have h : gtab512 35 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 34) := by decide +kernel
  rw [h, gtab512_e34]; rfl
lemma gtab512_e36 : gtab512 36 = gridTrigSlow 512 36 := by
  have h : gtab512 36 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 35) := by decide +kernel
  rw [h, gtab512_e35]; rfl
lemma gtab512_e37 : gtab512 37 = gridTrigSlow 512 37 := by
  have h : gtab512 37 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 36) := by decide +kernel
  rw [h, gtab512_e36]; rfl
lemma gtab512_e38 : gtab512 38 = gridTrigSlow 512 38 := by
  have h : gtab512 38 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 37) := by decide +kernel
  rw [h, gtab512_e37]; rfl
lemma gtab512_e39 : gtab512 39 = gridTrigSlow 512 39 := by
  have h : gtab512 39 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 38) := by decide +kernel
  rw [h, gtab512_e38]; rfl
lemma gtab512_e40 : gtab512 40 = gridTrigSlow 512 40 := by
  have h : gtab512 40 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 39) := by decide +kernel
  rw [h, gtab512_e39]; rfl
lemma gtab512_e41 : gtab512 41 = gridTrigSlow 512 41 := by
  have h : gtab512 41 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 40) := by decide +kernel
  rw [h, gtab512_e40]; rfl
lemma gtab512_e42 : gtab512 42 = gridTrigSlow 512 42 := by
  have h : gtab512 42 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 41) := by decide +kernel
  rw [h, gtab512_e41]; rfl
lemma gtab512_e43 : gtab512 43 = gridTrigSlow 512 43 := by
  have h : gtab512 43 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 42) := by decide +kernel
  rw [h, gtab512_e42]; rfl
lemma gtab512_e44 : gtab512 44 = gridTrigSlow 512 44 := by
  have h : gtab512 44 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 43) := by decide +kernel
  rw [h, gtab512_e43]; rfl
lemma gtab512_e45 : gtab512 45 = gridTrigSlow 512 45 := by
  have h : gtab512 45 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 44) := by decide +kernel
  rw [h, gtab512_e44]; rfl
lemma gtab512_e46 : gtab512 46 = gridTrigSlow 512 46 := by
  have h : gtab512 46 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 45) := by decide +kernel
  rw [h, gtab512_e45]; rfl
lemma gtab512_e47 : gtab512 47 = gridTrigSlow 512 47 := by
  have h : gtab512 47 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 46) := by decide +kernel
  rw [h, gtab512_e46]; rfl
lemma gtab512_e48 : gtab512 48 = gridTrigSlow 512 48 := by
  have h : gtab512 48 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 47) := by decide +kernel
  rw [h, gtab512_e47]; rfl
lemma gtab512_e49 : gtab512 49 = gridTrigSlow 512 49 := by
  have h : gtab512 49 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 48) := by decide +kernel
  rw [h, gtab512_e48]; rfl
lemma gtab512_e50 : gtab512 50 = gridTrigSlow 512 50 := by
  have h : gtab512 50 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 49) := by decide +kernel
  rw [h, gtab512_e49]; rfl
lemma gtab512_e51 : gtab512 51 = gridTrigSlow 512 51 := by
  have h : gtab512 51 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 50) := by decide +kernel
  rw [h, gtab512_e50]; rfl
lemma gtab512_e52 : gtab512 52 = gridTrigSlow 512 52 := by
  have h : gtab512 52 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 51) := by decide +kernel
  rw [h, gtab512_e51]; rfl
lemma gtab512_e53 : gtab512 53 = gridTrigSlow 512 53 := by
  have h : gtab512 53 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 52) := by decide +kernel
  rw [h, gtab512_e52]; rfl
lemma gtab512_e54 : gtab512 54 = gridTrigSlow 512 54 := by
  have h : gtab512 54 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 53) := by decide +kernel
  rw [h, gtab512_e53]; rfl
lemma gtab512_e55 : gtab512 55 = gridTrigSlow 512 55 := by
  have h : gtab512 55 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 54) := by decide +kernel
  rw [h, gtab512_e54]; rfl
lemma gtab512_e56 : gtab512 56 = gridTrigSlow 512 56 := by
  have h : gtab512 56 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 55) := by decide +kernel
  rw [h, gtab512_e55]; rfl
lemma gtab512_e57 : gtab512 57 = gridTrigSlow 512 57 := by
  have h : gtab512 57 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 56) := by decide +kernel
  rw [h, gtab512_e56]; rfl
lemma gtab512_e58 : gtab512 58 = gridTrigSlow 512 58 := by
  have h : gtab512 58 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 57) := by decide +kernel
  rw [h, gtab512_e57]; rfl
lemma gtab512_e59 : gtab512 59 = gridTrigSlow 512 59 := by
  have h : gtab512 59 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 58) := by decide +kernel
  rw [h, gtab512_e58]; rfl
lemma gtab512_e60 : gtab512 60 = gridTrigSlow 512 60 := by
  have h : gtab512 60 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 59) := by decide +kernel
  rw [h, gtab512_e59]; rfl
lemma gtab512_e61 : gtab512 61 = gridTrigSlow 512 61 := by
  have h : gtab512 61 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 60) := by decide +kernel
  rw [h, gtab512_e60]; rfl
lemma gtab512_e62 : gtab512 62 = gridTrigSlow 512 62 := by
  have h : gtab512 62 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 61) := by decide +kernel
  rw [h, gtab512_e61]; rfl
lemma gtab512_e63 : gtab512 63 = gridTrigSlow 512 63 := by
  have h : gtab512 63 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 62) := by decide +kernel
  rw [h, gtab512_e62]; rfl
lemma gtab512_e64 : gtab512 64 = gridTrigSlow 512 64 := by
  have h : gtab512 64 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 63) := by decide +kernel
  rw [h, gtab512_e63]; rfl
lemma gtab512_e65 : gtab512 65 = gridTrigSlow 512 65 := by
  have h : gtab512 65 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 64) := by decide +kernel
  rw [h, gtab512_e64]; rfl
lemma gtab512_e66 : gtab512 66 = gridTrigSlow 512 66 := by
  have h : gtab512 66 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 65) := by decide +kernel
  rw [h, gtab512_e65]; rfl
lemma gtab512_e67 : gtab512 67 = gridTrigSlow 512 67 := by
  have h : gtab512 67 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 66) := by decide +kernel
  rw [h, gtab512_e66]; rfl
lemma gtab512_e68 : gtab512 68 = gridTrigSlow 512 68 := by
  have h : gtab512 68 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 67) := by decide +kernel
  rw [h, gtab512_e67]; rfl
lemma gtab512_e69 : gtab512 69 = gridTrigSlow 512 69 := by
  have h : gtab512 69 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 68) := by decide +kernel
  rw [h, gtab512_e68]; rfl
lemma gtab512_e70 : gtab512 70 = gridTrigSlow 512 70 := by
  have h : gtab512 70 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 69) := by decide +kernel
  rw [h, gtab512_e69]; rfl
lemma gtab512_e71 : gtab512 71 = gridTrigSlow 512 71 := by
  have h : gtab512 71 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 70) := by decide +kernel
  rw [h, gtab512_e70]; rfl
lemma gtab512_e72 : gtab512 72 = gridTrigSlow 512 72 := by
  have h : gtab512 72 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 71) := by decide +kernel
  rw [h, gtab512_e71]; rfl
lemma gtab512_e73 : gtab512 73 = gridTrigSlow 512 73 := by
  have h : gtab512 73 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 72) := by decide +kernel
  rw [h, gtab512_e72]; rfl
lemma gtab512_e74 : gtab512 74 = gridTrigSlow 512 74 := by
  have h : gtab512 74 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 73) := by decide +kernel
  rw [h, gtab512_e73]; rfl
lemma gtab512_e75 : gtab512 75 = gridTrigSlow 512 75 := by
  have h : gtab512 75 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 74) := by decide +kernel
  rw [h, gtab512_e74]; rfl
lemma gtab512_e76 : gtab512 76 = gridTrigSlow 512 76 := by
  have h : gtab512 76 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 75) := by decide +kernel
  rw [h, gtab512_e75]; rfl
lemma gtab512_e77 : gtab512 77 = gridTrigSlow 512 77 := by
  have h : gtab512 77 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 76) := by decide +kernel
  rw [h, gtab512_e76]; rfl
lemma gtab512_e78 : gtab512 78 = gridTrigSlow 512 78 := by
  have h : gtab512 78 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 77) := by decide +kernel
  rw [h, gtab512_e77]; rfl
lemma gtab512_e79 : gtab512 79 = gridTrigSlow 512 79 := by
  have h : gtab512 79 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 78) := by decide +kernel
  rw [h, gtab512_e78]; rfl
lemma gtab512_e80 : gtab512 80 = gridTrigSlow 512 80 := by
  have h : gtab512 80 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 79) := by decide +kernel
  rw [h, gtab512_e79]; rfl
lemma gtab512_e81 : gtab512 81 = gridTrigSlow 512 81 := by
  have h : gtab512 81 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 80) := by decide +kernel
  rw [h, gtab512_e80]; rfl
lemma gtab512_e82 : gtab512 82 = gridTrigSlow 512 82 := by
  have h : gtab512 82 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 81) := by decide +kernel
  rw [h, gtab512_e81]; rfl
lemma gtab512_e83 : gtab512 83 = gridTrigSlow 512 83 := by
  have h : gtab512 83 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 82) := by decide +kernel
  rw [h, gtab512_e82]; rfl
lemma gtab512_e84 : gtab512 84 = gridTrigSlow 512 84 := by
  have h : gtab512 84 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 83) := by decide +kernel
  rw [h, gtab512_e83]; rfl
lemma gtab512_e85 : gtab512 85 = gridTrigSlow 512 85 := by
  have h : gtab512 85 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 84) := by decide +kernel
  rw [h, gtab512_e84]; rfl
lemma gtab512_e86 : gtab512 86 = gridTrigSlow 512 86 := by
  have h : gtab512 86 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 85) := by decide +kernel
  rw [h, gtab512_e85]; rfl
lemma gtab512_e87 : gtab512 87 = gridTrigSlow 512 87 := by
  have h : gtab512 87 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 86) := by decide +kernel
  rw [h, gtab512_e86]; rfl
lemma gtab512_e88 : gtab512 88 = gridTrigSlow 512 88 := by
  have h : gtab512 88 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 87) := by decide +kernel
  rw [h, gtab512_e87]; rfl
lemma gtab512_e89 : gtab512 89 = gridTrigSlow 512 89 := by
  have h : gtab512 89 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 88) := by decide +kernel
  rw [h, gtab512_e88]; rfl
lemma gtab512_e90 : gtab512 90 = gridTrigSlow 512 90 := by
  have h : gtab512 90 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 89) := by decide +kernel
  rw [h, gtab512_e89]; rfl
lemma gtab512_e91 : gtab512 91 = gridTrigSlow 512 91 := by
  have h : gtab512 91 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 90) := by decide +kernel
  rw [h, gtab512_e90]; rfl
lemma gtab512_e92 : gtab512 92 = gridTrigSlow 512 92 := by
  have h : gtab512 92 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 91) := by decide +kernel
  rw [h, gtab512_e91]; rfl
lemma gtab512_e93 : gtab512 93 = gridTrigSlow 512 93 := by
  have h : gtab512 93 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 92) := by decide +kernel
  rw [h, gtab512_e92]; rfl
lemma gtab512_e94 : gtab512 94 = gridTrigSlow 512 94 := by
  have h : gtab512 94 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 93) := by decide +kernel
  rw [h, gtab512_e93]; rfl
lemma gtab512_e95 : gtab512 95 = gridTrigSlow 512 95 := by
  have h : gtab512 95 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 94) := by decide +kernel
  rw [h, gtab512_e94]; rfl
lemma gtab512_e96 : gtab512 96 = gridTrigSlow 512 96 := by
  have h : gtab512 96 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 95) := by decide +kernel
  rw [h, gtab512_e95]; rfl
lemma gtab512_e97 : gtab512 97 = gridTrigSlow 512 97 := by
  have h : gtab512 97 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 96) := by decide +kernel
  rw [h, gtab512_e96]; rfl
lemma gtab512_e98 : gtab512 98 = gridTrigSlow 512 98 := by
  have h : gtab512 98 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 97) := by decide +kernel
  rw [h, gtab512_e97]; rfl
lemma gtab512_e99 : gtab512 99 = gridTrigSlow 512 99 := by
  have h : gtab512 99 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 98) := by decide +kernel
  rw [h, gtab512_e98]; rfl
lemma gtab512_e100 : gtab512 100 = gridTrigSlow 512 100 := by
  have h : gtab512 100 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 99) := by decide +kernel
  rw [h, gtab512_e99]; rfl
lemma gtab512_e101 : gtab512 101 = gridTrigSlow 512 101 := by
  have h : gtab512 101 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 100) := by decide +kernel
  rw [h, gtab512_e100]; rfl
lemma gtab512_e102 : gtab512 102 = gridTrigSlow 512 102 := by
  have h : gtab512 102 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 101) := by decide +kernel
  rw [h, gtab512_e101]; rfl
lemma gtab512_e103 : gtab512 103 = gridTrigSlow 512 103 := by
  have h : gtab512 103 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 102) := by decide +kernel
  rw [h, gtab512_e102]; rfl
lemma gtab512_e104 : gtab512 104 = gridTrigSlow 512 104 := by
  have h : gtab512 104 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 103) := by decide +kernel
  rw [h, gtab512_e103]; rfl
lemma gtab512_e105 : gtab512 105 = gridTrigSlow 512 105 := by
  have h : gtab512 105 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 104) := by decide +kernel
  rw [h, gtab512_e104]; rfl
lemma gtab512_e106 : gtab512 106 = gridTrigSlow 512 106 := by
  have h : gtab512 106 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 105) := by decide +kernel
  rw [h, gtab512_e105]; rfl
lemma gtab512_e107 : gtab512 107 = gridTrigSlow 512 107 := by
  have h : gtab512 107 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 106) := by decide +kernel
  rw [h, gtab512_e106]; rfl
lemma gtab512_e108 : gtab512 108 = gridTrigSlow 512 108 := by
  have h : gtab512 108 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 107) := by decide +kernel
  rw [h, gtab512_e107]; rfl
lemma gtab512_e109 : gtab512 109 = gridTrigSlow 512 109 := by
  have h : gtab512 109 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 108) := by decide +kernel
  rw [h, gtab512_e108]; rfl
lemma gtab512_e110 : gtab512 110 = gridTrigSlow 512 110 := by
  have h : gtab512 110 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 109) := by decide +kernel
  rw [h, gtab512_e109]; rfl
lemma gtab512_e111 : gtab512 111 = gridTrigSlow 512 111 := by
  have h : gtab512 111 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 110) := by decide +kernel
  rw [h, gtab512_e110]; rfl
lemma gtab512_e112 : gtab512 112 = gridTrigSlow 512 112 := by
  have h : gtab512 112 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 111) := by decide +kernel
  rw [h, gtab512_e111]; rfl
lemma gtab512_e113 : gtab512 113 = gridTrigSlow 512 113 := by
  have h : gtab512 113 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 112) := by decide +kernel
  rw [h, gtab512_e112]; rfl
lemma gtab512_e114 : gtab512 114 = gridTrigSlow 512 114 := by
  have h : gtab512 114 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 113) := by decide +kernel
  rw [h, gtab512_e113]; rfl
lemma gtab512_e115 : gtab512 115 = gridTrigSlow 512 115 := by
  have h : gtab512 115 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 114) := by decide +kernel
  rw [h, gtab512_e114]; rfl
lemma gtab512_e116 : gtab512 116 = gridTrigSlow 512 116 := by
  have h : gtab512 116 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 115) := by decide +kernel
  rw [h, gtab512_e115]; rfl
lemma gtab512_e117 : gtab512 117 = gridTrigSlow 512 117 := by
  have h : gtab512 117 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 116) := by decide +kernel
  rw [h, gtab512_e116]; rfl
lemma gtab512_e118 : gtab512 118 = gridTrigSlow 512 118 := by
  have h : gtab512 118 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 117) := by decide +kernel
  rw [h, gtab512_e117]; rfl
lemma gtab512_e119 : gtab512 119 = gridTrigSlow 512 119 := by
  have h : gtab512 119 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 118) := by decide +kernel
  rw [h, gtab512_e118]; rfl
lemma gtab512_e120 : gtab512 120 = gridTrigSlow 512 120 := by
  have h : gtab512 120 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 119) := by decide +kernel
  rw [h, gtab512_e119]; rfl
lemma gtab512_e121 : gtab512 121 = gridTrigSlow 512 121 := by
  have h : gtab512 121 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 120) := by decide +kernel
  rw [h, gtab512_e120]; rfl
lemma gtab512_e122 : gtab512 122 = gridTrigSlow 512 122 := by
  have h : gtab512 122 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 121) := by decide +kernel
  rw [h, gtab512_e121]; rfl
lemma gtab512_e123 : gtab512 123 = gridTrigSlow 512 123 := by
  have h : gtab512 123 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 122) := by decide +kernel
  rw [h, gtab512_e122]; rfl
lemma gtab512_e124 : gtab512 124 = gridTrigSlow 512 124 := by
  have h : gtab512 124 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 123) := by decide +kernel
  rw [h, gtab512_e123]; rfl
lemma gtab512_e125 : gtab512 125 = gridTrigSlow 512 125 := by
  have h : gtab512 125 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 124) := by decide +kernel
  rw [h, gtab512_e124]; rfl
lemma gtab512_e126 : gtab512 126 = gridTrigSlow 512 126 := by
  have h : gtab512 126 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 125) := by decide +kernel
  rw [h, gtab512_e125]; rfl
lemma gtab512_e127 : gtab512 127 = gridTrigSlow 512 127 := by
  have h : gtab512 127 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 126) := by decide +kernel
  rw [h, gtab512_e126]; rfl
lemma gtab512_e128 : gtab512 128 = gridTrigSlow 512 128 := by
  have h : gtab512 128 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 127) := by decide +kernel
  rw [h, gtab512_e127]; rfl
lemma gtab512_e129 : gtab512 129 = gridTrigSlow 512 129 := by
  have h : gtab512 129 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 128) := by decide +kernel
  rw [h, gtab512_e128]; rfl
lemma gtab512_e130 : gtab512 130 = gridTrigSlow 512 130 := by
  have h : gtab512 130 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 129) := by decide +kernel
  rw [h, gtab512_e129]; rfl
lemma gtab512_e131 : gtab512 131 = gridTrigSlow 512 131 := by
  have h : gtab512 131 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 130) := by decide +kernel
  rw [h, gtab512_e130]; rfl
lemma gtab512_e132 : gtab512 132 = gridTrigSlow 512 132 := by
  have h : gtab512 132 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 131) := by decide +kernel
  rw [h, gtab512_e131]; rfl
lemma gtab512_e133 : gtab512 133 = gridTrigSlow 512 133 := by
  have h : gtab512 133 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 132) := by decide +kernel
  rw [h, gtab512_e132]; rfl
lemma gtab512_e134 : gtab512 134 = gridTrigSlow 512 134 := by
  have h : gtab512 134 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 133) := by decide +kernel
  rw [h, gtab512_e133]; rfl
lemma gtab512_e135 : gtab512 135 = gridTrigSlow 512 135 := by
  have h : gtab512 135 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 134) := by decide +kernel
  rw [h, gtab512_e134]; rfl
lemma gtab512_e136 : gtab512 136 = gridTrigSlow 512 136 := by
  have h : gtab512 136 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 135) := by decide +kernel
  rw [h, gtab512_e135]; rfl
lemma gtab512_e137 : gtab512 137 = gridTrigSlow 512 137 := by
  have h : gtab512 137 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 136) := by decide +kernel
  rw [h, gtab512_e136]; rfl
lemma gtab512_e138 : gtab512 138 = gridTrigSlow 512 138 := by
  have h : gtab512 138 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 137) := by decide +kernel
  rw [h, gtab512_e137]; rfl
lemma gtab512_e139 : gtab512 139 = gridTrigSlow 512 139 := by
  have h : gtab512 139 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 138) := by decide +kernel
  rw [h, gtab512_e138]; rfl
lemma gtab512_e140 : gtab512 140 = gridTrigSlow 512 140 := by
  have h : gtab512 140 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 139) := by decide +kernel
  rw [h, gtab512_e139]; rfl
lemma gtab512_e141 : gtab512 141 = gridTrigSlow 512 141 := by
  have h : gtab512 141 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 140) := by decide +kernel
  rw [h, gtab512_e140]; rfl
lemma gtab512_e142 : gtab512 142 = gridTrigSlow 512 142 := by
  have h : gtab512 142 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 141) := by decide +kernel
  rw [h, gtab512_e141]; rfl
lemma gtab512_e143 : gtab512 143 = gridTrigSlow 512 143 := by
  have h : gtab512 143 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 142) := by decide +kernel
  rw [h, gtab512_e142]; rfl
lemma gtab512_e144 : gtab512 144 = gridTrigSlow 512 144 := by
  have h : gtab512 144 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 143) := by decide +kernel
  rw [h, gtab512_e143]; rfl
lemma gtab512_e145 : gtab512 145 = gridTrigSlow 512 145 := by
  have h : gtab512 145 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 144) := by decide +kernel
  rw [h, gtab512_e144]; rfl
lemma gtab512_e146 : gtab512 146 = gridTrigSlow 512 146 := by
  have h : gtab512 146 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 145) := by decide +kernel
  rw [h, gtab512_e145]; rfl
lemma gtab512_e147 : gtab512 147 = gridTrigSlow 512 147 := by
  have h : gtab512 147 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 146) := by decide +kernel
  rw [h, gtab512_e146]; rfl
lemma gtab512_e148 : gtab512 148 = gridTrigSlow 512 148 := by
  have h : gtab512 148 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 147) := by decide +kernel
  rw [h, gtab512_e147]; rfl
lemma gtab512_e149 : gtab512 149 = gridTrigSlow 512 149 := by
  have h : gtab512 149 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 148) := by decide +kernel
  rw [h, gtab512_e148]; rfl
lemma gtab512_e150 : gtab512 150 = gridTrigSlow 512 150 := by
  have h : gtab512 150 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 149) := by decide +kernel
  rw [h, gtab512_e149]; rfl
lemma gtab512_e151 : gtab512 151 = gridTrigSlow 512 151 := by
  have h : gtab512 151 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 150) := by decide +kernel
  rw [h, gtab512_e150]; rfl
lemma gtab512_e152 : gtab512 152 = gridTrigSlow 512 152 := by
  have h : gtab512 152 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 151) := by decide +kernel
  rw [h, gtab512_e151]; rfl
lemma gtab512_e153 : gtab512 153 = gridTrigSlow 512 153 := by
  have h : gtab512 153 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 152) := by decide +kernel
  rw [h, gtab512_e152]; rfl
lemma gtab512_e154 : gtab512 154 = gridTrigSlow 512 154 := by
  have h : gtab512 154 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 153) := by decide +kernel
  rw [h, gtab512_e153]; rfl
lemma gtab512_e155 : gtab512 155 = gridTrigSlow 512 155 := by
  have h : gtab512 155 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 154) := by decide +kernel
  rw [h, gtab512_e154]; rfl
lemma gtab512_e156 : gtab512 156 = gridTrigSlow 512 156 := by
  have h : gtab512 156 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 155) := by decide +kernel
  rw [h, gtab512_e155]; rfl
lemma gtab512_e157 : gtab512 157 = gridTrigSlow 512 157 := by
  have h : gtab512 157 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 156) := by decide +kernel
  rw [h, gtab512_e156]; rfl
lemma gtab512_e158 : gtab512 158 = gridTrigSlow 512 158 := by
  have h : gtab512 158 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 157) := by decide +kernel
  rw [h, gtab512_e157]; rfl
lemma gtab512_e159 : gtab512 159 = gridTrigSlow 512 159 := by
  have h : gtab512 159 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 158) := by decide +kernel
  rw [h, gtab512_e158]; rfl
lemma gtab512_e160 : gtab512 160 = gridTrigSlow 512 160 := by
  have h : gtab512 160 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 159) := by decide +kernel
  rw [h, gtab512_e159]; rfl
lemma gtab512_e161 : gtab512 161 = gridTrigSlow 512 161 := by
  have h : gtab512 161 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 160) := by decide +kernel
  rw [h, gtab512_e160]; rfl
lemma gtab512_e162 : gtab512 162 = gridTrigSlow 512 162 := by
  have h : gtab512 162 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 161) := by decide +kernel
  rw [h, gtab512_e161]; rfl
lemma gtab512_e163 : gtab512 163 = gridTrigSlow 512 163 := by
  have h : gtab512 163 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 162) := by decide +kernel
  rw [h, gtab512_e162]; rfl
lemma gtab512_e164 : gtab512 164 = gridTrigSlow 512 164 := by
  have h : gtab512 164 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 163) := by decide +kernel
  rw [h, gtab512_e163]; rfl
lemma gtab512_e165 : gtab512 165 = gridTrigSlow 512 165 := by
  have h : gtab512 165 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 164) := by decide +kernel
  rw [h, gtab512_e164]; rfl
lemma gtab512_e166 : gtab512 166 = gridTrigSlow 512 166 := by
  have h : gtab512 166 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 165) := by decide +kernel
  rw [h, gtab512_e165]; rfl
lemma gtab512_e167 : gtab512 167 = gridTrigSlow 512 167 := by
  have h : gtab512 167 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 166) := by decide +kernel
  rw [h, gtab512_e166]; rfl
lemma gtab512_e168 : gtab512 168 = gridTrigSlow 512 168 := by
  have h : gtab512 168 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 167) := by decide +kernel
  rw [h, gtab512_e167]; rfl
lemma gtab512_e169 : gtab512 169 = gridTrigSlow 512 169 := by
  have h : gtab512 169 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 168) := by decide +kernel
  rw [h, gtab512_e168]; rfl
lemma gtab512_e170 : gtab512 170 = gridTrigSlow 512 170 := by
  have h : gtab512 170 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 169) := by decide +kernel
  rw [h, gtab512_e169]; rfl
lemma gtab512_e171 : gtab512 171 = gridTrigSlow 512 171 := by
  have h : gtab512 171 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 170) := by decide +kernel
  rw [h, gtab512_e170]; rfl
lemma gtab512_e172 : gtab512 172 = gridTrigSlow 512 172 := by
  have h : gtab512 172 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 171) := by decide +kernel
  rw [h, gtab512_e171]; rfl
lemma gtab512_e173 : gtab512 173 = gridTrigSlow 512 173 := by
  have h : gtab512 173 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 172) := by decide +kernel
  rw [h, gtab512_e172]; rfl
lemma gtab512_e174 : gtab512 174 = gridTrigSlow 512 174 := by
  have h : gtab512 174 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 173) := by decide +kernel
  rw [h, gtab512_e173]; rfl
lemma gtab512_e175 : gtab512 175 = gridTrigSlow 512 175 := by
  have h : gtab512 175 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 174) := by decide +kernel
  rw [h, gtab512_e174]; rfl
lemma gtab512_e176 : gtab512 176 = gridTrigSlow 512 176 := by
  have h : gtab512 176 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 175) := by decide +kernel
  rw [h, gtab512_e175]; rfl
lemma gtab512_e177 : gtab512 177 = gridTrigSlow 512 177 := by
  have h : gtab512 177 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 176) := by decide +kernel
  rw [h, gtab512_e176]; rfl
lemma gtab512_e178 : gtab512 178 = gridTrigSlow 512 178 := by
  have h : gtab512 178 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 177) := by decide +kernel
  rw [h, gtab512_e177]; rfl
lemma gtab512_e179 : gtab512 179 = gridTrigSlow 512 179 := by
  have h : gtab512 179 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 178) := by decide +kernel
  rw [h, gtab512_e178]; rfl
lemma gtab512_e180 : gtab512 180 = gridTrigSlow 512 180 := by
  have h : gtab512 180 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 179) := by decide +kernel
  rw [h, gtab512_e179]; rfl
lemma gtab512_e181 : gtab512 181 = gridTrigSlow 512 181 := by
  have h : gtab512 181 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 180) := by decide +kernel
  rw [h, gtab512_e180]; rfl
lemma gtab512_e182 : gtab512 182 = gridTrigSlow 512 182 := by
  have h : gtab512 182 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 181) := by decide +kernel
  rw [h, gtab512_e181]; rfl
lemma gtab512_e183 : gtab512 183 = gridTrigSlow 512 183 := by
  have h : gtab512 183 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 182) := by decide +kernel
  rw [h, gtab512_e182]; rfl
lemma gtab512_e184 : gtab512 184 = gridTrigSlow 512 184 := by
  have h : gtab512 184 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 183) := by decide +kernel
  rw [h, gtab512_e183]; rfl
lemma gtab512_e185 : gtab512 185 = gridTrigSlow 512 185 := by
  have h : gtab512 185 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 184) := by decide +kernel
  rw [h, gtab512_e184]; rfl
lemma gtab512_e186 : gtab512 186 = gridTrigSlow 512 186 := by
  have h : gtab512 186 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 185) := by decide +kernel
  rw [h, gtab512_e185]; rfl
lemma gtab512_e187 : gtab512 187 = gridTrigSlow 512 187 := by
  have h : gtab512 187 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 186) := by decide +kernel
  rw [h, gtab512_e186]; rfl
lemma gtab512_e188 : gtab512 188 = gridTrigSlow 512 188 := by
  have h : gtab512 188 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 187) := by decide +kernel
  rw [h, gtab512_e187]; rfl
lemma gtab512_e189 : gtab512 189 = gridTrigSlow 512 189 := by
  have h : gtab512 189 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 188) := by decide +kernel
  rw [h, gtab512_e188]; rfl
lemma gtab512_e190 : gtab512 190 = gridTrigSlow 512 190 := by
  have h : gtab512 190 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 189) := by decide +kernel
  rw [h, gtab512_e189]; rfl
lemma gtab512_e191 : gtab512 191 = gridTrigSlow 512 191 := by
  have h : gtab512 191 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 190) := by decide +kernel
  rw [h, gtab512_e190]; rfl
lemma gtab512_e192 : gtab512 192 = gridTrigSlow 512 192 := by
  have h : gtab512 192 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 191) := by decide +kernel
  rw [h, gtab512_e191]; rfl
lemma gtab512_e193 : gtab512 193 = gridTrigSlow 512 193 := by
  have h : gtab512 193 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 192) := by decide +kernel
  rw [h, gtab512_e192]; rfl
lemma gtab512_e194 : gtab512 194 = gridTrigSlow 512 194 := by
  have h : gtab512 194 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 193) := by decide +kernel
  rw [h, gtab512_e193]; rfl
lemma gtab512_e195 : gtab512 195 = gridTrigSlow 512 195 := by
  have h : gtab512 195 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 194) := by decide +kernel
  rw [h, gtab512_e194]; rfl
lemma gtab512_e196 : gtab512 196 = gridTrigSlow 512 196 := by
  have h : gtab512 196 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 195) := by decide +kernel
  rw [h, gtab512_e195]; rfl
lemma gtab512_e197 : gtab512 197 = gridTrigSlow 512 197 := by
  have h : gtab512 197 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 196) := by decide +kernel
  rw [h, gtab512_e196]; rfl
lemma gtab512_e198 : gtab512 198 = gridTrigSlow 512 198 := by
  have h : gtab512 198 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 197) := by decide +kernel
  rw [h, gtab512_e197]; rfl
lemma gtab512_e199 : gtab512 199 = gridTrigSlow 512 199 := by
  have h : gtab512 199 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 198) := by decide +kernel
  rw [h, gtab512_e198]; rfl
lemma gtab512_e200 : gtab512 200 = gridTrigSlow 512 200 := by
  have h : gtab512 200 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 199) := by decide +kernel
  rw [h, gtab512_e199]; rfl
lemma gtab512_e201 : gtab512 201 = gridTrigSlow 512 201 := by
  have h : gtab512 201 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 200) := by decide +kernel
  rw [h, gtab512_e200]; rfl
lemma gtab512_e202 : gtab512 202 = gridTrigSlow 512 202 := by
  have h : gtab512 202 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 201) := by decide +kernel
  rw [h, gtab512_e201]; rfl
lemma gtab512_e203 : gtab512 203 = gridTrigSlow 512 203 := by
  have h : gtab512 203 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 202) := by decide +kernel
  rw [h, gtab512_e202]; rfl
lemma gtab512_e204 : gtab512 204 = gridTrigSlow 512 204 := by
  have h : gtab512 204 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 203) := by decide +kernel
  rw [h, gtab512_e203]; rfl
lemma gtab512_e205 : gtab512 205 = gridTrigSlow 512 205 := by
  have h : gtab512 205 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 204) := by decide +kernel
  rw [h, gtab512_e204]; rfl
lemma gtab512_e206 : gtab512 206 = gridTrigSlow 512 206 := by
  have h : gtab512 206 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 205) := by decide +kernel
  rw [h, gtab512_e205]; rfl
lemma gtab512_e207 : gtab512 207 = gridTrigSlow 512 207 := by
  have h : gtab512 207 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 206) := by decide +kernel
  rw [h, gtab512_e206]; rfl
lemma gtab512_e208 : gtab512 208 = gridTrigSlow 512 208 := by
  have h : gtab512 208 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 207) := by decide +kernel
  rw [h, gtab512_e207]; rfl
lemma gtab512_e209 : gtab512 209 = gridTrigSlow 512 209 := by
  have h : gtab512 209 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 208) := by decide +kernel
  rw [h, gtab512_e208]; rfl
lemma gtab512_e210 : gtab512 210 = gridTrigSlow 512 210 := by
  have h : gtab512 210 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 209) := by decide +kernel
  rw [h, gtab512_e209]; rfl
lemma gtab512_e211 : gtab512 211 = gridTrigSlow 512 211 := by
  have h : gtab512 211 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 210) := by decide +kernel
  rw [h, gtab512_e210]; rfl
lemma gtab512_e212 : gtab512 212 = gridTrigSlow 512 212 := by
  have h : gtab512 212 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 211) := by decide +kernel
  rw [h, gtab512_e211]; rfl
lemma gtab512_e213 : gtab512 213 = gridTrigSlow 512 213 := by
  have h : gtab512 213 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 212) := by decide +kernel
  rw [h, gtab512_e212]; rfl
lemma gtab512_e214 : gtab512 214 = gridTrigSlow 512 214 := by
  have h : gtab512 214 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 213) := by decide +kernel
  rw [h, gtab512_e213]; rfl
lemma gtab512_e215 : gtab512 215 = gridTrigSlow 512 215 := by
  have h : gtab512 215 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 214) := by decide +kernel
  rw [h, gtab512_e214]; rfl
lemma gtab512_e216 : gtab512 216 = gridTrigSlow 512 216 := by
  have h : gtab512 216 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 215) := by decide +kernel
  rw [h, gtab512_e215]; rfl
lemma gtab512_e217 : gtab512 217 = gridTrigSlow 512 217 := by
  have h : gtab512 217 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 216) := by decide +kernel
  rw [h, gtab512_e216]; rfl
lemma gtab512_e218 : gtab512 218 = gridTrigSlow 512 218 := by
  have h : gtab512 218 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 217) := by decide +kernel
  rw [h, gtab512_e217]; rfl
lemma gtab512_e219 : gtab512 219 = gridTrigSlow 512 219 := by
  have h : gtab512 219 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 218) := by decide +kernel
  rw [h, gtab512_e218]; rfl
lemma gtab512_e220 : gtab512 220 = gridTrigSlow 512 220 := by
  have h : gtab512 220 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 219) := by decide +kernel
  rw [h, gtab512_e219]; rfl
lemma gtab512_e221 : gtab512 221 = gridTrigSlow 512 221 := by
  have h : gtab512 221 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 220) := by decide +kernel
  rw [h, gtab512_e220]; rfl
lemma gtab512_e222 : gtab512 222 = gridTrigSlow 512 222 := by
  have h : gtab512 222 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 221) := by decide +kernel
  rw [h, gtab512_e221]; rfl
lemma gtab512_e223 : gtab512 223 = gridTrigSlow 512 223 := by
  have h : gtab512 223 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 222) := by decide +kernel
  rw [h, gtab512_e222]; rfl
lemma gtab512_e224 : gtab512 224 = gridTrigSlow 512 224 := by
  have h : gtab512 224 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 223) := by decide +kernel
  rw [h, gtab512_e223]; rfl
lemma gtab512_e225 : gtab512 225 = gridTrigSlow 512 225 := by
  have h : gtab512 225 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 224) := by decide +kernel
  rw [h, gtab512_e224]; rfl
lemma gtab512_e226 : gtab512 226 = gridTrigSlow 512 226 := by
  have h : gtab512 226 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 225) := by decide +kernel
  rw [h, gtab512_e225]; rfl
lemma gtab512_e227 : gtab512 227 = gridTrigSlow 512 227 := by
  have h : gtab512 227 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 226) := by decide +kernel
  rw [h, gtab512_e226]; rfl
lemma gtab512_e228 : gtab512 228 = gridTrigSlow 512 228 := by
  have h : gtab512 228 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 227) := by decide +kernel
  rw [h, gtab512_e227]; rfl
lemma gtab512_e229 : gtab512 229 = gridTrigSlow 512 229 := by
  have h : gtab512 229 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 228) := by decide +kernel
  rw [h, gtab512_e228]; rfl
lemma gtab512_e230 : gtab512 230 = gridTrigSlow 512 230 := by
  have h : gtab512 230 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 229) := by decide +kernel
  rw [h, gtab512_e229]; rfl
lemma gtab512_e231 : gtab512 231 = gridTrigSlow 512 231 := by
  have h : gtab512 231 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 230) := by decide +kernel
  rw [h, gtab512_e230]; rfl
lemma gtab512_e232 : gtab512 232 = gridTrigSlow 512 232 := by
  have h : gtab512 232 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 231) := by decide +kernel
  rw [h, gtab512_e231]; rfl
lemma gtab512_e233 : gtab512 233 = gridTrigSlow 512 233 := by
  have h : gtab512 233 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 232) := by decide +kernel
  rw [h, gtab512_e232]; rfl
lemma gtab512_e234 : gtab512 234 = gridTrigSlow 512 234 := by
  have h : gtab512 234 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 233) := by decide +kernel
  rw [h, gtab512_e233]; rfl
lemma gtab512_e235 : gtab512 235 = gridTrigSlow 512 235 := by
  have h : gtab512 235 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 234) := by decide +kernel
  rw [h, gtab512_e234]; rfl
lemma gtab512_e236 : gtab512 236 = gridTrigSlow 512 236 := by
  have h : gtab512 236 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 235) := by decide +kernel
  rw [h, gtab512_e235]; rfl
lemma gtab512_e237 : gtab512 237 = gridTrigSlow 512 237 := by
  have h : gtab512 237 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 236) := by decide +kernel
  rw [h, gtab512_e236]; rfl
lemma gtab512_e238 : gtab512 238 = gridTrigSlow 512 238 := by
  have h : gtab512 238 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 237) := by decide +kernel
  rw [h, gtab512_e237]; rfl
lemma gtab512_e239 : gtab512 239 = gridTrigSlow 512 239 := by
  have h : gtab512 239 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 238) := by decide +kernel
  rw [h, gtab512_e238]; rfl
lemma gtab512_e240 : gtab512 240 = gridTrigSlow 512 240 := by
  have h : gtab512 240 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 239) := by decide +kernel
  rw [h, gtab512_e239]; rfl
lemma gtab512_e241 : gtab512 241 = gridTrigSlow 512 241 := by
  have h : gtab512 241 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 240) := by decide +kernel
  rw [h, gtab512_e240]; rfl
lemma gtab512_e242 : gtab512 242 = gridTrigSlow 512 242 := by
  have h : gtab512 242 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 241) := by decide +kernel
  rw [h, gtab512_e241]; rfl
lemma gtab512_e243 : gtab512 243 = gridTrigSlow 512 243 := by
  have h : gtab512 243 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 242) := by decide +kernel
  rw [h, gtab512_e242]; rfl
lemma gtab512_e244 : gtab512 244 = gridTrigSlow 512 244 := by
  have h : gtab512 244 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 243) := by decide +kernel
  rw [h, gtab512_e243]; rfl
lemma gtab512_e245 : gtab512 245 = gridTrigSlow 512 245 := by
  have h : gtab512 245 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 244) := by decide +kernel
  rw [h, gtab512_e244]; rfl
lemma gtab512_e246 : gtab512 246 = gridTrigSlow 512 246 := by
  have h : gtab512 246 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 245) := by decide +kernel
  rw [h, gtab512_e245]; rfl
lemma gtab512_e247 : gtab512 247 = gridTrigSlow 512 247 := by
  have h : gtab512 247 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 246) := by decide +kernel
  rw [h, gtab512_e246]; rfl
lemma gtab512_e248 : gtab512 248 = gridTrigSlow 512 248 := by
  have h : gtab512 248 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 247) := by decide +kernel
  rw [h, gtab512_e247]; rfl
lemma gtab512_e249 : gtab512 249 = gridTrigSlow 512 249 := by
  have h : gtab512 249 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 248) := by decide +kernel
  rw [h, gtab512_e248]; rfl
lemma gtab512_e250 : gtab512 250 = gridTrigSlow 512 250 := by
  have h : gtab512 250 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 249) := by decide +kernel
  rw [h, gtab512_e249]; rfl
lemma gtab512_e251 : gtab512 251 = gridTrigSlow 512 251 := by
  have h : gtab512 251 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 250) := by decide +kernel
  rw [h, gtab512_e250]; rfl
lemma gtab512_e252 : gtab512 252 = gridTrigSlow 512 252 := by
  have h : gtab512 252 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 251) := by decide +kernel
  rw [h, gtab512_e251]; rfl
lemma gtab512_e253 : gtab512 253 = gridTrigSlow 512 253 := by
  have h : gtab512 253 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 252) := by decide +kernel
  rw [h, gtab512_e252]; rfl
lemma gtab512_e254 : gtab512 254 = gridTrigSlow 512 254 := by
  have h : gtab512 254 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 253) := by decide +kernel
  rw [h, gtab512_e253]; rfl
lemma gtab512_e255 : gtab512 255 = gridTrigSlow 512 255 := by
  have h : gtab512 255 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 254) := by decide +kernel
  rw [h, gtab512_e254]; rfl
lemma gtab512_e256 : gtab512 256 = gridTrigSlow 512 256 := by
  have h : gtab512 256 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 255) := by decide +kernel
  rw [h, gtab512_e255]; rfl
lemma gtab512_e257 : gtab512 257 = gridTrigSlow 512 257 := by
  have h : gtab512 257 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 256) := by decide +kernel
  rw [h, gtab512_e256]; rfl
lemma gtab512_e258 : gtab512 258 = gridTrigSlow 512 258 := by
  have h : gtab512 258 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 257) := by decide +kernel
  rw [h, gtab512_e257]; rfl
lemma gtab512_e259 : gtab512 259 = gridTrigSlow 512 259 := by
  have h : gtab512 259 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 258) := by decide +kernel
  rw [h, gtab512_e258]; rfl
lemma gtab512_e260 : gtab512 260 = gridTrigSlow 512 260 := by
  have h : gtab512 260 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 259) := by decide +kernel
  rw [h, gtab512_e259]; rfl
lemma gtab512_e261 : gtab512 261 = gridTrigSlow 512 261 := by
  have h : gtab512 261 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 260) := by decide +kernel
  rw [h, gtab512_e260]; rfl
lemma gtab512_e262 : gtab512 262 = gridTrigSlow 512 262 := by
  have h : gtab512 262 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 261) := by decide +kernel
  rw [h, gtab512_e261]; rfl
lemma gtab512_e263 : gtab512 263 = gridTrigSlow 512 263 := by
  have h : gtab512 263 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 262) := by decide +kernel
  rw [h, gtab512_e262]; rfl
lemma gtab512_e264 : gtab512 264 = gridTrigSlow 512 264 := by
  have h : gtab512 264 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 263) := by decide +kernel
  rw [h, gtab512_e263]; rfl
lemma gtab512_e265 : gtab512 265 = gridTrigSlow 512 265 := by
  have h : gtab512 265 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 264) := by decide +kernel
  rw [h, gtab512_e264]; rfl
lemma gtab512_e266 : gtab512 266 = gridTrigSlow 512 266 := by
  have h : gtab512 266 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 265) := by decide +kernel
  rw [h, gtab512_e265]; rfl
lemma gtab512_e267 : gtab512 267 = gridTrigSlow 512 267 := by
  have h : gtab512 267 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 266) := by decide +kernel
  rw [h, gtab512_e266]; rfl
lemma gtab512_e268 : gtab512 268 = gridTrigSlow 512 268 := by
  have h : gtab512 268 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 267) := by decide +kernel
  rw [h, gtab512_e267]; rfl
lemma gtab512_e269 : gtab512 269 = gridTrigSlow 512 269 := by
  have h : gtab512 269 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 268) := by decide +kernel
  rw [h, gtab512_e268]; rfl
lemma gtab512_e270 : gtab512 270 = gridTrigSlow 512 270 := by
  have h : gtab512 270 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 269) := by decide +kernel
  rw [h, gtab512_e269]; rfl
lemma gtab512_e271 : gtab512 271 = gridTrigSlow 512 271 := by
  have h : gtab512 271 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 270) := by decide +kernel
  rw [h, gtab512_e270]; rfl
lemma gtab512_e272 : gtab512 272 = gridTrigSlow 512 272 := by
  have h : gtab512 272 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 271) := by decide +kernel
  rw [h, gtab512_e271]; rfl
lemma gtab512_e273 : gtab512 273 = gridTrigSlow 512 273 := by
  have h : gtab512 273 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 272) := by decide +kernel
  rw [h, gtab512_e272]; rfl
lemma gtab512_e274 : gtab512 274 = gridTrigSlow 512 274 := by
  have h : gtab512 274 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 273) := by decide +kernel
  rw [h, gtab512_e273]; rfl
lemma gtab512_e275 : gtab512 275 = gridTrigSlow 512 275 := by
  have h : gtab512 275 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 274) := by decide +kernel
  rw [h, gtab512_e274]; rfl
lemma gtab512_e276 : gtab512 276 = gridTrigSlow 512 276 := by
  have h : gtab512 276 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 275) := by decide +kernel
  rw [h, gtab512_e275]; rfl
lemma gtab512_e277 : gtab512 277 = gridTrigSlow 512 277 := by
  have h : gtab512 277 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 276) := by decide +kernel
  rw [h, gtab512_e276]; rfl
lemma gtab512_e278 : gtab512 278 = gridTrigSlow 512 278 := by
  have h : gtab512 278 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 277) := by decide +kernel
  rw [h, gtab512_e277]; rfl
lemma gtab512_e279 : gtab512 279 = gridTrigSlow 512 279 := by
  have h : gtab512 279 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 278) := by decide +kernel
  rw [h, gtab512_e278]; rfl
lemma gtab512_e280 : gtab512 280 = gridTrigSlow 512 280 := by
  have h : gtab512 280 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 279) := by decide +kernel
  rw [h, gtab512_e279]; rfl
lemma gtab512_e281 : gtab512 281 = gridTrigSlow 512 281 := by
  have h : gtab512 281 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 280) := by decide +kernel
  rw [h, gtab512_e280]; rfl
lemma gtab512_e282 : gtab512 282 = gridTrigSlow 512 282 := by
  have h : gtab512 282 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 281) := by decide +kernel
  rw [h, gtab512_e281]; rfl
lemma gtab512_e283 : gtab512 283 = gridTrigSlow 512 283 := by
  have h : gtab512 283 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 282) := by decide +kernel
  rw [h, gtab512_e282]; rfl
lemma gtab512_e284 : gtab512 284 = gridTrigSlow 512 284 := by
  have h : gtab512 284 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 283) := by decide +kernel
  rw [h, gtab512_e283]; rfl
lemma gtab512_e285 : gtab512 285 = gridTrigSlow 512 285 := by
  have h : gtab512 285 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 284) := by decide +kernel
  rw [h, gtab512_e284]; rfl
lemma gtab512_e286 : gtab512 286 = gridTrigSlow 512 286 := by
  have h : gtab512 286 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 285) := by decide +kernel
  rw [h, gtab512_e285]; rfl
lemma gtab512_e287 : gtab512 287 = gridTrigSlow 512 287 := by
  have h : gtab512 287 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 286) := by decide +kernel
  rw [h, gtab512_e286]; rfl
lemma gtab512_e288 : gtab512 288 = gridTrigSlow 512 288 := by
  have h : gtab512 288 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 287) := by decide +kernel
  rw [h, gtab512_e287]; rfl
lemma gtab512_e289 : gtab512 289 = gridTrigSlow 512 289 := by
  have h : gtab512 289 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 288) := by decide +kernel
  rw [h, gtab512_e288]; rfl
lemma gtab512_e290 : gtab512 290 = gridTrigSlow 512 290 := by
  have h : gtab512 290 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 289) := by decide +kernel
  rw [h, gtab512_e289]; rfl
lemma gtab512_e291 : gtab512 291 = gridTrigSlow 512 291 := by
  have h : gtab512 291 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 290) := by decide +kernel
  rw [h, gtab512_e290]; rfl
lemma gtab512_e292 : gtab512 292 = gridTrigSlow 512 292 := by
  have h : gtab512 292 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 291) := by decide +kernel
  rw [h, gtab512_e291]; rfl
lemma gtab512_e293 : gtab512 293 = gridTrigSlow 512 293 := by
  have h : gtab512 293 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 292) := by decide +kernel
  rw [h, gtab512_e292]; rfl
lemma gtab512_e294 : gtab512 294 = gridTrigSlow 512 294 := by
  have h : gtab512 294 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 293) := by decide +kernel
  rw [h, gtab512_e293]; rfl
lemma gtab512_e295 : gtab512 295 = gridTrigSlow 512 295 := by
  have h : gtab512 295 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 294) := by decide +kernel
  rw [h, gtab512_e294]; rfl
lemma gtab512_e296 : gtab512 296 = gridTrigSlow 512 296 := by
  have h : gtab512 296 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 295) := by decide +kernel
  rw [h, gtab512_e295]; rfl
lemma gtab512_e297 : gtab512 297 = gridTrigSlow 512 297 := by
  have h : gtab512 297 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 296) := by decide +kernel
  rw [h, gtab512_e296]; rfl
lemma gtab512_e298 : gtab512 298 = gridTrigSlow 512 298 := by
  have h : gtab512 298 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 297) := by decide +kernel
  rw [h, gtab512_e297]; rfl
lemma gtab512_e299 : gtab512 299 = gridTrigSlow 512 299 := by
  have h : gtab512 299 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 298) := by decide +kernel
  rw [h, gtab512_e298]; rfl
lemma gtab512_e300 : gtab512 300 = gridTrigSlow 512 300 := by
  have h : gtab512 300 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 299) := by decide +kernel
  rw [h, gtab512_e299]; rfl
lemma gtab512_e301 : gtab512 301 = gridTrigSlow 512 301 := by
  have h : gtab512 301 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 300) := by decide +kernel
  rw [h, gtab512_e300]; rfl
lemma gtab512_e302 : gtab512 302 = gridTrigSlow 512 302 := by
  have h : gtab512 302 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 301) := by decide +kernel
  rw [h, gtab512_e301]; rfl
lemma gtab512_e303 : gtab512 303 = gridTrigSlow 512 303 := by
  have h : gtab512 303 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 302) := by decide +kernel
  rw [h, gtab512_e302]; rfl
lemma gtab512_e304 : gtab512 304 = gridTrigSlow 512 304 := by
  have h : gtab512 304 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 303) := by decide +kernel
  rw [h, gtab512_e303]; rfl
lemma gtab512_e305 : gtab512 305 = gridTrigSlow 512 305 := by
  have h : gtab512 305 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 304) := by decide +kernel
  rw [h, gtab512_e304]; rfl
lemma gtab512_e306 : gtab512 306 = gridTrigSlow 512 306 := by
  have h : gtab512 306 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 305) := by decide +kernel
  rw [h, gtab512_e305]; rfl
lemma gtab512_e307 : gtab512 307 = gridTrigSlow 512 307 := by
  have h : gtab512 307 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 306) := by decide +kernel
  rw [h, gtab512_e306]; rfl
lemma gtab512_e308 : gtab512 308 = gridTrigSlow 512 308 := by
  have h : gtab512 308 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 307) := by decide +kernel
  rw [h, gtab512_e307]; rfl
lemma gtab512_e309 : gtab512 309 = gridTrigSlow 512 309 := by
  have h : gtab512 309 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 308) := by decide +kernel
  rw [h, gtab512_e308]; rfl
lemma gtab512_e310 : gtab512 310 = gridTrigSlow 512 310 := by
  have h : gtab512 310 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 309) := by decide +kernel
  rw [h, gtab512_e309]; rfl
lemma gtab512_e311 : gtab512 311 = gridTrigSlow 512 311 := by
  have h : gtab512 311 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 310) := by decide +kernel
  rw [h, gtab512_e310]; rfl
lemma gtab512_e312 : gtab512 312 = gridTrigSlow 512 312 := by
  have h : gtab512 312 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 311) := by decide +kernel
  rw [h, gtab512_e311]; rfl
lemma gtab512_e313 : gtab512 313 = gridTrigSlow 512 313 := by
  have h : gtab512 313 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 312) := by decide +kernel
  rw [h, gtab512_e312]; rfl
lemma gtab512_e314 : gtab512 314 = gridTrigSlow 512 314 := by
  have h : gtab512 314 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 313) := by decide +kernel
  rw [h, gtab512_e313]; rfl
lemma gtab512_e315 : gtab512 315 = gridTrigSlow 512 315 := by
  have h : gtab512 315 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 314) := by decide +kernel
  rw [h, gtab512_e314]; rfl
lemma gtab512_e316 : gtab512 316 = gridTrigSlow 512 316 := by
  have h : gtab512 316 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 315) := by decide +kernel
  rw [h, gtab512_e315]; rfl
lemma gtab512_e317 : gtab512 317 = gridTrigSlow 512 317 := by
  have h : gtab512 317 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 316) := by decide +kernel
  rw [h, gtab512_e316]; rfl
lemma gtab512_e318 : gtab512 318 = gridTrigSlow 512 318 := by
  have h : gtab512 318 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 317) := by decide +kernel
  rw [h, gtab512_e317]; rfl
lemma gtab512_e319 : gtab512 319 = gridTrigSlow 512 319 := by
  have h : gtab512 319 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 318) := by decide +kernel
  rw [h, gtab512_e318]; rfl
lemma gtab512_e320 : gtab512 320 = gridTrigSlow 512 320 := by
  have h : gtab512 320 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 319) := by decide +kernel
  rw [h, gtab512_e319]; rfl
lemma gtab512_e321 : gtab512 321 = gridTrigSlow 512 321 := by
  have h : gtab512 321 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 320) := by decide +kernel
  rw [h, gtab512_e320]; rfl
lemma gtab512_e322 : gtab512 322 = gridTrigSlow 512 322 := by
  have h : gtab512 322 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 321) := by decide +kernel
  rw [h, gtab512_e321]; rfl
lemma gtab512_e323 : gtab512 323 = gridTrigSlow 512 323 := by
  have h : gtab512 323 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 322) := by decide +kernel
  rw [h, gtab512_e322]; rfl
lemma gtab512_e324 : gtab512 324 = gridTrigSlow 512 324 := by
  have h : gtab512 324 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 323) := by decide +kernel
  rw [h, gtab512_e323]; rfl
lemma gtab512_e325 : gtab512 325 = gridTrigSlow 512 325 := by
  have h : gtab512 325 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 324) := by decide +kernel
  rw [h, gtab512_e324]; rfl
lemma gtab512_e326 : gtab512 326 = gridTrigSlow 512 326 := by
  have h : gtab512 326 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 325) := by decide +kernel
  rw [h, gtab512_e325]; rfl
lemma gtab512_e327 : gtab512 327 = gridTrigSlow 512 327 := by
  have h : gtab512 327 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 326) := by decide +kernel
  rw [h, gtab512_e326]; rfl
lemma gtab512_e328 : gtab512 328 = gridTrigSlow 512 328 := by
  have h : gtab512 328 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 327) := by decide +kernel
  rw [h, gtab512_e327]; rfl
lemma gtab512_e329 : gtab512 329 = gridTrigSlow 512 329 := by
  have h : gtab512 329 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 328) := by decide +kernel
  rw [h, gtab512_e328]; rfl
lemma gtab512_e330 : gtab512 330 = gridTrigSlow 512 330 := by
  have h : gtab512 330 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 329) := by decide +kernel
  rw [h, gtab512_e329]; rfl
lemma gtab512_e331 : gtab512 331 = gridTrigSlow 512 331 := by
  have h : gtab512 331 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 330) := by decide +kernel
  rw [h, gtab512_e330]; rfl
lemma gtab512_e332 : gtab512 332 = gridTrigSlow 512 332 := by
  have h : gtab512 332 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 331) := by decide +kernel
  rw [h, gtab512_e331]; rfl
lemma gtab512_e333 : gtab512 333 = gridTrigSlow 512 333 := by
  have h : gtab512 333 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 332) := by decide +kernel
  rw [h, gtab512_e332]; rfl
lemma gtab512_e334 : gtab512 334 = gridTrigSlow 512 334 := by
  have h : gtab512 334 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 333) := by decide +kernel
  rw [h, gtab512_e333]; rfl
lemma gtab512_e335 : gtab512 335 = gridTrigSlow 512 335 := by
  have h : gtab512 335 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 334) := by decide +kernel
  rw [h, gtab512_e334]; rfl
lemma gtab512_e336 : gtab512 336 = gridTrigSlow 512 336 := by
  have h : gtab512 336 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 335) := by decide +kernel
  rw [h, gtab512_e335]; rfl
lemma gtab512_e337 : gtab512 337 = gridTrigSlow 512 337 := by
  have h : gtab512 337 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 336) := by decide +kernel
  rw [h, gtab512_e336]; rfl
lemma gtab512_e338 : gtab512 338 = gridTrigSlow 512 338 := by
  have h : gtab512 338 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 337) := by decide +kernel
  rw [h, gtab512_e337]; rfl
lemma gtab512_e339 : gtab512 339 = gridTrigSlow 512 339 := by
  have h : gtab512 339 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 338) := by decide +kernel
  rw [h, gtab512_e338]; rfl
lemma gtab512_e340 : gtab512 340 = gridTrigSlow 512 340 := by
  have h : gtab512 340 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 339) := by decide +kernel
  rw [h, gtab512_e339]; rfl
lemma gtab512_e341 : gtab512 341 = gridTrigSlow 512 341 := by
  have h : gtab512 341 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 340) := by decide +kernel
  rw [h, gtab512_e340]; rfl
lemma gtab512_e342 : gtab512 342 = gridTrigSlow 512 342 := by
  have h : gtab512 342 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 341) := by decide +kernel
  rw [h, gtab512_e341]; rfl
lemma gtab512_e343 : gtab512 343 = gridTrigSlow 512 343 := by
  have h : gtab512 343 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 342) := by decide +kernel
  rw [h, gtab512_e342]; rfl
lemma gtab512_e344 : gtab512 344 = gridTrigSlow 512 344 := by
  have h : gtab512 344 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 343) := by decide +kernel
  rw [h, gtab512_e343]; rfl
lemma gtab512_e345 : gtab512 345 = gridTrigSlow 512 345 := by
  have h : gtab512 345 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 344) := by decide +kernel
  rw [h, gtab512_e344]; rfl
lemma gtab512_e346 : gtab512 346 = gridTrigSlow 512 346 := by
  have h : gtab512 346 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 345) := by decide +kernel
  rw [h, gtab512_e345]; rfl
lemma gtab512_e347 : gtab512 347 = gridTrigSlow 512 347 := by
  have h : gtab512 347 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 346) := by decide +kernel
  rw [h, gtab512_e346]; rfl
lemma gtab512_e348 : gtab512 348 = gridTrigSlow 512 348 := by
  have h : gtab512 348 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 347) := by decide +kernel
  rw [h, gtab512_e347]; rfl
lemma gtab512_e349 : gtab512 349 = gridTrigSlow 512 349 := by
  have h : gtab512 349 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 348) := by decide +kernel
  rw [h, gtab512_e348]; rfl
lemma gtab512_e350 : gtab512 350 = gridTrigSlow 512 350 := by
  have h : gtab512 350 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 349) := by decide +kernel
  rw [h, gtab512_e349]; rfl
lemma gtab512_e351 : gtab512 351 = gridTrigSlow 512 351 := by
  have h : gtab512 351 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 350) := by decide +kernel
  rw [h, gtab512_e350]; rfl
lemma gtab512_e352 : gtab512 352 = gridTrigSlow 512 352 := by
  have h : gtab512 352 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 351) := by decide +kernel
  rw [h, gtab512_e351]; rfl
lemma gtab512_e353 : gtab512 353 = gridTrigSlow 512 353 := by
  have h : gtab512 353 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 352) := by decide +kernel
  rw [h, gtab512_e352]; rfl
lemma gtab512_e354 : gtab512 354 = gridTrigSlow 512 354 := by
  have h : gtab512 354 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 353) := by decide +kernel
  rw [h, gtab512_e353]; rfl
lemma gtab512_e355 : gtab512 355 = gridTrigSlow 512 355 := by
  have h : gtab512 355 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 354) := by decide +kernel
  rw [h, gtab512_e354]; rfl
lemma gtab512_e356 : gtab512 356 = gridTrigSlow 512 356 := by
  have h : gtab512 356 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 355) := by decide +kernel
  rw [h, gtab512_e355]; rfl
lemma gtab512_e357 : gtab512 357 = gridTrigSlow 512 357 := by
  have h : gtab512 357 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 356) := by decide +kernel
  rw [h, gtab512_e356]; rfl
lemma gtab512_e358 : gtab512 358 = gridTrigSlow 512 358 := by
  have h : gtab512 358 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 357) := by decide +kernel
  rw [h, gtab512_e357]; rfl
lemma gtab512_e359 : gtab512 359 = gridTrigSlow 512 359 := by
  have h : gtab512 359 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 358) := by decide +kernel
  rw [h, gtab512_e358]; rfl
lemma gtab512_e360 : gtab512 360 = gridTrigSlow 512 360 := by
  have h : gtab512 360 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 359) := by decide +kernel
  rw [h, gtab512_e359]; rfl
lemma gtab512_e361 : gtab512 361 = gridTrigSlow 512 361 := by
  have h : gtab512 361 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 360) := by decide +kernel
  rw [h, gtab512_e360]; rfl
lemma gtab512_e362 : gtab512 362 = gridTrigSlow 512 362 := by
  have h : gtab512 362 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 361) := by decide +kernel
  rw [h, gtab512_e361]; rfl
lemma gtab512_e363 : gtab512 363 = gridTrigSlow 512 363 := by
  have h : gtab512 363 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 362) := by decide +kernel
  rw [h, gtab512_e362]; rfl
lemma gtab512_e364 : gtab512 364 = gridTrigSlow 512 364 := by
  have h : gtab512 364 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 363) := by decide +kernel
  rw [h, gtab512_e363]; rfl
lemma gtab512_e365 : gtab512 365 = gridTrigSlow 512 365 := by
  have h : gtab512 365 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 364) := by decide +kernel
  rw [h, gtab512_e364]; rfl
lemma gtab512_e366 : gtab512 366 = gridTrigSlow 512 366 := by
  have h : gtab512 366 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 365) := by decide +kernel
  rw [h, gtab512_e365]; rfl
lemma gtab512_e367 : gtab512 367 = gridTrigSlow 512 367 := by
  have h : gtab512 367 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 366) := by decide +kernel
  rw [h, gtab512_e366]; rfl
lemma gtab512_e368 : gtab512 368 = gridTrigSlow 512 368 := by
  have h : gtab512 368 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 367) := by decide +kernel
  rw [h, gtab512_e367]; rfl
lemma gtab512_e369 : gtab512 369 = gridTrigSlow 512 369 := by
  have h : gtab512 369 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 368) := by decide +kernel
  rw [h, gtab512_e368]; rfl
lemma gtab512_e370 : gtab512 370 = gridTrigSlow 512 370 := by
  have h : gtab512 370 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 369) := by decide +kernel
  rw [h, gtab512_e369]; rfl
lemma gtab512_e371 : gtab512 371 = gridTrigSlow 512 371 := by
  have h : gtab512 371 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 370) := by decide +kernel
  rw [h, gtab512_e370]; rfl
lemma gtab512_e372 : gtab512 372 = gridTrigSlow 512 372 := by
  have h : gtab512 372 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 371) := by decide +kernel
  rw [h, gtab512_e371]; rfl
lemma gtab512_e373 : gtab512 373 = gridTrigSlow 512 373 := by
  have h : gtab512 373 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 372) := by decide +kernel
  rw [h, gtab512_e372]; rfl
lemma gtab512_e374 : gtab512 374 = gridTrigSlow 512 374 := by
  have h : gtab512 374 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 373) := by decide +kernel
  rw [h, gtab512_e373]; rfl
lemma gtab512_e375 : gtab512 375 = gridTrigSlow 512 375 := by
  have h : gtab512 375 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 374) := by decide +kernel
  rw [h, gtab512_e374]; rfl
lemma gtab512_e376 : gtab512 376 = gridTrigSlow 512 376 := by
  have h : gtab512 376 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 375) := by decide +kernel
  rw [h, gtab512_e375]; rfl
lemma gtab512_e377 : gtab512 377 = gridTrigSlow 512 377 := by
  have h : gtab512 377 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 376) := by decide +kernel
  rw [h, gtab512_e376]; rfl
lemma gtab512_e378 : gtab512 378 = gridTrigSlow 512 378 := by
  have h : gtab512 378 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 377) := by decide +kernel
  rw [h, gtab512_e377]; rfl
lemma gtab512_e379 : gtab512 379 = gridTrigSlow 512 379 := by
  have h : gtab512 379 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 378) := by decide +kernel
  rw [h, gtab512_e378]; rfl
lemma gtab512_e380 : gtab512 380 = gridTrigSlow 512 380 := by
  have h : gtab512 380 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 379) := by decide +kernel
  rw [h, gtab512_e379]; rfl
lemma gtab512_e381 : gtab512 381 = gridTrigSlow 512 381 := by
  have h : gtab512 381 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 380) := by decide +kernel
  rw [h, gtab512_e380]; rfl
lemma gtab512_e382 : gtab512 382 = gridTrigSlow 512 382 := by
  have h : gtab512 382 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 381) := by decide +kernel
  rw [h, gtab512_e381]; rfl
lemma gtab512_e383 : gtab512 383 = gridTrigSlow 512 383 := by
  have h : gtab512 383 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 382) := by decide +kernel
  rw [h, gtab512_e382]; rfl
lemma gtab512_e384 : gtab512 384 = gridTrigSlow 512 384 := by
  have h : gtab512 384 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 383) := by decide +kernel
  rw [h, gtab512_e383]; rfl
lemma gtab512_e385 : gtab512 385 = gridTrigSlow 512 385 := by
  have h : gtab512 385 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 384) := by decide +kernel
  rw [h, gtab512_e384]; rfl
lemma gtab512_e386 : gtab512 386 = gridTrigSlow 512 386 := by
  have h : gtab512 386 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 385) := by decide +kernel
  rw [h, gtab512_e385]; rfl
lemma gtab512_e387 : gtab512 387 = gridTrigSlow 512 387 := by
  have h : gtab512 387 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 386) := by decide +kernel
  rw [h, gtab512_e386]; rfl
lemma gtab512_e388 : gtab512 388 = gridTrigSlow 512 388 := by
  have h : gtab512 388 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 387) := by decide +kernel
  rw [h, gtab512_e387]; rfl
lemma gtab512_e389 : gtab512 389 = gridTrigSlow 512 389 := by
  have h : gtab512 389 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 388) := by decide +kernel
  rw [h, gtab512_e388]; rfl
lemma gtab512_e390 : gtab512 390 = gridTrigSlow 512 390 := by
  have h : gtab512 390 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 389) := by decide +kernel
  rw [h, gtab512_e389]; rfl
lemma gtab512_e391 : gtab512 391 = gridTrigSlow 512 391 := by
  have h : gtab512 391 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 390) := by decide +kernel
  rw [h, gtab512_e390]; rfl
lemma gtab512_e392 : gtab512 392 = gridTrigSlow 512 392 := by
  have h : gtab512 392 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 391) := by decide +kernel
  rw [h, gtab512_e391]; rfl
lemma gtab512_e393 : gtab512 393 = gridTrigSlow 512 393 := by
  have h : gtab512 393 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 392) := by decide +kernel
  rw [h, gtab512_e392]; rfl
lemma gtab512_e394 : gtab512 394 = gridTrigSlow 512 394 := by
  have h : gtab512 394 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 393) := by decide +kernel
  rw [h, gtab512_e393]; rfl
lemma gtab512_e395 : gtab512 395 = gridTrigSlow 512 395 := by
  have h : gtab512 395 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 394) := by decide +kernel
  rw [h, gtab512_e394]; rfl
lemma gtab512_e396 : gtab512 396 = gridTrigSlow 512 396 := by
  have h : gtab512 396 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 395) := by decide +kernel
  rw [h, gtab512_e395]; rfl
lemma gtab512_e397 : gtab512 397 = gridTrigSlow 512 397 := by
  have h : gtab512 397 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 396) := by decide +kernel
  rw [h, gtab512_e396]; rfl
lemma gtab512_e398 : gtab512 398 = gridTrigSlow 512 398 := by
  have h : gtab512 398 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 397) := by decide +kernel
  rw [h, gtab512_e397]; rfl
lemma gtab512_e399 : gtab512 399 = gridTrigSlow 512 399 := by
  have h : gtab512 399 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 398) := by decide +kernel
  rw [h, gtab512_e398]; rfl
lemma gtab512_e400 : gtab512 400 = gridTrigSlow 512 400 := by
  have h : gtab512 400 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 399) := by decide +kernel
  rw [h, gtab512_e399]; rfl
lemma gtab512_e401 : gtab512 401 = gridTrigSlow 512 401 := by
  have h : gtab512 401 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 400) := by decide +kernel
  rw [h, gtab512_e400]; rfl
lemma gtab512_e402 : gtab512 402 = gridTrigSlow 512 402 := by
  have h : gtab512 402 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 401) := by decide +kernel
  rw [h, gtab512_e401]; rfl
lemma gtab512_e403 : gtab512 403 = gridTrigSlow 512 403 := by
  have h : gtab512 403 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 402) := by decide +kernel
  rw [h, gtab512_e402]; rfl
lemma gtab512_e404 : gtab512 404 = gridTrigSlow 512 404 := by
  have h : gtab512 404 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 403) := by decide +kernel
  rw [h, gtab512_e403]; rfl
lemma gtab512_e405 : gtab512 405 = gridTrigSlow 512 405 := by
  have h : gtab512 405 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 404) := by decide +kernel
  rw [h, gtab512_e404]; rfl
lemma gtab512_e406 : gtab512 406 = gridTrigSlow 512 406 := by
  have h : gtab512 406 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 405) := by decide +kernel
  rw [h, gtab512_e405]; rfl
lemma gtab512_e407 : gtab512 407 = gridTrigSlow 512 407 := by
  have h : gtab512 407 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 406) := by decide +kernel
  rw [h, gtab512_e406]; rfl
lemma gtab512_e408 : gtab512 408 = gridTrigSlow 512 408 := by
  have h : gtab512 408 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 407) := by decide +kernel
  rw [h, gtab512_e407]; rfl
lemma gtab512_e409 : gtab512 409 = gridTrigSlow 512 409 := by
  have h : gtab512 409 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 408) := by decide +kernel
  rw [h, gtab512_e408]; rfl
lemma gtab512_e410 : gtab512 410 = gridTrigSlow 512 410 := by
  have h : gtab512 410 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 409) := by decide +kernel
  rw [h, gtab512_e409]; rfl
lemma gtab512_e411 : gtab512 411 = gridTrigSlow 512 411 := by
  have h : gtab512 411 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 410) := by decide +kernel
  rw [h, gtab512_e410]; rfl
lemma gtab512_e412 : gtab512 412 = gridTrigSlow 512 412 := by
  have h : gtab512 412 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 411) := by decide +kernel
  rw [h, gtab512_e411]; rfl
lemma gtab512_e413 : gtab512 413 = gridTrigSlow 512 413 := by
  have h : gtab512 413 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 412) := by decide +kernel
  rw [h, gtab512_e412]; rfl
lemma gtab512_e414 : gtab512 414 = gridTrigSlow 512 414 := by
  have h : gtab512 414 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 413) := by decide +kernel
  rw [h, gtab512_e413]; rfl
lemma gtab512_e415 : gtab512 415 = gridTrigSlow 512 415 := by
  have h : gtab512 415 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 414) := by decide +kernel
  rw [h, gtab512_e414]; rfl
lemma gtab512_e416 : gtab512 416 = gridTrigSlow 512 416 := by
  have h : gtab512 416 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 415) := by decide +kernel
  rw [h, gtab512_e415]; rfl
lemma gtab512_e417 : gtab512 417 = gridTrigSlow 512 417 := by
  have h : gtab512 417 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 416) := by decide +kernel
  rw [h, gtab512_e416]; rfl
lemma gtab512_e418 : gtab512 418 = gridTrigSlow 512 418 := by
  have h : gtab512 418 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 417) := by decide +kernel
  rw [h, gtab512_e417]; rfl
lemma gtab512_e419 : gtab512 419 = gridTrigSlow 512 419 := by
  have h : gtab512 419 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 418) := by decide +kernel
  rw [h, gtab512_e418]; rfl
lemma gtab512_e420 : gtab512 420 = gridTrigSlow 512 420 := by
  have h : gtab512 420 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 419) := by decide +kernel
  rw [h, gtab512_e419]; rfl
lemma gtab512_e421 : gtab512 421 = gridTrigSlow 512 421 := by
  have h : gtab512 421 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 420) := by decide +kernel
  rw [h, gtab512_e420]; rfl
lemma gtab512_e422 : gtab512 422 = gridTrigSlow 512 422 := by
  have h : gtab512 422 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 421) := by decide +kernel
  rw [h, gtab512_e421]; rfl
lemma gtab512_e423 : gtab512 423 = gridTrigSlow 512 423 := by
  have h : gtab512 423 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 422) := by decide +kernel
  rw [h, gtab512_e422]; rfl
lemma gtab512_e424 : gtab512 424 = gridTrigSlow 512 424 := by
  have h : gtab512 424 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 423) := by decide +kernel
  rw [h, gtab512_e423]; rfl
lemma gtab512_e425 : gtab512 425 = gridTrigSlow 512 425 := by
  have h : gtab512 425 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 424) := by decide +kernel
  rw [h, gtab512_e424]; rfl
lemma gtab512_e426 : gtab512 426 = gridTrigSlow 512 426 := by
  have h : gtab512 426 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 425) := by decide +kernel
  rw [h, gtab512_e425]; rfl
lemma gtab512_e427 : gtab512 427 = gridTrigSlow 512 427 := by
  have h : gtab512 427 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 426) := by decide +kernel
  rw [h, gtab512_e426]; rfl
lemma gtab512_e428 : gtab512 428 = gridTrigSlow 512 428 := by
  have h : gtab512 428 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 427) := by decide +kernel
  rw [h, gtab512_e427]; rfl
lemma gtab512_e429 : gtab512 429 = gridTrigSlow 512 429 := by
  have h : gtab512 429 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 428) := by decide +kernel
  rw [h, gtab512_e428]; rfl
lemma gtab512_e430 : gtab512 430 = gridTrigSlow 512 430 := by
  have h : gtab512 430 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 429) := by decide +kernel
  rw [h, gtab512_e429]; rfl
lemma gtab512_e431 : gtab512 431 = gridTrigSlow 512 431 := by
  have h : gtab512 431 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 430) := by decide +kernel
  rw [h, gtab512_e430]; rfl
lemma gtab512_e432 : gtab512 432 = gridTrigSlow 512 432 := by
  have h : gtab512 432 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 431) := by decide +kernel
  rw [h, gtab512_e431]; rfl
lemma gtab512_e433 : gtab512 433 = gridTrigSlow 512 433 := by
  have h : gtab512 433 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 432) := by decide +kernel
  rw [h, gtab512_e432]; rfl
lemma gtab512_e434 : gtab512 434 = gridTrigSlow 512 434 := by
  have h : gtab512 434 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 433) := by decide +kernel
  rw [h, gtab512_e433]; rfl
lemma gtab512_e435 : gtab512 435 = gridTrigSlow 512 435 := by
  have h : gtab512 435 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 434) := by decide +kernel
  rw [h, gtab512_e434]; rfl
lemma gtab512_e436 : gtab512 436 = gridTrigSlow 512 436 := by
  have h : gtab512 436 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 435) := by decide +kernel
  rw [h, gtab512_e435]; rfl
lemma gtab512_e437 : gtab512 437 = gridTrigSlow 512 437 := by
  have h : gtab512 437 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 436) := by decide +kernel
  rw [h, gtab512_e436]; rfl
lemma gtab512_e438 : gtab512 438 = gridTrigSlow 512 438 := by
  have h : gtab512 438 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 437) := by decide +kernel
  rw [h, gtab512_e437]; rfl
lemma gtab512_e439 : gtab512 439 = gridTrigSlow 512 439 := by
  have h : gtab512 439 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 438) := by decide +kernel
  rw [h, gtab512_e438]; rfl
lemma gtab512_e440 : gtab512 440 = gridTrigSlow 512 440 := by
  have h : gtab512 440 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 439) := by decide +kernel
  rw [h, gtab512_e439]; rfl
lemma gtab512_e441 : gtab512 441 = gridTrigSlow 512 441 := by
  have h : gtab512 441 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 440) := by decide +kernel
  rw [h, gtab512_e440]; rfl
lemma gtab512_e442 : gtab512 442 = gridTrigSlow 512 442 := by
  have h : gtab512 442 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 441) := by decide +kernel
  rw [h, gtab512_e441]; rfl
lemma gtab512_e443 : gtab512 443 = gridTrigSlow 512 443 := by
  have h : gtab512 443 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 442) := by decide +kernel
  rw [h, gtab512_e442]; rfl
lemma gtab512_e444 : gtab512 444 = gridTrigSlow 512 444 := by
  have h : gtab512 444 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 443) := by decide +kernel
  rw [h, gtab512_e443]; rfl
lemma gtab512_e445 : gtab512 445 = gridTrigSlow 512 445 := by
  have h : gtab512 445 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 444) := by decide +kernel
  rw [h, gtab512_e444]; rfl
lemma gtab512_e446 : gtab512 446 = gridTrigSlow 512 446 := by
  have h : gtab512 446 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 445) := by decide +kernel
  rw [h, gtab512_e445]; rfl
lemma gtab512_e447 : gtab512 447 = gridTrigSlow 512 447 := by
  have h : gtab512 447 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 446) := by decide +kernel
  rw [h, gtab512_e446]; rfl
lemma gtab512_e448 : gtab512 448 = gridTrigSlow 512 448 := by
  have h : gtab512 448 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 447) := by decide +kernel
  rw [h, gtab512_e447]; rfl
lemma gtab512_e449 : gtab512 449 = gridTrigSlow 512 449 := by
  have h : gtab512 449 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 448) := by decide +kernel
  rw [h, gtab512_e448]; rfl
lemma gtab512_e450 : gtab512 450 = gridTrigSlow 512 450 := by
  have h : gtab512 450 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 449) := by decide +kernel
  rw [h, gtab512_e449]; rfl
lemma gtab512_e451 : gtab512 451 = gridTrigSlow 512 451 := by
  have h : gtab512 451 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 450) := by decide +kernel
  rw [h, gtab512_e450]; rfl
lemma gtab512_e452 : gtab512 452 = gridTrigSlow 512 452 := by
  have h : gtab512 452 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 451) := by decide +kernel
  rw [h, gtab512_e451]; rfl
lemma gtab512_e453 : gtab512 453 = gridTrigSlow 512 453 := by
  have h : gtab512 453 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 452) := by decide +kernel
  rw [h, gtab512_e452]; rfl
lemma gtab512_e454 : gtab512 454 = gridTrigSlow 512 454 := by
  have h : gtab512 454 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 453) := by decide +kernel
  rw [h, gtab512_e453]; rfl
lemma gtab512_e455 : gtab512 455 = gridTrigSlow 512 455 := by
  have h : gtab512 455 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 454) := by decide +kernel
  rw [h, gtab512_e454]; rfl
lemma gtab512_e456 : gtab512 456 = gridTrigSlow 512 456 := by
  have h : gtab512 456 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 455) := by decide +kernel
  rw [h, gtab512_e455]; rfl
lemma gtab512_e457 : gtab512 457 = gridTrigSlow 512 457 := by
  have h : gtab512 457 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 456) := by decide +kernel
  rw [h, gtab512_e456]; rfl
lemma gtab512_e458 : gtab512 458 = gridTrigSlow 512 458 := by
  have h : gtab512 458 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 457) := by decide +kernel
  rw [h, gtab512_e457]; rfl
lemma gtab512_e459 : gtab512 459 = gridTrigSlow 512 459 := by
  have h : gtab512 459 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 458) := by decide +kernel
  rw [h, gtab512_e458]; rfl
lemma gtab512_e460 : gtab512 460 = gridTrigSlow 512 460 := by
  have h : gtab512 460 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 459) := by decide +kernel
  rw [h, gtab512_e459]; rfl
lemma gtab512_e461 : gtab512 461 = gridTrigSlow 512 461 := by
  have h : gtab512 461 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 460) := by decide +kernel
  rw [h, gtab512_e460]; rfl
lemma gtab512_e462 : gtab512 462 = gridTrigSlow 512 462 := by
  have h : gtab512 462 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 461) := by decide +kernel
  rw [h, gtab512_e461]; rfl
lemma gtab512_e463 : gtab512 463 = gridTrigSlow 512 463 := by
  have h : gtab512 463 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 462) := by decide +kernel
  rw [h, gtab512_e462]; rfl
lemma gtab512_e464 : gtab512 464 = gridTrigSlow 512 464 := by
  have h : gtab512 464 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 463) := by decide +kernel
  rw [h, gtab512_e463]; rfl
lemma gtab512_e465 : gtab512 465 = gridTrigSlow 512 465 := by
  have h : gtab512 465 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 464) := by decide +kernel
  rw [h, gtab512_e464]; rfl
lemma gtab512_e466 : gtab512 466 = gridTrigSlow 512 466 := by
  have h : gtab512 466 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 465) := by decide +kernel
  rw [h, gtab512_e465]; rfl
lemma gtab512_e467 : gtab512 467 = gridTrigSlow 512 467 := by
  have h : gtab512 467 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 466) := by decide +kernel
  rw [h, gtab512_e466]; rfl
lemma gtab512_e468 : gtab512 468 = gridTrigSlow 512 468 := by
  have h : gtab512 468 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 467) := by decide +kernel
  rw [h, gtab512_e467]; rfl
lemma gtab512_e469 : gtab512 469 = gridTrigSlow 512 469 := by
  have h : gtab512 469 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 468) := by decide +kernel
  rw [h, gtab512_e468]; rfl
lemma gtab512_e470 : gtab512 470 = gridTrigSlow 512 470 := by
  have h : gtab512 470 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 469) := by decide +kernel
  rw [h, gtab512_e469]; rfl
lemma gtab512_e471 : gtab512 471 = gridTrigSlow 512 471 := by
  have h : gtab512 471 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 470) := by decide +kernel
  rw [h, gtab512_e470]; rfl
lemma gtab512_e472 : gtab512 472 = gridTrigSlow 512 472 := by
  have h : gtab512 472 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 471) := by decide +kernel
  rw [h, gtab512_e471]; rfl
lemma gtab512_e473 : gtab512 473 = gridTrigSlow 512 473 := by
  have h : gtab512 473 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 472) := by decide +kernel
  rw [h, gtab512_e472]; rfl
lemma gtab512_e474 : gtab512 474 = gridTrigSlow 512 474 := by
  have h : gtab512 474 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 473) := by decide +kernel
  rw [h, gtab512_e473]; rfl
lemma gtab512_e475 : gtab512 475 = gridTrigSlow 512 475 := by
  have h : gtab512 475 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 474) := by decide +kernel
  rw [h, gtab512_e474]; rfl
lemma gtab512_e476 : gtab512 476 = gridTrigSlow 512 476 := by
  have h : gtab512 476 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 475) := by decide +kernel
  rw [h, gtab512_e475]; rfl
lemma gtab512_e477 : gtab512 477 = gridTrigSlow 512 477 := by
  have h : gtab512 477 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 476) := by decide +kernel
  rw [h, gtab512_e476]; rfl
lemma gtab512_e478 : gtab512 478 = gridTrigSlow 512 478 := by
  have h : gtab512 478 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 477) := by decide +kernel
  rw [h, gtab512_e477]; rfl
lemma gtab512_e479 : gtab512 479 = gridTrigSlow 512 479 := by
  have h : gtab512 479 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 478) := by decide +kernel
  rw [h, gtab512_e478]; rfl
lemma gtab512_e480 : gtab512 480 = gridTrigSlow 512 480 := by
  have h : gtab512 480 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 479) := by decide +kernel
  rw [h, gtab512_e479]; rfl
lemma gtab512_e481 : gtab512 481 = gridTrigSlow 512 481 := by
  have h : gtab512 481 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 480) := by decide +kernel
  rw [h, gtab512_e480]; rfl
lemma gtab512_e482 : gtab512 482 = gridTrigSlow 512 482 := by
  have h : gtab512 482 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 481) := by decide +kernel
  rw [h, gtab512_e481]; rfl
lemma gtab512_e483 : gtab512 483 = gridTrigSlow 512 483 := by
  have h : gtab512 483 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 482) := by decide +kernel
  rw [h, gtab512_e482]; rfl
lemma gtab512_e484 : gtab512 484 = gridTrigSlow 512 484 := by
  have h : gtab512 484 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 483) := by decide +kernel
  rw [h, gtab512_e483]; rfl
lemma gtab512_e485 : gtab512 485 = gridTrigSlow 512 485 := by
  have h : gtab512 485 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 484) := by decide +kernel
  rw [h, gtab512_e484]; rfl
lemma gtab512_e486 : gtab512 486 = gridTrigSlow 512 486 := by
  have h : gtab512 486 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 485) := by decide +kernel
  rw [h, gtab512_e485]; rfl
lemma gtab512_e487 : gtab512 487 = gridTrigSlow 512 487 := by
  have h : gtab512 487 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 486) := by decide +kernel
  rw [h, gtab512_e486]; rfl
lemma gtab512_e488 : gtab512 488 = gridTrigSlow 512 488 := by
  have h : gtab512 488 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 487) := by decide +kernel
  rw [h, gtab512_e487]; rfl
lemma gtab512_e489 : gtab512 489 = gridTrigSlow 512 489 := by
  have h : gtab512 489 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 488) := by decide +kernel
  rw [h, gtab512_e488]; rfl
lemma gtab512_e490 : gtab512 490 = gridTrigSlow 512 490 := by
  have h : gtab512 490 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 489) := by decide +kernel
  rw [h, gtab512_e489]; rfl
lemma gtab512_e491 : gtab512 491 = gridTrigSlow 512 491 := by
  have h : gtab512 491 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 490) := by decide +kernel
  rw [h, gtab512_e490]; rfl
lemma gtab512_e492 : gtab512 492 = gridTrigSlow 512 492 := by
  have h : gtab512 492 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 491) := by decide +kernel
  rw [h, gtab512_e491]; rfl
lemma gtab512_e493 : gtab512 493 = gridTrigSlow 512 493 := by
  have h : gtab512 493 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 492) := by decide +kernel
  rw [h, gtab512_e492]; rfl
lemma gtab512_e494 : gtab512 494 = gridTrigSlow 512 494 := by
  have h : gtab512 494 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 493) := by decide +kernel
  rw [h, gtab512_e493]; rfl
lemma gtab512_e495 : gtab512 495 = gridTrigSlow 512 495 := by
  have h : gtab512 495 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 494) := by decide +kernel
  rw [h, gtab512_e494]; rfl
lemma gtab512_e496 : gtab512 496 = gridTrigSlow 512 496 := by
  have h : gtab512 496 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 495) := by decide +kernel
  rw [h, gtab512_e495]; rfl
lemma gtab512_e497 : gtab512 497 = gridTrigSlow 512 497 := by
  have h : gtab512 497 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 496) := by decide +kernel
  rw [h, gtab512_e496]; rfl
lemma gtab512_e498 : gtab512 498 = gridTrigSlow 512 498 := by
  have h : gtab512 498 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 497) := by decide +kernel
  rw [h, gtab512_e497]; rfl
lemma gtab512_e499 : gtab512 499 = gridTrigSlow 512 499 := by
  have h : gtab512 499 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 498) := by decide +kernel
  rw [h, gtab512_e498]; rfl
lemma gtab512_e500 : gtab512 500 = gridTrigSlow 512 500 := by
  have h : gtab512 500 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 499) := by decide +kernel
  rw [h, gtab512_e499]; rfl
lemma gtab512_e501 : gtab512 501 = gridTrigSlow 512 501 := by
  have h : gtab512 501 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 500) := by decide +kernel
  rw [h, gtab512_e500]; rfl
lemma gtab512_e502 : gtab512 502 = gridTrigSlow 512 502 := by
  have h : gtab512 502 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 501) := by decide +kernel
  rw [h, gtab512_e501]; rfl
lemma gtab512_e503 : gtab512 503 = gridTrigSlow 512 503 := by
  have h : gtab512 503 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 502) := by decide +kernel
  rw [h, gtab512_e502]; rfl
lemma gtab512_e504 : gtab512 504 = gridTrigSlow 512 504 := by
  have h : gtab512 504 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 503) := by decide +kernel
  rw [h, gtab512_e503]; rfl
lemma gtab512_e505 : gtab512 505 = gridTrigSlow 512 505 := by
  have h : gtab512 505 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 504) := by decide +kernel
  rw [h, gtab512_e504]; rfl
lemma gtab512_e506 : gtab512 506 = gridTrigSlow 512 506 := by
  have h : gtab512 506 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 505) := by decide +kernel
  rw [h, gtab512_e505]; rfl
lemma gtab512_e507 : gtab512 507 = gridTrigSlow 512 507 := by
  have h : gtab512 507 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 506) := by decide +kernel
  rw [h, gtab512_e506]; rfl
lemma gtab512_e508 : gtab512 508 = gridTrigSlow 512 508 := by
  have h : gtab512 508 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 507) := by decide +kernel
  rw [h, gtab512_e507]; rfl
lemma gtab512_e509 : gtab512 509 = gridTrigSlow 512 509 := by
  have h : gtab512 509 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 508) := by decide +kernel
  rw [h, gtab512_e508]; rfl
lemma gtab512_e510 : gtab512 510 = gridTrigSlow 512 510 := by
  have h : gtab512 510 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 509) := by decide +kernel
  rw [h, gtab512_e509]; rfl
lemma gtab512_e511 : gtab512 511 = gridTrigSlow 512 511 := by
  have h : gtab512 511 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 510) := by decide +kernel
  rw [h, gtab512_e510]; rfl
lemma gtab512_e512 : gtab512 512 = gridTrigSlow 512 512 := by
  have h : gtab512 512 = trigStep (sinHBox 512) (cosHBox 512) (gtab512 511) := by decide +kernel
  rw [h, gtab512_e511]; rfl
lemma gtab512_eq : ∀ j, j < 513 → gtab512 j = gridTrigSlow 512 j
  | 0, _ => gtab512_e0
  | 1, _ => gtab512_e1
  | 2, _ => gtab512_e2
  | 3, _ => gtab512_e3
  | 4, _ => gtab512_e4
  | 5, _ => gtab512_e5
  | 6, _ => gtab512_e6
  | 7, _ => gtab512_e7
  | 8, _ => gtab512_e8
  | 9, _ => gtab512_e9
  | 10, _ => gtab512_e10
  | 11, _ => gtab512_e11
  | 12, _ => gtab512_e12
  | 13, _ => gtab512_e13
  | 14, _ => gtab512_e14
  | 15, _ => gtab512_e15
  | 16, _ => gtab512_e16
  | 17, _ => gtab512_e17
  | 18, _ => gtab512_e18
  | 19, _ => gtab512_e19
  | 20, _ => gtab512_e20
  | 21, _ => gtab512_e21
  | 22, _ => gtab512_e22
  | 23, _ => gtab512_e23
  | 24, _ => gtab512_e24
  | 25, _ => gtab512_e25
  | 26, _ => gtab512_e26
  | 27, _ => gtab512_e27
  | 28, _ => gtab512_e28
  | 29, _ => gtab512_e29
  | 30, _ => gtab512_e30
  | 31, _ => gtab512_e31
  | 32, _ => gtab512_e32
  | 33, _ => gtab512_e33
  | 34, _ => gtab512_e34
  | 35, _ => gtab512_e35
  | 36, _ => gtab512_e36
  | 37, _ => gtab512_e37
  | 38, _ => gtab512_e38
  | 39, _ => gtab512_e39
  | 40, _ => gtab512_e40
  | 41, _ => gtab512_e41
  | 42, _ => gtab512_e42
  | 43, _ => gtab512_e43
  | 44, _ => gtab512_e44
  | 45, _ => gtab512_e45
  | 46, _ => gtab512_e46
  | 47, _ => gtab512_e47
  | 48, _ => gtab512_e48
  | 49, _ => gtab512_e49
  | 50, _ => gtab512_e50
  | 51, _ => gtab512_e51
  | 52, _ => gtab512_e52
  | 53, _ => gtab512_e53
  | 54, _ => gtab512_e54
  | 55, _ => gtab512_e55
  | 56, _ => gtab512_e56
  | 57, _ => gtab512_e57
  | 58, _ => gtab512_e58
  | 59, _ => gtab512_e59
  | 60, _ => gtab512_e60
  | 61, _ => gtab512_e61
  | 62, _ => gtab512_e62
  | 63, _ => gtab512_e63
  | 64, _ => gtab512_e64
  | 65, _ => gtab512_e65
  | 66, _ => gtab512_e66
  | 67, _ => gtab512_e67
  | 68, _ => gtab512_e68
  | 69, _ => gtab512_e69
  | 70, _ => gtab512_e70
  | 71, _ => gtab512_e71
  | 72, _ => gtab512_e72
  | 73, _ => gtab512_e73
  | 74, _ => gtab512_e74
  | 75, _ => gtab512_e75
  | 76, _ => gtab512_e76
  | 77, _ => gtab512_e77
  | 78, _ => gtab512_e78
  | 79, _ => gtab512_e79
  | 80, _ => gtab512_e80
  | 81, _ => gtab512_e81
  | 82, _ => gtab512_e82
  | 83, _ => gtab512_e83
  | 84, _ => gtab512_e84
  | 85, _ => gtab512_e85
  | 86, _ => gtab512_e86
  | 87, _ => gtab512_e87
  | 88, _ => gtab512_e88
  | 89, _ => gtab512_e89
  | 90, _ => gtab512_e90
  | 91, _ => gtab512_e91
  | 92, _ => gtab512_e92
  | 93, _ => gtab512_e93
  | 94, _ => gtab512_e94
  | 95, _ => gtab512_e95
  | 96, _ => gtab512_e96
  | 97, _ => gtab512_e97
  | 98, _ => gtab512_e98
  | 99, _ => gtab512_e99
  | 100, _ => gtab512_e100
  | 101, _ => gtab512_e101
  | 102, _ => gtab512_e102
  | 103, _ => gtab512_e103
  | 104, _ => gtab512_e104
  | 105, _ => gtab512_e105
  | 106, _ => gtab512_e106
  | 107, _ => gtab512_e107
  | 108, _ => gtab512_e108
  | 109, _ => gtab512_e109
  | 110, _ => gtab512_e110
  | 111, _ => gtab512_e111
  | 112, _ => gtab512_e112
  | 113, _ => gtab512_e113
  | 114, _ => gtab512_e114
  | 115, _ => gtab512_e115
  | 116, _ => gtab512_e116
  | 117, _ => gtab512_e117
  | 118, _ => gtab512_e118
  | 119, _ => gtab512_e119
  | 120, _ => gtab512_e120
  | 121, _ => gtab512_e121
  | 122, _ => gtab512_e122
  | 123, _ => gtab512_e123
  | 124, _ => gtab512_e124
  | 125, _ => gtab512_e125
  | 126, _ => gtab512_e126
  | 127, _ => gtab512_e127
  | 128, _ => gtab512_e128
  | 129, _ => gtab512_e129
  | 130, _ => gtab512_e130
  | 131, _ => gtab512_e131
  | 132, _ => gtab512_e132
  | 133, _ => gtab512_e133
  | 134, _ => gtab512_e134
  | 135, _ => gtab512_e135
  | 136, _ => gtab512_e136
  | 137, _ => gtab512_e137
  | 138, _ => gtab512_e138
  | 139, _ => gtab512_e139
  | 140, _ => gtab512_e140
  | 141, _ => gtab512_e141
  | 142, _ => gtab512_e142
  | 143, _ => gtab512_e143
  | 144, _ => gtab512_e144
  | 145, _ => gtab512_e145
  | 146, _ => gtab512_e146
  | 147, _ => gtab512_e147
  | 148, _ => gtab512_e148
  | 149, _ => gtab512_e149
  | 150, _ => gtab512_e150
  | 151, _ => gtab512_e151
  | 152, _ => gtab512_e152
  | 153, _ => gtab512_e153
  | 154, _ => gtab512_e154
  | 155, _ => gtab512_e155
  | 156, _ => gtab512_e156
  | 157, _ => gtab512_e157
  | 158, _ => gtab512_e158
  | 159, _ => gtab512_e159
  | 160, _ => gtab512_e160
  | 161, _ => gtab512_e161
  | 162, _ => gtab512_e162
  | 163, _ => gtab512_e163
  | 164, _ => gtab512_e164
  | 165, _ => gtab512_e165
  | 166, _ => gtab512_e166
  | 167, _ => gtab512_e167
  | 168, _ => gtab512_e168
  | 169, _ => gtab512_e169
  | 170, _ => gtab512_e170
  | 171, _ => gtab512_e171
  | 172, _ => gtab512_e172
  | 173, _ => gtab512_e173
  | 174, _ => gtab512_e174
  | 175, _ => gtab512_e175
  | 176, _ => gtab512_e176
  | 177, _ => gtab512_e177
  | 178, _ => gtab512_e178
  | 179, _ => gtab512_e179
  | 180, _ => gtab512_e180
  | 181, _ => gtab512_e181
  | 182, _ => gtab512_e182
  | 183, _ => gtab512_e183
  | 184, _ => gtab512_e184
  | 185, _ => gtab512_e185
  | 186, _ => gtab512_e186
  | 187, _ => gtab512_e187
  | 188, _ => gtab512_e188
  | 189, _ => gtab512_e189
  | 190, _ => gtab512_e190
  | 191, _ => gtab512_e191
  | 192, _ => gtab512_e192
  | 193, _ => gtab512_e193
  | 194, _ => gtab512_e194
  | 195, _ => gtab512_e195
  | 196, _ => gtab512_e196
  | 197, _ => gtab512_e197
  | 198, _ => gtab512_e198
  | 199, _ => gtab512_e199
  | 200, _ => gtab512_e200
  | 201, _ => gtab512_e201
  | 202, _ => gtab512_e202
  | 203, _ => gtab512_e203
  | 204, _ => gtab512_e204
  | 205, _ => gtab512_e205
  | 206, _ => gtab512_e206
  | 207, _ => gtab512_e207
  | 208, _ => gtab512_e208
  | 209, _ => gtab512_e209
  | 210, _ => gtab512_e210
  | 211, _ => gtab512_e211
  | 212, _ => gtab512_e212
  | 213, _ => gtab512_e213
  | 214, _ => gtab512_e214
  | 215, _ => gtab512_e215
  | 216, _ => gtab512_e216
  | 217, _ => gtab512_e217
  | 218, _ => gtab512_e218
  | 219, _ => gtab512_e219
  | 220, _ => gtab512_e220
  | 221, _ => gtab512_e221
  | 222, _ => gtab512_e222
  | 223, _ => gtab512_e223
  | 224, _ => gtab512_e224
  | 225, _ => gtab512_e225
  | 226, _ => gtab512_e226
  | 227, _ => gtab512_e227
  | 228, _ => gtab512_e228
  | 229, _ => gtab512_e229
  | 230, _ => gtab512_e230
  | 231, _ => gtab512_e231
  | 232, _ => gtab512_e232
  | 233, _ => gtab512_e233
  | 234, _ => gtab512_e234
  | 235, _ => gtab512_e235
  | 236, _ => gtab512_e236
  | 237, _ => gtab512_e237
  | 238, _ => gtab512_e238
  | 239, _ => gtab512_e239
  | 240, _ => gtab512_e240
  | 241, _ => gtab512_e241
  | 242, _ => gtab512_e242
  | 243, _ => gtab512_e243
  | 244, _ => gtab512_e244
  | 245, _ => gtab512_e245
  | 246, _ => gtab512_e246
  | 247, _ => gtab512_e247
  | 248, _ => gtab512_e248
  | 249, _ => gtab512_e249
  | 250, _ => gtab512_e250
  | 251, _ => gtab512_e251
  | 252, _ => gtab512_e252
  | 253, _ => gtab512_e253
  | 254, _ => gtab512_e254
  | 255, _ => gtab512_e255
  | 256, _ => gtab512_e256
  | 257, _ => gtab512_e257
  | 258, _ => gtab512_e258
  | 259, _ => gtab512_e259
  | 260, _ => gtab512_e260
  | 261, _ => gtab512_e261
  | 262, _ => gtab512_e262
  | 263, _ => gtab512_e263
  | 264, _ => gtab512_e264
  | 265, _ => gtab512_e265
  | 266, _ => gtab512_e266
  | 267, _ => gtab512_e267
  | 268, _ => gtab512_e268
  | 269, _ => gtab512_e269
  | 270, _ => gtab512_e270
  | 271, _ => gtab512_e271
  | 272, _ => gtab512_e272
  | 273, _ => gtab512_e273
  | 274, _ => gtab512_e274
  | 275, _ => gtab512_e275
  | 276, _ => gtab512_e276
  | 277, _ => gtab512_e277
  | 278, _ => gtab512_e278
  | 279, _ => gtab512_e279
  | 280, _ => gtab512_e280
  | 281, _ => gtab512_e281
  | 282, _ => gtab512_e282
  | 283, _ => gtab512_e283
  | 284, _ => gtab512_e284
  | 285, _ => gtab512_e285
  | 286, _ => gtab512_e286
  | 287, _ => gtab512_e287
  | 288, _ => gtab512_e288
  | 289, _ => gtab512_e289
  | 290, _ => gtab512_e290
  | 291, _ => gtab512_e291
  | 292, _ => gtab512_e292
  | 293, _ => gtab512_e293
  | 294, _ => gtab512_e294
  | 295, _ => gtab512_e295
  | 296, _ => gtab512_e296
  | 297, _ => gtab512_e297
  | 298, _ => gtab512_e298
  | 299, _ => gtab512_e299
  | 300, _ => gtab512_e300
  | 301, _ => gtab512_e301
  | 302, _ => gtab512_e302
  | 303, _ => gtab512_e303
  | 304, _ => gtab512_e304
  | 305, _ => gtab512_e305
  | 306, _ => gtab512_e306
  | 307, _ => gtab512_e307
  | 308, _ => gtab512_e308
  | 309, _ => gtab512_e309
  | 310, _ => gtab512_e310
  | 311, _ => gtab512_e311
  | 312, _ => gtab512_e312
  | 313, _ => gtab512_e313
  | 314, _ => gtab512_e314
  | 315, _ => gtab512_e315
  | 316, _ => gtab512_e316
  | 317, _ => gtab512_e317
  | 318, _ => gtab512_e318
  | 319, _ => gtab512_e319
  | 320, _ => gtab512_e320
  | 321, _ => gtab512_e321
  | 322, _ => gtab512_e322
  | 323, _ => gtab512_e323
  | 324, _ => gtab512_e324
  | 325, _ => gtab512_e325
  | 326, _ => gtab512_e326
  | 327, _ => gtab512_e327
  | 328, _ => gtab512_e328
  | 329, _ => gtab512_e329
  | 330, _ => gtab512_e330
  | 331, _ => gtab512_e331
  | 332, _ => gtab512_e332
  | 333, _ => gtab512_e333
  | 334, _ => gtab512_e334
  | 335, _ => gtab512_e335
  | 336, _ => gtab512_e336
  | 337, _ => gtab512_e337
  | 338, _ => gtab512_e338
  | 339, _ => gtab512_e339
  | 340, _ => gtab512_e340
  | 341, _ => gtab512_e341
  | 342, _ => gtab512_e342
  | 343, _ => gtab512_e343
  | 344, _ => gtab512_e344
  | 345, _ => gtab512_e345
  | 346, _ => gtab512_e346
  | 347, _ => gtab512_e347
  | 348, _ => gtab512_e348
  | 349, _ => gtab512_e349
  | 350, _ => gtab512_e350
  | 351, _ => gtab512_e351
  | 352, _ => gtab512_e352
  | 353, _ => gtab512_e353
  | 354, _ => gtab512_e354
  | 355, _ => gtab512_e355
  | 356, _ => gtab512_e356
  | 357, _ => gtab512_e357
  | 358, _ => gtab512_e358
  | 359, _ => gtab512_e359
  | 360, _ => gtab512_e360
  | 361, _ => gtab512_e361
  | 362, _ => gtab512_e362
  | 363, _ => gtab512_e363
  | 364, _ => gtab512_e364
  | 365, _ => gtab512_e365
  | 366, _ => gtab512_e366
  | 367, _ => gtab512_e367
  | 368, _ => gtab512_e368
  | 369, _ => gtab512_e369
  | 370, _ => gtab512_e370
  | 371, _ => gtab512_e371
  | 372, _ => gtab512_e372
  | 373, _ => gtab512_e373
  | 374, _ => gtab512_e374
  | 375, _ => gtab512_e375
  | 376, _ => gtab512_e376
  | 377, _ => gtab512_e377
  | 378, _ => gtab512_e378
  | 379, _ => gtab512_e379
  | 380, _ => gtab512_e380
  | 381, _ => gtab512_e381
  | 382, _ => gtab512_e382
  | 383, _ => gtab512_e383
  | 384, _ => gtab512_e384
  | 385, _ => gtab512_e385
  | 386, _ => gtab512_e386
  | 387, _ => gtab512_e387
  | 388, _ => gtab512_e388
  | 389, _ => gtab512_e389
  | 390, _ => gtab512_e390
  | 391, _ => gtab512_e391
  | 392, _ => gtab512_e392
  | 393, _ => gtab512_e393
  | 394, _ => gtab512_e394
  | 395, _ => gtab512_e395
  | 396, _ => gtab512_e396
  | 397, _ => gtab512_e397
  | 398, _ => gtab512_e398
  | 399, _ => gtab512_e399
  | 400, _ => gtab512_e400
  | 401, _ => gtab512_e401
  | 402, _ => gtab512_e402
  | 403, _ => gtab512_e403
  | 404, _ => gtab512_e404
  | 405, _ => gtab512_e405
  | 406, _ => gtab512_e406
  | 407, _ => gtab512_e407
  | 408, _ => gtab512_e408
  | 409, _ => gtab512_e409
  | 410, _ => gtab512_e410
  | 411, _ => gtab512_e411
  | 412, _ => gtab512_e412
  | 413, _ => gtab512_e413
  | 414, _ => gtab512_e414
  | 415, _ => gtab512_e415
  | 416, _ => gtab512_e416
  | 417, _ => gtab512_e417
  | 418, _ => gtab512_e418
  | 419, _ => gtab512_e419
  | 420, _ => gtab512_e420
  | 421, _ => gtab512_e421
  | 422, _ => gtab512_e422
  | 423, _ => gtab512_e423
  | 424, _ => gtab512_e424
  | 425, _ => gtab512_e425
  | 426, _ => gtab512_e426
  | 427, _ => gtab512_e427
  | 428, _ => gtab512_e428
  | 429, _ => gtab512_e429
  | 430, _ => gtab512_e430
  | 431, _ => gtab512_e431
  | 432, _ => gtab512_e432
  | 433, _ => gtab512_e433
  | 434, _ => gtab512_e434
  | 435, _ => gtab512_e435
  | 436, _ => gtab512_e436
  | 437, _ => gtab512_e437
  | 438, _ => gtab512_e438
  | 439, _ => gtab512_e439
  | 440, _ => gtab512_e440
  | 441, _ => gtab512_e441
  | 442, _ => gtab512_e442
  | 443, _ => gtab512_e443
  | 444, _ => gtab512_e444
  | 445, _ => gtab512_e445
  | 446, _ => gtab512_e446
  | 447, _ => gtab512_e447
  | 448, _ => gtab512_e448
  | 449, _ => gtab512_e449
  | 450, _ => gtab512_e450
  | 451, _ => gtab512_e451
  | 452, _ => gtab512_e452
  | 453, _ => gtab512_e453
  | 454, _ => gtab512_e454
  | 455, _ => gtab512_e455
  | 456, _ => gtab512_e456
  | 457, _ => gtab512_e457
  | 458, _ => gtab512_e458
  | 459, _ => gtab512_e459
  | 460, _ => gtab512_e460
  | 461, _ => gtab512_e461
  | 462, _ => gtab512_e462
  | 463, _ => gtab512_e463
  | 464, _ => gtab512_e464
  | 465, _ => gtab512_e465
  | 466, _ => gtab512_e466
  | 467, _ => gtab512_e467
  | 468, _ => gtab512_e468
  | 469, _ => gtab512_e469
  | 470, _ => gtab512_e470
  | 471, _ => gtab512_e471
  | 472, _ => gtab512_e472
  | 473, _ => gtab512_e473
  | 474, _ => gtab512_e474
  | 475, _ => gtab512_e475
  | 476, _ => gtab512_e476
  | 477, _ => gtab512_e477
  | 478, _ => gtab512_e478
  | 479, _ => gtab512_e479
  | 480, _ => gtab512_e480
  | 481, _ => gtab512_e481
  | 482, _ => gtab512_e482
  | 483, _ => gtab512_e483
  | 484, _ => gtab512_e484
  | 485, _ => gtab512_e485
  | 486, _ => gtab512_e486
  | 487, _ => gtab512_e487
  | 488, _ => gtab512_e488
  | 489, _ => gtab512_e489
  | 490, _ => gtab512_e490
  | 491, _ => gtab512_e491
  | 492, _ => gtab512_e492
  | 493, _ => gtab512_e493
  | 494, _ => gtab512_e494
  | 495, _ => gtab512_e495
  | 496, _ => gtab512_e496
  | 497, _ => gtab512_e497
  | 498, _ => gtab512_e498
  | 499, _ => gtab512_e499
  | 500, _ => gtab512_e500
  | 501, _ => gtab512_e501
  | 502, _ => gtab512_e502
  | 503, _ => gtab512_e503
  | 504, _ => gtab512_e504
  | 505, _ => gtab512_e505
  | 506, _ => gtab512_e506
  | 507, _ => gtab512_e507
  | 508, _ => gtab512_e508
  | 509, _ => gtab512_e509
  | 510, _ => gtab512_e510
  | 511, _ => gtab512_e511
  | 512, _ => gtab512_e512
  | k + 513, h => absurd h (by omega)

def gridTrig (N j : Nat) : QBox × QBox :=
  if N = 128 then (if j < 129 then gtab128 j else gridTrigSlow N j)
  else if N = 192 then (if j < 193 then gtab192 j else gridTrigSlow N j)
  else if N = 512 then (if j < 513 then gtab512 j else gridTrigSlow N j)
  else gridTrigSlow N j

lemma gridTrig_eq_slow (N j : Nat) : gridTrig N j = gridTrigSlow N j := by
  unfold gridTrig
  by_cases h128 : N = 128
  · subst h128
    by_cases hj : j < 129
    · rw [if_pos rfl, if_pos hj]; exact gtab128_eq j hj
    · rw [if_pos rfl, if_neg hj]
  · rw [if_neg h128]
    by_cases h192 : N = 192
    · subst h192
      by_cases hj : j < 193
      · rw [if_pos rfl, if_pos hj]; exact gtab192_eq j hj
      · rw [if_pos rfl, if_neg hj]
    · rw [if_neg h192]
      by_cases h512 : N = 512
      · subst h512
        by_cases hj : j < 513
        · rw [if_pos rfl, if_pos hj]; exact gtab512_eq j hj
        · rw [if_pos rfl, if_neg hj]
      · rw [if_neg h512]

lemma gridTrig_sound {N : Nat} (hN : 2 ≤ N) (j : Nat) :
    Sound (gridTrig N j).1 (Real.sin (Real.pi * (j : ℝ) / (2 * (N : ℝ)))) ∧
    Sound (gridTrig N j).2 (Real.cos (Real.pi * (j : ℝ) / (2 * (N : ℝ)))) := by
  rw [gridTrig_eq_slow]
  have hsh : Sound ((sinBaseBox N).1, (sinBaseUpperBox N).2)
      (Real.sin (Real.pi / (2 * (N : ℝ)))) := sinIntervalBox_sound hN
  have hch : Sound ((cosBaseBox N).1, (cosBaseUpperBox N).2)
      (Real.cos (Real.pi / (2 * (N : ℝ)))) := cosIntervalBox_sound hN
  have h := trigAt_sound (h0 := Real.pi / (2 * (N : ℝ))) hsh hch j
  have heq : (j : ℝ) * (Real.pi / (2 * (N : ℝ))) =
      Real.pi * (j : ℝ) / (2 * (N : ℝ)) := by
    field_simp [show (2 * (N : ℝ)) ≠ 0 by positivity]
  simpa [gridTrigSlow, sinHBox, cosHBox, heq] using h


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

lemma sum_range_chunks (g : Nat → Int) : ∀ n : Nat,
    (∑ j ∈ Finset.range (64 * n), g j) =
      ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range 64, g (64 * i + j))
  | 0 => by simp
  | n + 1 => by
      have h1 : (∑ j ∈ Finset.range (64 * (n+1)), g j) =
          (∑ j ∈ Finset.range (64*n), g j) + ∑ j ∈ Finset.range 64, g (64*n + j) := by
        rw [Nat.mul_succ, Finset.sum_range_add]
      have h2 := Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, g (64 * i + j))) n
      rw [h1, sum_range_chunks g n]
      exact h2.symm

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
