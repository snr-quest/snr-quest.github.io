import IntervalJCos
import IntervalPoly
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

/-! ### Point boxes for `fHalf` and `f3Half` -/

def invSqrtBox (qb : QBox) : QBox :=
  boxInvPos (boxSqrtPos qb)

lemma invSqrtBox_sound {qb : QBox} {Q : ℝ} (h : Sound qb Q) (hp : 0 < qb.1) :
    Sound (invSqrtBox qb) (fHalf Q) := by
  have hsq := boxSqrtPos_sound h hp
  have hposlo : 0 < (boxSqrtPos qb).1 := boxSqrtPos_lo_pos hp
  have hinv := boxInvPos_sound hsq hposlo
  simpa [invSqrtBox, fHalf] using hinv

def inv3SqrtBox (qb : QBox) : QBox :=
  boxMul (invSqrtBox qb) (boxInvPos qb)

lemma inv3SqrtBox_sound {qb : QBox} {Q : ℝ} (h : Sound qb Q) (hp : 0 < qb.1) :
    Sound (inv3SqrtBox qb) (f3Half Q) := by
  have hQpos : 0 < Q := by
    have h1 : 0 < qval qb.1 := by
      unfold qval; exact div_pos (by exact_mod_cast hp) RSCALE_pos
    exact lt_of_lt_of_le h1 h.1
  have hsne : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
  have h1 := invSqrtBox_sound h hp
  have h2 := boxInvPos_sound h hp
  have hm := boxMul_sound h1 h2
  have heq : fHalf Q * Q⁻¹ = f3Half Q := by
    unfold fHalf f3Half
    field_simp [hsne, hQpos.ne']
  simpa [inv3SqrtBox, heq] using hm

/-! ### Elementary two-sided affine bounds for `fHalf` on a positive interval -/

/-- The upper line through `ql` with slope equal to the derivative of `fHalf`
at the right endpoint `qh`.  For the convex decreasing function
`fHalf q = q^{-1/2}`, the secant slope lies between the endpoint derivatives,
so this line dominates `fHalf` on `[ql,qh]`. -/
lemma fHalf_le_line_at_qh {ql qh q : ℝ} (hql : 0 < ql) (hqlq : ql ≤ q)
    (hqqh : q ≤ qh) :
    fHalf q ≤ fHalf ql + (-((1 / 2 : ℝ) * f3Half qh)) * (q - ql) := by
  have hq0 : 0 < q := lt_of_lt_of_le hql hqlq
  have hqh0 : 0 < qh := lt_of_lt_of_le hq0 hqqh
  set u : ℝ := Real.sqrt q with hu
  set ul : ℝ := Real.sqrt ql with hul
  set uh : ℝ := Real.sqrt qh with huh
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hq0
  have hul_pos : 0 < ul := Real.sqrt_pos.mpr hql
  have huh_pos : 0 < uh := Real.sqrt_pos.mpr hqh0
  have hu_le : u ≤ uh := Real.sqrt_le_sqrt hqqh
  have hul_le : ul ≤ u := Real.sqrt_le_sqrt hqlq
  have hul_uh : ul ≤ uh := le_trans hul_le hu_le
  have hu2 : u ^ 2 = q := Real.sq_sqrt hq0.le
  have hul2 : ul ^ 2 = ql := Real.sq_sqrt hql.le
  have huh2 : uh ^ 2 = qh := Real.sq_sqrt hqh0.le
  have hkey : u * ul * (u + ul) ≤ 2 * uh ^ 3 := by
    have h1 : u * ul ≤ uh * uh := by
      exact mul_le_mul hu_le hul_uh (le_of_lt hul_pos) (le_of_lt huh_pos)
    have h2 : u + ul ≤ uh + uh := add_le_add hu_le hul_uh
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith [h3]
  have hposprod : 0 < u * ul := mul_pos hu_pos hul_pos
  have hpossum : 0 < u + ul := by positivity
  -- divide the key inequality
  have hdiv : (u + ul) / (2 * uh ^ 3) ≤ 1 / (u * ul) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * uh ^ 3) hposprod]
    nlinarith [hkey]
  have hqdiff : q - ql = (u - ul) * (u + ul) := by
    rw [← hu2, ← hul2]; ring
  have hstep : fHalf q - fHalf ql ≤ (-((1 / 2 : ℝ) * f3Half qh)) * (q - ql) := by
    have hfq : fHalf q = 1 / u := by unfold fHalf; rw [← hu]
    have hfl : fHalf ql = 1 / ul := by unfold fHalf; rw [← hul]
    have hfh : f3Half qh = 1 / (qh * uh) := by unfold f3Half; rw [← huh]
    rw [hfq, hfl, hfh, hqdiff]
    have hdiff : 1 / u - 1 / ul = (ul - u) * (u * ul)⁻¹ := by
      field_simp [hu_pos.ne', hul_pos.ne']
    rw [hdiff]
    have hcoef : (-((1 / 2 : ℝ) * (1 / (qh * uh)))) * ((u - ul) * (u + ul)) =
        (ul - u) * ((u + ul) / (2 * uh ^ 3)) := by
      rw [← huh2]
      field_simp [hu_pos.ne', hul_pos.ne', huh_pos.ne']
      ring
    rw [hcoef]
    have hsub : ul - u ≤ 0 := by linarith
    have hmul := mul_le_mul_of_nonpos_left hdiv hsub
    simpa [neg_div] using hmul
  linarith

/-! ### Affine bounds for `fHalf` composed with a positive linear function -/

/-- Given boxes for the intercept `q0`, slope `v ≥ 0` and a `y`-cell with
endpoints `yb.1 ≤ yb.2`, produce affine coefficient boxes
`(a_lo, b_lo, a_up, b_up)` such that on the cell
`a_lo + b_lo * y ≤ fHalf (q0 + v*y) ≤ a_up + b_up * y`. -/
def offSqrtBounds (q0 vb yb : QBox) : QBox × QBox × QBox × QBox :=
  let yloP := boxPoint yb.1
  let yhiP := boxPoint yb.2
  let qlo := qTightBox (boxAdd q0 (boxMul vb yloP))
  let qhi := qTightBox (boxAdd q0 (boxMul vb yhiP))
  let flo := invSqrtBox qlo
  let f3lo := inv3SqrtBox qlo
  let f3hi := inv3SqrtBox qhi
  let bLo := boxNeg (boxMul (boxMul (ratBox 1 2) f3lo) vb)
  let aLo := boxSub flo (boxMul bLo yloP)
  let bUp := boxNeg (boxMul (boxMul (ratBox 1 2) f3hi) vb)
  let aUp := boxSub flo (boxMul bUp yloP)
  (aLo, bLo, aUp, bUp)

lemma offSqrtBounds_sound {q0 v : ℝ} {q0B vb yb : QBox}
    (hq0 : Sound q0B q0) (hv : Sound vb v)
    (hq0ge : 1 ≤ q0) (hvge : 0 ≤ v)
    (hylo0 : 0 ≤ qval yb.1) (hyhi0 : 0 ≤ qval yb.2) :
    let B := offSqrtBounds q0B vb yb
    let ulo := qval yb.1
    let uhi := qval yb.2
    let qlo := q0 + v * ulo
    let qhi := q0 + v * uhi
    Sound B.1 (fHalf qlo - (-((1 / 2 : ℝ) * f3Half qlo) * v) * ulo) ∧
    Sound B.2.1 (-((1 / 2 : ℝ) * f3Half qlo) * v) ∧
    Sound B.2.2.1 (fHalf qlo - (-((1 / 2 : ℝ) * f3Half qhi) * v) * ulo) ∧
    Sound B.2.2.2 (-((1 / 2 : ℝ) * f3Half qhi) * v) := by
  intro B ulo uhi qlo qhi
  dsimp only [B, ulo, uhi, qlo, qhi]
  set yloP : QBox := boxPoint yb.1
  set yhiP : QBox := boxPoint yb.2
  have hyP : Sound yloP (qval yb.1) := boxPoint_sound yb.1
  have hyH : Sound yhiP (qval yb.2) := boxPoint_sound yb.2
  have hqlo_ge : 1 ≤ q0 + v * qval yb.1 := by nlinarith
  have hqhi_ge : 1 ≤ q0 + v * qval yb.2 := by nlinarith
  have hqloS : Sound (qTightBox (boxAdd q0B (boxMul vb yloP)))
      (q0 + v * qval yb.1) :=
    qTightBox_sound (boxAdd_sound hq0 (boxMul_sound hv hyP)) hqlo_ge
  have hqhiS : Sound (qTightBox (boxAdd q0B (boxMul vb yhiP)))
      (q0 + v * qval yb.2) :=
    qTightBox_sound (boxAdd_sound hq0 (boxMul_sound hv hyH)) hqhi_ge
  have hqlo_pos : 0 < (qTightBox (boxAdd q0B (boxMul vb yloP))).1 := qTightBox_lo_pos _
  have hqhi_pos : 0 < (qTightBox (boxAdd q0B (boxMul vb yhiP))).1 := qTightBox_lo_pos _
  have hflo : Sound (invSqrtBox (qTightBox (boxAdd q0B (boxMul vb yloP))))
      (fHalf (q0 + v * qval yb.1)) := invSqrtBox_sound hqloS hqlo_pos
  have hf3lo : Sound (inv3SqrtBox (qTightBox (boxAdd q0B (boxMul vb yloP))))
      (f3Half (q0 + v * qval yb.1)) := inv3SqrtBox_sound hqloS hqlo_pos
  have hf3hi : Sound (inv3SqrtBox (qTightBox (boxAdd q0B (boxMul vb yhiP))))
      (f3Half (q0 + v * qval yb.2)) := inv3SqrtBox_sound hqhiS hqhi_pos
  have hhalf : Sound (ratBox 1 2) (1 / 2 : ℝ) := ratBox_sound (by norm_num)
  -- lower slope
  have hblo : Sound (boxNeg (boxMul (boxMul (ratBox 1 2)
      (inv3SqrtBox (qTightBox (boxAdd q0B (boxMul vb yloP))))) vb))
      (-((1 / 2 : ℝ) * f3Half (q0 + v * qval yb.1)) * v) := by
    have h := boxNeg_sound (boxMul_sound (boxMul_sound hhalf hf3lo) hv)
    convert h using 1; ring
  have halo : Sound (boxSub (invSqrtBox (qTightBox (boxAdd q0B (boxMul vb yloP))))
      (boxMul (boxNeg (boxMul (boxMul (ratBox 1 2)
        (inv3SqrtBox (qTightBox (boxAdd q0B (boxMul vb yloP))))) vb)) yloP))
      (fHalf (q0 + v * qval yb.1) -
        (-((1 / 2 : ℝ) * f3Half (q0 + v * qval yb.1)) * v) * qval yb.1) := by
    have h := boxSub_sound hflo (boxMul_sound hblo hyP)
    convert h using 1

  -- upper slope
  have hbup : Sound (boxNeg (boxMul (boxMul (ratBox 1 2)
      (inv3SqrtBox (qTightBox (boxAdd q0B (boxMul vb yhiP))))) vb))
      (-((1 / 2 : ℝ) * f3Half (q0 + v * qval yb.2)) * v) := by
    have h := boxNeg_sound (boxMul_sound (boxMul_sound hhalf hf3hi) hv)
    convert h using 1; ring
  have haup : Sound (boxSub (invSqrtBox (qTightBox (boxAdd q0B (boxMul vb yloP))))
      (boxMul (boxNeg (boxMul (boxMul (ratBox 1 2)
        (inv3SqrtBox (qTightBox (boxAdd q0B (boxMul vb yhiP))))) vb)) yloP))
      (fHalf (q0 + v * qval yb.1) -
        (-((1 / 2 : ℝ) * f3Half (q0 + v * qval yb.2)) * v) * qval yb.1) := by
    have h := boxSub_sound hflo (boxMul_sound hbup hyP)
    convert h using 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [offSqrtBounds, yloP, yhiP] using halo
  · simpa [offSqrtBounds, yloP, yhiP] using hblo
  · simpa [offSqrtBounds, yloP, yhiP] using haup
  · simpa [offSqrtBounds, yloP, yhiP] using hbup

lemma f3Half_mul_self {q : ℝ} (hq : 0 < q) : f3Half q * q = fHalf q := by
  unfold fHalf f3Half
  rw [div_mul_eq_mul_div, mul_comm]
  field_simp [hq.ne', (Real.sqrt_pos.mpr hq).ne']

lemma offSqrtBounds_lower_le {q0 v y ulo uhi : ℝ}
    (hulo : 0 ≤ ulo) (hulohi : ulo ≤ uhi) (hv : 0 ≤ v)
    (hqlo_pos : 0 < q0 + v * ulo) (hy0 : ulo ≤ y) (hy1 : y ≤ uhi) :
    (fHalf (q0 + v * ulo) -
        (-((1 / 2 : ℝ) * f3Half (q0 + v * ulo)) * v) * ulo) +
      (-((1 / 2 : ℝ) * f3Half (q0 + v * ulo)) * v) * y ≤
      fHalf (q0 + v * y) := by
  have hqlo : 0 < q0 + v * ulo := hqlo_pos
  have hqlohi : q0 + v * ulo ≤ q0 + v * uhi := by nlinarith
  have hqlo_le : q0 + v * ulo ≤ q0 + v * y := by nlinarith
  have hqle : q0 + v * y ≤ q0 + v * uhi := by nlinarith
  have h := tangent_fHalf_lower (ql := q0 + v * ulo) (qh := q0 + v * uhi)
    (m := q0 + v * ulo) (q := q0 + v * y) hqlo le_rfl hqlohi hqlo_le hqle
  convert h using 1
  rw [← f3Half_mul_self hqlo]
  ring

lemma offSqrtBounds_upper_ge {q0 v y ulo uhi : ℝ}
    (hv : 0 ≤ v) (hy0 : ulo ≤ y) (hy1 : y ≤ uhi)
    (hqlo_pos : 0 < q0 + v * ulo) :
    fHalf (q0 + v * y) ≤
      (fHalf (q0 + v * ulo) -
        (-((1 / 2 : ℝ) * f3Half (q0 + v * uhi)) * v) * ulo) +
      (-((1 / 2 : ℝ) * f3Half (q0 + v * uhi)) * v) * y := by
  have hqlo : 0 < q0 + v * ulo := hqlo_pos
  have hqlo_le : q0 + v * ulo ≤ q0 + v * y := by nlinarith
  have hqle : q0 + v * y ≤ q0 + v * uhi := by nlinarith
  have h := fHalf_le_line_at_qh (ql := q0 + v * ulo) (qh := q0 + v * uhi)
    (q := q0 + v * y) hqlo hqlo_le hqle
  convert h using 1
  ring

/-! ### Degree-4 polynomial coefficient boxes and multiplication -/

structure P4Box where
  c0 : QBox
  c1 : QBox
  c2 : QBox
  c3 : QBox
  c4 : QBox

structure P4Real where
  x0 : ℝ
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ

def P4Sound (P : P4Box) (X : P4Real) : Prop :=
  Sound P.c0 X.x0 ∧ Sound P.c1 X.x1 ∧ Sound P.c2 X.x2 ∧
    Sound P.c3 X.x3 ∧ Sound P.c4 X.x4

def eval4 (X : P4Real) (y : ℝ) : ℝ :=
  X.x0 + X.x1 * y + X.x2 * y ^ 2 + X.x3 * y ^ 3 + X.x4 * y ^ 4

def mkConstP4 (c : QBox) : P4Box :=
  ⟨c, boxConst 0, boxConst 0, boxConst 0, boxConst 0⟩

def mkConstP4Real (x : ℝ) : P4Real := ⟨x, 0, 0, 0, 0⟩

lemma mkConstP4_sound {c : QBox} {x : ℝ} (hc : Sound c x) :
    P4Sound (mkConstP4 c) (mkConstP4Real x) := by
  refine ⟨hc, ?_, ?_, ?_, ?_⟩ <;>
    simpa [mkConstP4, mkConstP4Real] using boxConst_sound 0

def mulAffBox (P : P4Box) (a b : QBox) : P4Box :=
  ⟨boxMul P.c0 a,
   boxAdd (boxMul P.c1 a) (boxMul P.c0 b),
   boxAdd (boxMul P.c2 a) (boxMul P.c1 b),
   boxAdd (boxMul P.c3 a) (boxMul P.c2 b),
   boxAdd (boxMul P.c4 a) (boxMul P.c3 b)⟩

def mulAffReal (X : P4Real) (a b : ℝ) : P4Real :=
  ⟨X.x0 * a,
   X.x1 * a + X.x0 * b,
   X.x2 * a + X.x1 * b,
   X.x3 * a + X.x2 * b,
   X.x4 * a + X.x3 * b⟩

lemma mulAffBox_sound {P : P4Box} {X : P4Real} {a b : QBox} {α β : ℝ}
    (hP : P4Sound P X) (ha : Sound a α) (hb : Sound b β) :
    P4Sound (mulAffBox P a b) (mulAffReal X α β) := by
  rcases hP with ⟨h0, h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [mulAffBox, mulAffReal] using boxMul_sound h0 ha
  · simpa [mulAffBox, mulAffReal] using boxAdd_sound (boxMul_sound h1 ha) (boxMul_sound h0 hb)
  · simpa [mulAffBox, mulAffReal] using boxAdd_sound (boxMul_sound h2 ha) (boxMul_sound h1 hb)
  · simpa [mulAffBox, mulAffReal] using boxAdd_sound (boxMul_sound h3 ha) (boxMul_sound h2 hb)
  · simpa [mulAffBox, mulAffReal] using boxAdd_sound (boxMul_sound h4 ha) (boxMul_sound h3 hb)

lemma eval4_mulAffReal {X : P4Real} {α β y : ℝ} (hx4 : X.x4 = 0) :
    eval4 (mulAffReal X α β) y = eval4 X y * (α + β * y) := by
  unfold eval4 mulAffReal
  rw [hx4]
  ring

/-! ### Compact degree-4 polynomial bounds to degree 3 -/

def p4ToP3Lower (P : P4Box) (yb : QBox) : QBox × QBox × QBox × QBox :=
  let z := boxMul P.c4 (powBox yb 4)
  (boxAdd P.c0 (boxPoint z.1), P.c1, P.c2, P.c3)

def p4ToP3Upper (P : P4Box) (yb : QBox) : QBox × QBox × QBox × QBox :=
  let z := boxMul P.c4 (powBox yb 4)
  (boxAdd P.c0 (boxPoint z.2), P.c1, P.c2, P.c3)

lemma p4ToP3Lower_eval_le {P : P4Box} {X : P4Real} {yb : QBox} {y : ℝ}
    (hP : P4Sound P X) (hy : Sound yb y) (hy0 : 0 ≤ y) :
    let C := p4ToP3Lower P yb
    qval C.1.1 + qval C.2.1.1 * y + qval C.2.2.1.1 * y ^ 2 +
        qval C.2.2.2.1 * y ^ 3 ≤ eval4 X y := by
  intro C
  rcases hP with ⟨h0, h1, h2, h3, h4⟩
  have hy4 : Sound (powBox yb 4) (y ^ 4) := powBox_sound hy 4
  have hz : Sound (boxMul P.c4 (powBox yb 4)) (X.x4 * y ^ 4) :=
    boxMul_sound h4 hy4
  have hC0 : Sound (boxAdd P.c0 (boxPoint (boxMul P.c4 (powBox yb 4)).1))
      (X.x0 + qval (boxMul P.c4 (powBox yb 4)).1) :=
    boxAdd_sound h0 (boxPoint_sound _)
  have hlow0 : qval (boxAdd P.c0 (boxPoint (boxMul P.c4 (powBox yb 4)).1)).1 ≤
      X.x0 + X.x4 * y ^ 4 := by
    have h1' : qval (boxAdd P.c0 (boxPoint (boxMul P.c4 (powBox yb 4)).1)).1 ≤
        X.x0 + qval (boxMul P.c4 (powBox yb 4)).1 := hC0.1
    have h2' : qval (boxMul P.c4 (powBox yb 4)).1 ≤ X.x4 * y ^ 4 := hz.1
    linarith
  have h1' : qval P.c1.1 ≤ X.x1 := h1.1
  have h2' : qval P.c2.1 ≤ X.x2 := h2.1
  have h3' : qval P.c3.1 ≤ X.x3 := h3.1
  dsimp only [C, p4ToP3Lower]
  have hy1 : 0 ≤ y := hy0
  have hy2 : 0 ≤ y ^ 2 := pow_nonneg hy0 2
  have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
  have hle1 : qval P.c1.1 * y ≤ X.x1 * y := mul_le_mul_of_nonneg_right h1' hy1
  have hle2 : qval P.c2.1 * y ^ 2 ≤ X.x2 * y ^ 2 := mul_le_mul_of_nonneg_right h2' hy2
  have hle3 : qval P.c3.1 * y ^ 3 ≤ X.x3 * y ^ 3 := mul_le_mul_of_nonneg_right h3' hy3
  unfold eval4
  linarith

lemma p4ToP3Upper_eval_ge {P : P4Box} {X : P4Real} {yb : QBox} {y : ℝ}
    (hP : P4Sound P X) (hy : Sound yb y) (hy0 : 0 ≤ y) :
    let C := p4ToP3Upper P yb
    eval4 X y ≤
      qval C.1.2 + qval C.2.1.2 * y + qval C.2.2.1.2 * y ^ 2 +
        qval C.2.2.2.2 * y ^ 3 := by
  intro C
  rcases hP with ⟨h0, h1, h2, h3, h4⟩
  have hy4 : Sound (powBox yb 4) (y ^ 4) := powBox_sound hy 4
  have hz : Sound (boxMul P.c4 (powBox yb 4)) (X.x4 * y ^ 4) :=
    boxMul_sound h4 hy4
  have hC0 : Sound (boxAdd P.c0 (boxPoint (boxMul P.c4 (powBox yb 4)).2))
      (X.x0 + qval (boxMul P.c4 (powBox yb 4)).2) :=
    boxAdd_sound h0 (boxPoint_sound _)
  have hup0 : X.x0 + X.x4 * y ^ 4 ≤
      qval (boxAdd P.c0 (boxPoint (boxMul P.c4 (powBox yb 4)).2)).2 := by
    have h2' : X.x4 * y ^ 4 ≤ qval (boxMul P.c4 (powBox yb 4)).2 := hz.2
    have h1' : X.x0 + qval (boxMul P.c4 (powBox yb 4)).2 ≤
        qval (boxAdd P.c0 (boxPoint (boxMul P.c4 (powBox yb 4)).2)).2 := hC0.2
    linarith
  have h1' : X.x1 ≤ qval P.c1.2 := h1.2
  have h2' : X.x2 ≤ qval P.c2.2 := h2.2
  have h3' : X.x3 ≤ qval P.c3.2 := h3.2
  dsimp only [C, p4ToP3Upper]
  have hy1 : 0 ≤ y := hy0
  have hy2 : 0 ≤ y ^ 2 := pow_nonneg hy0 2
  have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
  have hle1 : X.x1 * y ≤ qval P.c1.2 * y := mul_le_mul_of_nonneg_right h1' hy1
  have hle2 : X.x2 * y ^ 2 ≤ qval P.c2.2 * y ^ 2 := mul_le_mul_of_nonneg_right h2' hy2
  have hle3 : X.x3 * y ^ 3 ≤ qval P.c3.2 * y ^ 3 := mul_le_mul_of_nonneg_right h3' hy3
  unfold eval4
  linarith

lemma box_endpoint_lower_sound {B : QBox} {w : ℝ} (hw : Sound B w) :
    Sound B (qval B.1) := by
  have hord : B.1 ≤ B.2 := boxBoundOrder hw
  have hq : qval B.1 ≤ qval B.2 := qval_mono hord
  exact ⟨le_rfl, hq⟩

lemma box_endpoint_upper_sound {B : QBox} {w : ℝ} (hw : Sound B w) :
    Sound B (qval B.2) := by
  have hord : B.1 ≤ B.2 := boxBoundOrder hw
  have hq : qval B.1 ≤ qval B.2 := qval_mono hord
  exact ⟨hq, le_rfl⟩

lemma p4ToP3Lower_endpoint_sound {P : P4Box} {X : P4Real} {yb : QBox}
    (hP : P4Sound P X) :
    let C := p4ToP3Lower P yb
    Sound C.1 (qval C.1.1) ∧ Sound C.2.1 (qval C.2.1.1) ∧
      Sound C.2.2.1 (qval C.2.2.1.1) ∧ Sound C.2.2.2 (qval C.2.2.2.1) := by
  intro C
  rcases hP with ⟨h0, h1, h2, h3, h4⟩
  have hC0 : Sound (boxAdd P.c0 (boxPoint (boxMul P.c4 (powBox yb 4)).1))
      (X.x0 + qval (boxMul P.c4 (powBox yb 4)).1) :=
    boxAdd_sound h0 (boxPoint_sound _)
  dsimp only [C, p4ToP3Lower]
  exact ⟨box_endpoint_lower_sound hC0, box_endpoint_lower_sound h1,
    box_endpoint_lower_sound h2, box_endpoint_lower_sound h3⟩

lemma p4ToP3Upper_endpoint_sound {P : P4Box} {X : P4Real} {yb : QBox}
    (hP : P4Sound P X) :
    let C := p4ToP3Upper P yb
    Sound C.1 (qval C.1.2) ∧ Sound C.2.1 (qval C.2.1.2) ∧
      Sound C.2.2.1 (qval C.2.2.1.2) ∧ Sound C.2.2.2 (qval C.2.2.2.2) := by
  intro C
  rcases hP with ⟨h0, h1, h2, h3, h4⟩
  have hC0 : Sound (boxAdd P.c0 (boxPoint (boxMul P.c4 (powBox yb 4)).2))
      (X.x0 + qval (boxMul P.c4 (powBox yb 4)).2) :=
    boxAdd_sound h0 (boxPoint_sound _)
  dsimp only [C, p4ToP3Upper]
  exact ⟨box_endpoint_upper_sound hC0, box_endpoint_upper_sound h1,
    box_endpoint_upper_sound h2, box_endpoint_upper_sound h3⟩

/-! ### Real affine coefficient pairs and positivity -/

def offLowerCoef (q0 v ulo : ℝ) : ℝ × ℝ :=
  let qlo := q0 + v * ulo
  let β := -((1 / 2 : ℝ) * f3Half qlo) * v
  (fHalf qlo - β * ulo, β)

def offUpperCoef (q0 v ulo uhi : ℝ) : ℝ × ℝ :=
  let qlo := q0 + v * ulo
  let qhi := q0 + v * uhi
  let β := -((1 / 2 : ℝ) * f3Half qhi) * v
  (fHalf qlo - β * ulo, β)

lemma offSqrtBounds_lower_coef_sound {q0 v : ℝ} {q0B vb yb : QBox}
    (hq0 : Sound q0B q0) (hv : Sound vb v)
    (hq0ge : 1 ≤ q0) (hvge : 0 ≤ v)
    (hylo0 : 0 ≤ qval yb.1) (hyhi0 : 0 ≤ qval yb.2) :
    let B := offSqrtBounds q0B vb yb
    let C := offLowerCoef q0 v (qval yb.1)
    Sound B.1 C.1 ∧ Sound B.2.1 C.2 := by
  intro B C
  have h := offSqrtBounds_sound (q0B := q0B) (vb := vb) (yb := yb)
    hq0 hv hq0ge hvge hylo0 hyhi0
  dsimp only [B, C, offLowerCoef]
  exact ⟨by simpa using h.1, by simpa using h.2.1⟩

lemma offSqrtBounds_upper_coef_sound {q0 v : ℝ} {q0B vb yb : QBox}
    (hq0 : Sound q0B q0) (hv : Sound vb v)
    (hq0ge : 1 ≤ q0) (hvge : 0 ≤ v)
    (hylo0 : 0 ≤ qval yb.1) (hyhi0 : 0 ≤ qval yb.2) :
    let B := offSqrtBounds q0B vb yb
    let C := offUpperCoef q0 v (qval yb.1) (qval yb.2)
    Sound B.2.2.1 C.1 ∧ Sound B.2.2.2 C.2 := by
  intro B C
  have h := offSqrtBounds_sound (q0B := q0B) (vb := vb) (yb := yb)
    hq0 hv hq0ge hvge hylo0 hyhi0
  dsimp only [B, C, offUpperCoef]
  exact ⟨by simpa using h.2.2.1, by simpa using h.2.2.2⟩

lemma f3Half_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    f3Half b ≤ f3Half a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsqrt : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hprod : a * Real.sqrt a ≤ b * Real.sqrt b := by
    exact mul_le_mul hab hsqrt (Real.sqrt_nonneg a) (le_of_lt hb)
  have hposa : 0 < a * Real.sqrt a := by positivity
  have hposb : 0 < b * Real.sqrt b := lt_of_lt_of_le hposa hprod
  unfold f3Half
  exact one_div_le_one_div_of_le hposa hprod

lemma offLowerCoef_pos {q0 v y ulo : ℝ}
    (hq0 : 1 ≤ q0) (hv0 : 0 ≤ v) (hvle : v ≤ 3 / 2)
    (hulo : 0 ≤ ulo) (hy0 : ulo ≤ y) (hy1 : y ≤ 1) :
    0 < (offLowerCoef q0 v ulo).1 + (offLowerCoef q0 v ulo).2 * y := by
  set qlo := q0 + v * ulo with hqlo_def
  have hqlo : 1 ≤ qlo := by dsimp [qlo]; nlinarith
  have hqlo0 : 0 < qlo := by linarith
  have hd0 : 0 ≤ v * (y - ulo) := mul_nonneg hv0 (by linarith)
  have hdle : v * (y - ulo) ≤ 3 / 2 := by
    have : v * (y - ulo) ≤ v * y := mul_le_mul_of_nonneg_left (by linarith) hv0
    have : v * y ≤ (3 / 2) * 1 := by
      exact mul_le_mul hvle hy1 (by linarith [hq0]) (by norm_num)
    linarith
  have hf3 : f3Half qlo = fHalf qlo / qlo := by
    rw [eq_div_iff hqlo0.ne']
    exact f3Half_mul_self hqlo0
  have hdecomp : (offLowerCoef q0 v ulo).1 + (offLowerCoef q0 v ulo).2 * y =
      fHalf qlo * (1 - (v * (y - ulo)) / (2 * qlo)) := by
    dsimp [offLowerCoef, qlo]
    rw [show q0 + v * ulo = qlo from hqlo_def.symm]
    rw [hf3]
    field_simp [hqlo0.ne']
    ring
  rw [hdecomp]
  have hfpos : 0 < fHalf qlo := by unfold fHalf; positivity
  have hfrac : (v * (y - ulo)) / (2 * qlo) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  exact mul_pos hfpos (by linarith)

lemma offUpperCoef_pos {q0 v y ulo uhi : ℝ}
    (hq0 : 1 ≤ q0) (hv0 : 0 ≤ v) (hvle : v ≤ 3 / 2)
    (hulo : 0 ≤ ulo) (hulohi : ulo ≤ uhi) (hy0 : ulo ≤ y) (hy1 : y ≤ 1) :
    0 < (offUpperCoef q0 v ulo uhi).1 + (offUpperCoef q0 v ulo uhi).2 * y := by
  set qlo := q0 + v * ulo with hqlo_def
  set qhi := q0 + v * uhi with hqhi_def
  have hqlo : 1 ≤ qlo := by dsimp [qlo]; nlinarith
  have hqlohi : qlo ≤ qhi := by dsimp [qlo, qhi]; nlinarith
  have hqlo0 : 0 < qlo := by linarith
  have hqhi0 : 0 < qhi := lt_of_lt_of_le hqlo0 hqlohi
  have hf3le : f3Half qhi ≤ f3Half qlo := f3Half_antitone hqlo0 hqlohi
  have hlow := offLowerCoef_pos (q0 := q0) (v := v) (y := y) (ulo := ulo)
    hq0 hv0 hvle hulo hy0 hy1
  have hdiff : (offUpperCoef q0 v ulo uhi).1 + (offUpperCoef q0 v ulo uhi).2 * y =
      fHalf qlo + (-((1 / 2 : ℝ) * f3Half qhi) * v) * (y - ulo) := by
    dsimp [offUpperCoef, qlo, qhi]
    ring
  have hlow' : (offLowerCoef q0 v ulo).1 + (offLowerCoef q0 v ulo).2 * y =
      fHalf qlo + (-((1 / 2 : ℝ) * f3Half qlo) * v) * (y - ulo) := by
    dsimp [offLowerCoef, qlo]
    ring
  have hlowline : 0 < fHalf qlo + (-((1 / 2 : ℝ) * f3Half qlo) * v) * (y - ulo) := by
    rwa [hlow'] at hlow
  rw [hdiff]
  have hle_term : (-((1 / 2 : ℝ) * f3Half qlo) * v) * (y - ulo) ≤
      (-((1 / 2 : ℝ) * f3Half qhi) * v) * (y - ulo) := by
    have h1 : (1 / 2 : ℝ) * f3Half qhi ≤ (1 / 2 : ℝ) * f3Half qlo :=
      mul_le_mul_of_nonneg_left hf3le (by norm_num)
    have h2 : -((1 / 2 : ℝ) * f3Half qlo) ≤ -((1 / 2 : ℝ) * f3Half qhi) := by linarith
    have h3 : (-((1 / 2 : ℝ) * f3Half qlo)) * v ≤
        (-((1 / 2 : ℝ) * f3Half qhi)) * v := mul_le_mul_of_nonneg_right h2 hv0
    exact mul_le_mul_of_nonneg_right h3 (by linarith)
  linarith

lemma fHalf_pos {q : ℝ} (hq : 0 < q) : 0 < fHalf q := by
  unfold fHalf
  positivity

/-! ### Nonnegativity of the lower `sin²` cell endpoint -/

lemma sqPointBox_fst_nonneg (q : Int) (hq : 0 ≤ q) : 0 ≤ (sqPointBox q).1 := by
  have hqq : 0 ≤ q * q := mul_nonneg hq hq
  have h1 : (sqPointBox q).1 = (q * q) / SCALE := by
    unfold sqPointBox boxMul boxPoint
    simp only [min_self]
  rw [h1]
  exact Int.ediv_nonneg hqq (le_of_lt SCALE_pos)

lemma yCellBox_fst_nonneg (N j : Nat) : 0 ≤ qval (yCellBox N j).1 := by
  unfold yCellBox
  have hq : 0 ≤ max 0 (gridSinBox N j).1 := le_max_left _ _
  have h := sqPointBox_fst_nonneg (max 0 (gridSinBox N j).1) hq
  unfold qval
  exact div_nonneg (by exact_mod_cast h) (le_of_lt RSCALE_pos)

lemma gjFactor_eq_prod {c A R θ : ℝ}
    (hJL : 0 < JLreal c R θ) (hJD : 0 < JDreal A R θ) (hJE : 0 < JEreal R θ) :
    gjFactor c A R θ =
      2 * Real.sqrt (R - 1) * JLreal c R θ * fHalf (JLreal c R θ) *
        fHalf (JDreal A R θ) * fHalf (JEreal R θ) := by
  have hJLne : Real.sqrt (JLreal c R θ) ≠ 0 := (Real.sqrt_pos.mpr hJL).ne'
  have hJDne : Real.sqrt (JDreal A R θ) ≠ 0 := (Real.sqrt_pos.mpr hJD).ne'
  have hJEne : Real.sqrt (JEreal R θ) ≠ 0 := (Real.sqrt_pos.mpr hJE).ne'
  have hJQpos : 0 < JQreal c A R θ := by
    unfold JQreal; positivity
  have hsqrtJQ : Real.sqrt (JQreal c A R θ) =
      Real.sqrt (JDreal A R θ) * Real.sqrt (JEreal R θ) := by
    unfold JQreal
    rw [Real.sqrt_mul hJD.le]
  have hleft : JLreal c R θ * fHalf (JLreal c R θ) = Real.sqrt (JLreal c R θ) := by
    unfold fHalf
    field_simp [hJLne]
    exact (Real.sq_sqrt hJL.le).symm
  have hright : fHalf (JDreal A R θ) * fHalf (JEreal R θ) =
      (Real.sqrt (JDreal A R θ) * Real.sqrt (JEreal R θ))⁻¹ := by
    unfold fHalf
    rw [one_div, one_div, ← mul_inv]
  have hR : 2 * Real.sqrt (R - 1) * JLreal c R θ * fHalf (JLreal c R θ) *
        fHalf (JDreal A R θ) * fHalf (JEreal R θ) =
      2 * Real.sqrt (R - 1) * (JLreal c R θ * fHalf (JLreal c R θ)) *
        (fHalf (JDreal A R θ) * fHalf (JEreal R θ)) := by ring
  unfold gjFactor
  rw [div_eq_mul_inv, hR, hleft, hright, hsqrtJQ]

/-! ### The affine polynomial bounds for `gjFactor` -/

def jlQ0Box (cb : QBox) : QBox := boxSub (boxConst 1) cb
def jdQ0Box (Ab : QBox) : QBox := boxSub (boxConst 1) Ab
def jeQ0Box : QBox := boxConst 2

lemma jlQ0Box_sound {cb : QBox} {c : ℝ} (hc : Sound cb c) :
    Sound (jlQ0Box cb) (1 - c) := by
  simpa [jlQ0Box] using boxSub_sound (boxConst_sound 1) hc

lemma jdQ0Box_sound {Ab : QBox} {A : ℝ} (hA : Sound Ab A) :
    Sound (jdQ0Box Ab) (1 - A) := by
  simpa [jdQ0Box] using boxSub_sound (boxConst_sound 1) hA

lemma jeQ0Box_sound : Sound jeQ0Box (2 : ℝ) := by
  simpa [jeQ0Box] using boxConst_sound 2

def JfactorLowerP4 (N j : Nat) (cb Ab Rb : QBox) : P4Box :=
  let yb := yCellBox N j
  let vb := JvBox Rb
  let qJL := jlQ0Box cb
  let qJD := jdQ0Box Ab
  let qJE := jeQ0Box
  let P0 := mkConstP4 (boxMul (boxConst 2) (boxSqrtPos vb))
  let P1 := mulAffBox P0 qJL vb
  let bJL := offSqrtBounds qJL vb yb
  let P2 := mulAffBox P1 bJL.1 bJL.2.1
  let bJD := offSqrtBounds qJD vb yb
  let P3 := mulAffBox P2 bJD.1 bJD.2.1
  let bJE := offSqrtBounds qJE vb yb
  mulAffBox P3 bJE.1 bJE.2.1

def JfactorUpperP4 (N j : Nat) (cb Ab Rb : QBox) : P4Box :=
  let yb := yCellBox N j
  let vb := JvBox Rb
  let qJL := jlQ0Box cb
  let qJD := jdQ0Box Ab
  let qJE := jeQ0Box
  let P0 := mkConstP4 (boxMul (boxConst 2) (boxSqrtPos vb))
  let P1 := mulAffBox P0 qJL vb
  let bJL := offSqrtBounds qJL vb yb
  let P2 := mulAffBox P1 bJL.2.2.1 bJL.2.2.2
  let bJD := offSqrtBounds qJD vb yb
  let P3 := mulAffBox P2 bJD.2.2.1 bJD.2.2.2
  let bJE := offSqrtBounds qJE vb yb
  mulAffBox P3 bJE.2.2.1 bJE.2.2.2

lemma JfactorLowerP4_eval_le {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R θ : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R)
    (hcneg : c < -1) (hAle : A < -1) (hR2 : 2 ≤ R) (hRle : R ≤ 5 / 2)
    (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1))) :
    let C := p4ToP3Lower (JfactorLowerP4 N j cb Ab Rb) (yCellBox N j)
    (qval C.1.1 + qval C.2.1.1 * (Real.sin θ ^ 2) +
      qval C.2.2.1.1 * (Real.sin θ ^ 2) ^ 2 +
      qval C.2.2.2.1 * (Real.sin θ ^ 2) ^ 3 ≤ gjFactor c A R θ) ∧
    (Sound C.1 (qval C.1.1) ∧ Sound C.2.1 (qval C.2.1.1) ∧
      Sound C.2.2.1 (qval C.2.2.1.1) ∧ Sound C.2.2.2 (qval C.2.2.2.1)) := by
  intro C
  set y : ℝ := Real.sin θ ^ 2 with hydef
  set yb : QBox := yCellBox N j with hybdef
  set vb : QBox := JvBox Rb with hvbdef
  set qJL : QBox := jlQ0Box cb with hqJLdef
  set qJD : QBox := jdQ0Box Ab with hqJDdef
  set qJE : QBox := jeQ0Box with hqJEdef
  set v : ℝ := R - 1 with hvdef
  set ulo : ℝ := qval yb.1 with hulodef
  set uhi : ℝ := qval yb.2 with huhidef
  have hyb : Sound yb y := by
    rw [hybdef, hydef]
    exact yCellBox_sound hN hj hθ
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hy1 : y ≤ 1 := by rw [hydef]; exact Real.sin_sq_le_one θ
  have hulo0 : 0 ≤ ulo := by rw [hulodef]; exact yCellBox_fst_nonneg N j
  have hyhi0 : 0 ≤ uhi := le_trans hy0 hyb.2
  have hulohi : ulo ≤ uhi := le_trans hyb.1 hyb.2
  have hvS : Sound vb v := by
    rw [hvbdef, hvdef]
    exact qTightBox_sound (JvRaw_sound hR) (by linarith [hR2])
  have hv0 : 0 ≤ v := by linarith [hR2]
  have hvle : v ≤ 3 / 2 := by linarith [hRle]
  have hqJLraw : Sound (jlQ0Box cb) (1 - c) := jlQ0Box_sound hc
  have hqJDraw : Sound (jdQ0Box Ab) (1 - A) := jdQ0Box_sound hA
  have hqJERaw : Sound jeQ0Box (2 : ℝ) := jeQ0Box_sound
  have hqJLS : Sound qJL (1 - c) := by rw [hqJLdef]; exact hqJLraw
  have hqJDS : Sound qJD (1 - A) := by rw [hqJDdef]; exact hqJDraw
  have hqJES : Sound qJE (2 : ℝ) := by rw [hqJEdef]; exact hqJERaw
  have hq0JLge : 1 ≤ 1 - c := by linarith
  have hq0JDge : 1 ≤ 1 - A := by linarith
  have hq0JEge : 1 ≤ (2 : ℝ) := by norm_num
  set L2 : ℝ × ℝ := offLowerCoef (1 - c) v ulo with hL2def
  set L3 : ℝ × ℝ := offLowerCoef (1 - A) v ulo with hL3def
  set L4 : ℝ × ℝ := offLowerCoef (2 : ℝ) v ulo with hL4def
  have hL2S : Sound (offSqrtBounds qJL vb yb).1 L2.1 ∧
      Sound (offSqrtBounds qJL vb yb).2.1 L2.2 := by
    rw [hL2def]
    exact offSqrtBounds_lower_coef_sound hqJLS hvS hq0JLge hv0 hulo0 hyhi0
  have hL3S : Sound (offSqrtBounds qJD vb yb).1 L3.1 ∧
      Sound (offSqrtBounds qJD vb yb).2.1 L3.2 := by
    rw [hL3def]
    exact offSqrtBounds_lower_coef_sound hqJDS hvS hq0JDge hv0 hulo0 hyhi0
  have hL4S : Sound (offSqrtBounds qJE vb yb).1 L4.1 ∧
      Sound (offSqrtBounds qJE vb yb).2.1 L4.2 := by
    rw [hL4def]
    exact offSqrtBounds_lower_coef_sound hqJES hvS hq0JEge hv0 hulo0 hyhi0
  set X0 : P4Real := mkConstP4Real (2 * Real.sqrt v) with hX0def
  set X1 : P4Real := mulAffReal X0 (1 - c) v with hX1def
  set X2 : P4Real := mulAffReal X1 L2.1 L2.2 with hX2def
  set X3 : P4Real := mulAffReal X2 L3.1 L3.2 with hX3def
  set X4 : P4Real := mulAffReal X3 L4.1 L4.2 with hX4def
  set P0 : P4Box := mkConstP4 (boxMul (boxConst 2) (boxSqrtPos vb)) with hP0def
  set P1 : P4Box := mulAffBox P0 qJL vb with hP1def
  set P2 : P4Box := mulAffBox P1 (offSqrtBounds qJL vb yb).1
    (offSqrtBounds qJL vb yb).2.1 with hP2def
  set P3 : P4Box := mulAffBox P2 (offSqrtBounds qJD vb yb).1
    (offSqrtBounds qJD vb yb).2.1 with hP3def
  set P4 : P4Box := mulAffBox P3 (offSqrtBounds qJE vb yb).1
    (offSqrtBounds qJE vb yb).2.1 with hP4def
  have hvbpos : 0 < vb.1 := by rw [hvbdef]; exact qTightBox_lo_pos (JvRaw Rb)
  have hc0S : Sound (boxMul (boxConst 2) (boxSqrtPos vb)) (2 * Real.sqrt v) := by
    have h := boxMul_sound (boxConst_sound 2) (boxSqrtPos_sound hvS hvbpos)
    convert h using 1 <;> ring
  have hP0S : P4Sound P0 X0 := by
    rw [hP0def, hX0def]
    exact mkConstP4_sound hc0S
  have hP1S : P4Sound P1 X1 := by
    rw [hP1def, hX1def]
    exact mulAffBox_sound hP0S hqJLraw hvS
  have hP2S : P4Sound P2 X2 := by
    rw [hP2def, hX2def]
    exact mulAffBox_sound hP1S hL2S.1 hL2S.2
  have hP3S : P4Sound P3 X3 := by
    rw [hP3def, hX3def]
    exact mulAffBox_sound hP2S hL3S.1 hL3S.2
  have hP4S : P4Sound P4 X4 := by
    rw [hP4def, hX4def]
    exact mulAffBox_sound hP3S hL4S.1 hL4S.2
  have hP4defeq : JfactorLowerP4 N j cb Ab Rb = P4 := by
    rw [JfactorLowerP4]
  have hP4S' : P4Sound (JfactorLowerP4 N j cb Ab Rb) X4 := by
    rw [hP4defeq]; exact hP4S
  have hcompact := p4ToP3Lower_eval_le (P := JfactorLowerP4 N j cb Ab Rb)
    (X := X4) hP4S' hyb hy0
  have hx1 : X1.x4 = 0 := by rw [hX1def]; simp [mulAffReal, X0, mkConstP4Real]
  have hx2 : X2.x4 = 0 := by
    rw [hX2def]
    simp [mulAffReal, X1, hX1def, X0, mkConstP4Real]
  have hx3 : X3.x4 = 0 := by
    rw [hX3def]
    simp [mulAffReal, X2, hX2def, X1, hX1def, X0, mkConstP4Real]
  have heval : eval4 X4 y =
      (2 * Real.sqrt v) * (1 - c + v * y) *
        (L2.1 + L2.2 * y) * (L3.1 + L3.2 * y) * (L4.1 + L4.2 * y) := by
    calc eval4 X4 y = eval4 X3 y * (L4.1 + L4.2 * y) := by
          rw [hX4def]; exact eval4_mulAffReal hx3
      _ = (eval4 X2 y * (L3.1 + L3.2 * y)) * (L4.1 + L4.2 * y) := by
          rw [hX3def, eval4_mulAffReal hx2]
      _ = ((eval4 X1 y * (L2.1 + L2.2 * y)) * (L3.1 + L3.2 * y)) *
            (L4.1 + L4.2 * y) := by
          rw [hX2def, eval4_mulAffReal hx1]
      _ = (((eval4 X0 y * (1 - c + v * y)) * (L2.1 + L2.2 * y)) *
            (L3.1 + L3.2 * y)) * (L4.1 + L4.2 * y) := by
          rw [hX1def, eval4_mulAffReal rfl]
      _ = (2 * Real.sqrt v) * (1 - c + v * y) *
            (L2.1 + L2.2 * y) * (L3.1 + L3.2 * y) * (L4.1 + L4.2 * y) := by
          simp [X0, mkConstP4Real, eval4]
  have hA0pos : 0 < 2 * Real.sqrt v := by
    have : 0 < Real.sqrt v := Real.sqrt_pos.mpr (by linarith [hR2])
    positivity
  have hA1pos : 0 < 1 - c + v * y := by nlinarith [hcneg, hv0, hy0]
  have hA1eq : 1 - c + v * y = JLreal c R θ := by
    rw [hydef, hvdef]; unfold JLreal; ring
  have hJDval : 1 - A + v * y = JDreal A R θ := by
    rw [hydef, hvdef]; unfold JDreal; ring
  have hJEval : 2 + v * y = JEreal R θ := by
    rw [hydef, hvdef]; unfold JEreal; ring
  have hJDpos : 0 < 1 - A + v * y := by nlinarith [hAle, hv0, hy0]
  have hJEpos : 0 < 2 + v * y := by nlinarith [hv0, hy0]
  have hL2pos : 0 < L2.1 + L2.2 * y := by
    rw [hL2def]
    exact offLowerCoef_pos (q0 := 1 - c) (v := v) (y := y) (ulo := ulo)
      hq0JLge hv0 hvle hulo0 hyb.1 hy1
  have hL3pos : 0 < L3.1 + L3.2 * y := by
    rw [hL3def]
    exact offLowerCoef_pos (q0 := 1 - A) (v := v) (y := y) (ulo := ulo)
      hq0JDge hv0 hvle hulo0 hyb.1 hy1
  have hL4pos : 0 < L4.1 + L4.2 * y := by
    rw [hL4def]
    exact offLowerCoef_pos (q0 := 2) (v := v) (y := y) (ulo := ulo)
      hq0JEge hv0 hvle hulo0 hyb.1 hy1
  have hqlo2pos : 0 < 1 - c + v * ulo := by nlinarith [hcneg, hv0, hulo0]
  have hqlo3pos : 0 < 1 - A + v * ulo := by nlinarith [hAle, hv0, hulo0]
  have hqlo4pos : 0 < 2 + v * ulo := by nlinarith [hv0, hulo0]
  have hle2 : L2.1 + L2.2 * y ≤ fHalf (1 - c + v * y) := by
    rw [hL2def]
    exact offSqrtBounds_lower_le (q0 := 1 - c) (v := v) (y := y)
      (ulo := ulo) (uhi := uhi) hulo0 hulohi hv0 hqlo2pos hyb.1 hyb.2
  have hle3 : L3.1 + L3.2 * y ≤ fHalf (1 - A + v * y) := by
    rw [hL3def]
    exact offSqrtBounds_lower_le (q0 := 1 - A) (v := v) (y := y)
      (ulo := ulo) (uhi := uhi) hulo0 hulohi hv0 hqlo3pos hyb.1 hyb.2
  have hle4 : L4.1 + L4.2 * y ≤ fHalf (2 + v * y) := by
    rw [hL4def]
    exact offSqrtBounds_lower_le (q0 := 2) (v := v) (y := y)
      (ulo := ulo) (uhi := uhi) hulo0 hulohi hv0 hqlo4pos hyb.1 hyb.2
  have hf2pos : 0 < fHalf (1 - c + v * y) := fHalf_pos hA1pos
  have hf3pos : 0 < fHalf (1 - A + v * y) := fHalf_pos hJDpos
  have hf4pos : 0 < fHalf (2 + v * y) := fHalf_pos hJEpos
  have hstep1 : (2 * Real.sqrt v) * (1 - c + v * y) * (L2.1 + L2.2 * y) ≤
      (2 * Real.sqrt v) * (1 - c + v * y) * fHalf (1 - c + v * y) := by
    exact mul_le_mul_of_nonneg_left hle2
      (mul_nonneg (le_of_lt hA0pos) (le_of_lt hA1pos))
  have hstep2 : (2 * Real.sqrt v) * (1 - c + v * y) * (L2.1 + L2.2 * y) *
        (L3.1 + L3.2 * y) ≤
      (2 * Real.sqrt v) * (1 - c + v * y) * fHalf (1 - c + v * y) *
        fHalf (1 - A + v * y) := by
    exact mul_le_mul hstep1 hle3 (le_of_lt hL3pos)
      (mul_nonneg (mul_nonneg (le_of_lt hA0pos) (le_of_lt hA1pos)) (le_of_lt hf2pos))
  have hstep3 : (2 * Real.sqrt v) * (1 - c + v * y) * (L2.1 + L2.2 * y) *
        (L3.1 + L3.2 * y) * (L4.1 + L4.2 * y) ≤
      (2 * Real.sqrt v) * (1 - c + v * y) * fHalf (1 - c + v * y) *
        fHalf (1 - A + v * y) * fHalf (2 + v * y) := by
    exact mul_le_mul hstep2 hle4 (le_of_lt hL4pos)
      (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hA0pos) (le_of_lt hA1pos))
        (le_of_lt hf2pos)) (le_of_lt hf3pos))
  have hgjEq := gjFactor_eq_prod (c := c) (A := A) (R := R) (θ := θ)
    (by rw [← hA1eq]; exact hA1pos)
    (by rw [← hJDval]; exact hJDpos)
    (by rw [← hJEval]; exact hJEpos)
  have heval' : eval4 X4 y =
      (2 * Real.sqrt (R - 1)) * JLreal c R θ *
        (L2.1 + L2.2 * y) * (L3.1 + L3.2 * y) * (L4.1 + L4.2 * y) := by
    rw [heval, hA1eq, hvdef]
  have hA1eqR : 1 - c + (R - 1) * y = JLreal c R θ := by
    rw [hydef]; unfold JLreal; ring
  have hJDeqR : 1 - A + (R - 1) * y = JDreal A R θ := by
    rw [hydef]; unfold JDreal; ring
  have hJEeqR : 2 + (R - 1) * y = JEreal R θ := by
    rw [hydef]; unfold JEreal; ring
  have hstep3' : (2 * Real.sqrt (R - 1)) * JLreal c R θ *
        (L2.1 + L2.2 * y) * (L3.1 + L3.2 * y) * (L4.1 + L4.2 * y) ≤
      (2 * Real.sqrt (R - 1)) * JLreal c R θ * fHalf (JLreal c R θ) *
        fHalf (JDreal A R θ) * fHalf (JEreal R θ) := by
    simpa [hvdef, hA1eqR, hJDeqR, hJEeqR] using hstep3
  refine ⟨?_, ?_⟩
  · calc qval C.1.1 + qval C.2.1.1 * (Real.sin θ ^ 2) +
        qval C.2.2.1.1 * (Real.sin θ ^ 2) ^ 2 +
        qval C.2.2.2.1 * (Real.sin θ ^ 2) ^ 3
      = qval C.1.1 + qval C.2.1.1 * y +
        qval C.2.2.1.1 * y ^ 2 + qval C.2.2.2.1 * y ^ 3 := by rw [hydef]
    _ ≤ eval4 X4 y := hcompact
    _ = (2 * Real.sqrt (R - 1)) * JLreal c R θ *
        (L2.1 + L2.2 * y) * (L3.1 + L3.2 * y) * (L4.1 + L4.2 * y) := heval'
    _ ≤ (2 * Real.sqrt (R - 1)) * JLreal c R θ * fHalf (JLreal c R θ) *
        fHalf (JDreal A R θ) * fHalf (JEreal R θ) := hstep3'
    _ = gjFactor c A R θ := hgjEq.symm
  · simpa [C] using p4ToP3Lower_endpoint_sound (P := JfactorLowerP4 N j cb Ab Rb)
      (X := X4) hP4S'

lemma JfactorUpperP4_eval_ge {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R θ : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R)
    (hcneg : c < -1) (hAle : A < -1) (hR2 : 2 ≤ R) (hRle : R ≤ 5 / 2)
    (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1))) :
    let C := p4ToP3Upper (JfactorUpperP4 N j cb Ab Rb) (yCellBox N j)
    (gjFactor c A R θ ≤
      qval C.1.2 + qval C.2.1.2 * (Real.sin θ ^ 2) +
        qval C.2.2.1.2 * (Real.sin θ ^ 2) ^ 2 +
        qval C.2.2.2.2 * (Real.sin θ ^ 2) ^ 3) ∧
    (Sound C.1 (qval C.1.2) ∧ Sound C.2.1 (qval C.2.1.2) ∧
      Sound C.2.2.1 (qval C.2.2.1.2) ∧ Sound C.2.2.2 (qval C.2.2.2.2)) := by
  intro C
  set y : ℝ := Real.sin θ ^ 2 with hydef
  set yb : QBox := yCellBox N j with hybdef
  set vb : QBox := JvBox Rb with hvbdef
  set qJL : QBox := jlQ0Box cb with hqJLdef
  set qJD : QBox := jdQ0Box Ab with hqJDdef
  set qJE : QBox := jeQ0Box with hqJEdef
  set v : ℝ := R - 1 with hvdef
  set ulo : ℝ := qval yb.1 with hulodef
  set uhi : ℝ := qval yb.2 with huhidef
  have hyb : Sound yb y := by
    rw [hybdef, hydef]
    exact yCellBox_sound hN hj hθ
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hy1 : y ≤ 1 := by rw [hydef]; exact Real.sin_sq_le_one θ
  have hulo0 : 0 ≤ ulo := by rw [hulodef]; exact yCellBox_fst_nonneg N j
  have hyhi0 : 0 ≤ uhi := le_trans hy0 hyb.2
  have hulohi : ulo ≤ uhi := le_trans hyb.1 hyb.2
  have hvS : Sound vb v := by
    rw [hvbdef, hvdef]
    exact qTightBox_sound (JvRaw_sound hR) (by linarith [hR2])
  have hv0 : 0 ≤ v := by linarith [hR2]
  have hvle : v ≤ 3 / 2 := by linarith [hRle]
  have hqJLraw : Sound (jlQ0Box cb) (1 - c) := jlQ0Box_sound hc
  have hqJDraw : Sound (jdQ0Box Ab) (1 - A) := jdQ0Box_sound hA
  have hqJERaw : Sound jeQ0Box (2 : ℝ) := jeQ0Box_sound
  have hqJLS : Sound qJL (1 - c) := by rw [hqJLdef]; exact hqJLraw
  have hqJDS : Sound qJD (1 - A) := by rw [hqJDdef]; exact hqJDraw
  have hqJES : Sound qJE (2 : ℝ) := by rw [hqJEdef]; exact hqJERaw
  have hq0JLge : 1 ≤ 1 - c := by linarith
  have hq0JDge : 1 ≤ 1 - A := by linarith
  have hq0JEge : 1 ≤ (2 : ℝ) := by norm_num
  set U2 : ℝ × ℝ := offUpperCoef (1 - c) v ulo uhi with hU2def
  set U3 : ℝ × ℝ := offUpperCoef (1 - A) v ulo uhi with hU3def
  set U4 : ℝ × ℝ := offUpperCoef (2 : ℝ) v ulo uhi with hU4def
  have hU2S : Sound (offSqrtBounds qJL vb yb).2.2.1 U2.1 ∧
      Sound (offSqrtBounds qJL vb yb).2.2.2 U2.2 := by
    rw [hU2def]
    exact offSqrtBounds_upper_coef_sound hqJLS hvS hq0JLge hv0 hulo0 hyhi0
  have hU3S : Sound (offSqrtBounds qJD vb yb).2.2.1 U3.1 ∧
      Sound (offSqrtBounds qJD vb yb).2.2.2 U3.2 := by
    rw [hU3def]
    exact offSqrtBounds_upper_coef_sound hqJDS hvS hq0JDge hv0 hulo0 hyhi0
  have hU4S : Sound (offSqrtBounds qJE vb yb).2.2.1 U4.1 ∧
      Sound (offSqrtBounds qJE vb yb).2.2.2 U4.2 := by
    rw [hU4def]
    exact offSqrtBounds_upper_coef_sound hqJES hvS hq0JEge hv0 hulo0 hyhi0
  set X0 : P4Real := mkConstP4Real (2 * Real.sqrt v) with hX0def
  set X1 : P4Real := mulAffReal X0 (1 - c) v with hX1def
  set X2 : P4Real := mulAffReal X1 U2.1 U2.2 with hX2def
  set X3 : P4Real := mulAffReal X2 U3.1 U3.2 with hX3def
  set X4 : P4Real := mulAffReal X3 U4.1 U4.2 with hX4def
  set P0 : P4Box := mkConstP4 (boxMul (boxConst 2) (boxSqrtPos vb)) with hP0def
  set P1 : P4Box := mulAffBox P0 qJL vb with hP1def
  set P2 : P4Box := mulAffBox P1 (offSqrtBounds qJL vb yb).2.2.1
    (offSqrtBounds qJL vb yb).2.2.2 with hP2def
  set P3 : P4Box := mulAffBox P2 (offSqrtBounds qJD vb yb).2.2.1
    (offSqrtBounds qJD vb yb).2.2.2 with hP3def
  set P4 : P4Box := mulAffBox P3 (offSqrtBounds qJE vb yb).2.2.1
    (offSqrtBounds qJE vb yb).2.2.2 with hP4def
  have hvbpos : 0 < vb.1 := by rw [hvbdef]; exact qTightBox_lo_pos (JvRaw Rb)
  have hc0S : Sound (boxMul (boxConst 2) (boxSqrtPos vb)) (2 * Real.sqrt v) := by
    have h := boxMul_sound (boxConst_sound 2) (boxSqrtPos_sound hvS hvbpos)
    convert h using 1 <;> ring
  have hP0S : P4Sound P0 X0 := by
    rw [hP0def, hX0def]
    exact mkConstP4_sound hc0S
  have hP1S : P4Sound P1 X1 := by
    rw [hP1def, hX1def]
    exact mulAffBox_sound hP0S hqJLraw hvS
  have hP2S : P4Sound P2 X2 := by
    rw [hP2def, hX2def]
    exact mulAffBox_sound hP1S hU2S.1 hU2S.2
  have hP3S : P4Sound P3 X3 := by
    rw [hP3def, hX3def]
    exact mulAffBox_sound hP2S hU3S.1 hU3S.2
  have hP4S : P4Sound P4 X4 := by
    rw [hP4def, hX4def]
    exact mulAffBox_sound hP3S hU4S.1 hU4S.2
  have hP4defeq : JfactorUpperP4 N j cb Ab Rb = P4 := by
    rw [JfactorUpperP4]
  have hP4S' : P4Sound (JfactorUpperP4 N j cb Ab Rb) X4 := by
    rw [hP4defeq]; exact hP4S
  have hcompact := p4ToP3Upper_eval_ge (P := JfactorUpperP4 N j cb Ab Rb)
    (X := X4) hP4S' hyb hy0
  have hx1 : X1.x4 = 0 := by rw [hX1def]; simp [mulAffReal, X0, mkConstP4Real]
  have hx2 : X2.x4 = 0 := by
    rw [hX2def]
    simp [mulAffReal, X1, X0, mkConstP4Real]
  have hx3 : X3.x4 = 0 := by
    rw [hX3def]
    simp [mulAffReal, X2, X1, X0, mkConstP4Real]
  have heval : eval4 X4 y =
      (2 * Real.sqrt v) * (1 - c + v * y) *
        (U2.1 + U2.2 * y) * (U3.1 + U3.2 * y) * (U4.1 + U4.2 * y) := by
    calc eval4 X4 y = eval4 X3 y * (U4.1 + U4.2 * y) := by
          rw [hX4def]; exact eval4_mulAffReal hx3
      _ = (eval4 X2 y * (U3.1 + U3.2 * y)) * (U4.1 + U4.2 * y) := by
          rw [hX3def, eval4_mulAffReal hx2]
      _ = ((eval4 X1 y * (U2.1 + U2.2 * y)) * (U3.1 + U3.2 * y)) *
            (U4.1 + U4.2 * y) := by
          rw [hX2def, eval4_mulAffReal hx1]
      _ = (((eval4 X0 y * (1 - c + v * y)) * (U2.1 + U2.2 * y)) *
            (U3.1 + U3.2 * y)) * (U4.1 + U4.2 * y) := by
          rw [hX1def, eval4_mulAffReal rfl]
      _ = (2 * Real.sqrt v) * (1 - c + v * y) *
            (U2.1 + U2.2 * y) * (U3.1 + U3.2 * y) * (U4.1 + U4.2 * y) := by
          simp [X0, mkConstP4Real, eval4]
  have hA0pos : 0 < 2 * Real.sqrt v := by
    have : 0 < Real.sqrt v := Real.sqrt_pos.mpr (by linarith [hR2])
    positivity
  have hA1pos : 0 < 1 - c + v * y := by nlinarith [hcneg, hv0, hy0]
  have hA1eq : 1 - c + v * y = JLreal c R θ := by
    rw [hydef, hvdef]; unfold JLreal; ring
  have hJDval : 1 - A + v * y = JDreal A R θ := by
    rw [hydef, hvdef]; unfold JDreal; ring
  have hJEval : 2 + v * y = JEreal R θ := by
    rw [hydef, hvdef]; unfold JEreal; ring
  have hJDpos : 0 < 1 - A + v * y := by nlinarith [hAle, hv0, hy0]
  have hJEpos : 0 < 2 + v * y := by nlinarith [hv0, hy0]
  have hL2pos : 0 < U2.1 + U2.2 * y := by
    rw [hU2def]
    exact offUpperCoef_pos (q0 := 1 - c) (v := v) (y := y) (ulo := ulo) (uhi := uhi)
      hq0JLge hv0 hvle hulo0 hulohi hyb.1 hy1
  have hL3pos : 0 < U3.1 + U3.2 * y := by
    rw [hU3def]
    exact offUpperCoef_pos (q0 := 1 - A) (v := v) (y := y) (ulo := ulo) (uhi := uhi)
      hq0JDge hv0 hvle hulo0 hulohi hyb.1 hy1
  have hL4pos : 0 < U4.1 + U4.2 * y := by
    rw [hU4def]
    exact offUpperCoef_pos (q0 := 2) (v := v) (y := y) (ulo := ulo) (uhi := uhi)
      hq0JEge hv0 hvle hulo0 hulohi hyb.1 hy1
  have hqlo2pos : 0 < 1 - c + v * ulo := by nlinarith [hcneg, hv0, hulo0]
  have hqlo3pos : 0 < 1 - A + v * ulo := by nlinarith [hAle, hv0, hulo0]
  have hqlo4pos : 0 < 2 + v * ulo := by nlinarith [hv0, hulo0]
  have hle2 : fHalf (1 - c + v * y) ≤ U2.1 + U2.2 * y := by
    rw [hU2def]
    exact offSqrtBounds_upper_ge (q0 := 1 - c) (v := v) (y := y)
      (ulo := ulo) (uhi := uhi) hv0 hyb.1 hyb.2 hqlo2pos
  have hle3 : fHalf (1 - A + v * y) ≤ U3.1 + U3.2 * y := by
    rw [hU3def]
    exact offSqrtBounds_upper_ge (q0 := 1 - A) (v := v) (y := y)
      (ulo := ulo) (uhi := uhi) hv0 hyb.1 hyb.2 hqlo3pos
  have hle4 : fHalf (2 + v * y) ≤ U4.1 + U4.2 * y := by
    rw [hU4def]
    exact offSqrtBounds_upper_ge (q0 := 2) (v := v) (y := y)
      (ulo := ulo) (uhi := uhi) hv0 hyb.1 hyb.2 hqlo4pos
  have hf2pos : 0 < fHalf (1 - c + v * y) := fHalf_pos hA1pos
  have hf3pos : 0 < fHalf (1 - A + v * y) := fHalf_pos hJDpos
  have hf4pos : 0 < fHalf (2 + v * y) := fHalf_pos hJEpos
  have hstep1 : (2 * Real.sqrt v) * (1 - c + v * y) * fHalf (1 - c + v * y) ≤
      (2 * Real.sqrt v) * (1 - c + v * y) * (U2.1 + U2.2 * y) := by
    exact mul_le_mul_of_nonneg_left hle2
      (mul_nonneg (le_of_lt hA0pos) (le_of_lt hA1pos))
  have hstep2 : (2 * Real.sqrt v) * (1 - c + v * y) * fHalf (1 - c + v * y) *
        fHalf (1 - A + v * y) ≤
      (2 * Real.sqrt v) * (1 - c + v * y) * (U2.1 + U2.2 * y) *
        (U3.1 + U3.2 * y) := by
    exact mul_le_mul hstep1 hle3 (le_of_lt hf3pos)
      (mul_nonneg (mul_nonneg (le_of_lt hA0pos) (le_of_lt hA1pos)) (le_of_lt hL2pos))
  have hstep3 : (2 * Real.sqrt v) * (1 - c + v * y) * fHalf (1 - c + v * y) *
        fHalf (1 - A + v * y) * fHalf (2 + v * y) ≤
      (2 * Real.sqrt v) * (1 - c + v * y) * (U2.1 + U2.2 * y) *
        (U3.1 + U3.2 * y) * (U4.1 + U4.2 * y) := by
    exact mul_le_mul hstep2 hle4 (le_of_lt hf4pos)
      (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hA0pos) (le_of_lt hA1pos))
        (le_of_lt hL2pos)) (le_of_lt hL3pos))
  have hgjEq := gjFactor_eq_prod (c := c) (A := A) (R := R) (θ := θ)
    (by rw [← hA1eq]; exact hA1pos)
    (by rw [← hJDval]; exact hJDpos)
    (by rw [← hJEval]; exact hJEpos)
  have heval' : eval4 X4 y =
      (2 * Real.sqrt (R - 1)) * (1 - c + (R - 1) * y) *
        (U2.1 + U2.2 * y) * (U3.1 + U3.2 * y) * (U4.1 + U4.2 * y) := by
    rw [heval, hvdef]
  have hA1eqR : 1 - c + (R - 1) * y = JLreal c R θ := by
    rw [hydef]; unfold JLreal; ring
  have hJDeqR : 1 - A + (R - 1) * y = JDreal A R θ := by
    rw [hydef]; unfold JDreal; ring
  have hJEeqR : 2 + (R - 1) * y = JEreal R θ := by
    rw [hydef]; unfold JEreal; ring
  have hstep3' : (2 * Real.sqrt (R - 1)) * JLreal c R θ * fHalf (JLreal c R θ) *
        fHalf (JDreal A R θ) * fHalf (JEreal R θ) ≤
      (2 * Real.sqrt (R - 1)) * JLreal c R θ *
        (U2.1 + U2.2 * y) * (U3.1 + U3.2 * y) * (U4.1 + U4.2 * y) := by
    simpa [hvdef, hA1eqR, hJDeqR, hJEeqR] using hstep3
  refine ⟨?_, ?_⟩
  · calc gjFactor c A R θ
        = (2 * Real.sqrt (R - 1)) * JLreal c R θ * fHalf (JLreal c R θ) *
            fHalf (JDreal A R θ) * fHalf (JEreal R θ) := hgjEq
      _ ≤ (2 * Real.sqrt (R - 1)) * JLreal c R θ *
          (U2.1 + U2.2 * y) * (U3.1 + U3.2 * y) * (U4.1 + U4.2 * y) := hstep3'
      _ = eval4 X4 y := by
          rw [heval', hA1eqR]
      _ ≤ qval C.1.2 + qval C.2.1.2 * (Real.sin θ ^ 2) +
          qval C.2.2.1.2 * (Real.sin θ ^ 2) ^ 2 +
          qval C.2.2.2.2 * (Real.sin θ ^ 2) ^ 3 := by
          rw [hydef]
          exact hcompact
  · simpa [C] using p4ToP3Upper_endpoint_sound (P := JfactorUpperP4 N j cb Ab Rb)
      (X := X4) hP4S'

def JcosAffineCellLow (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  let C := p4ToP3Lower (JfactorLowerP4 N j cb Ab Rb) (yCellBox N j)
  cosPolyBox C.1 C.2.1 C.2.2.1 C.2.2.2 (momentsAt N j)

def JcosAffineCellHigh (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  let C := p4ToP3Upper (JfactorUpperP4 N j cb Ab Rb) (yCellBox N j)
  cosPolyBox C.1 C.2.1 C.2.2.1 C.2.2.2 (momentsAt N j)

def JcosAffineTotalBox (N : Nat) (cb Ab Rb : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (JcosAffineCellLow N j cb Ab Rb).1,
   ∑ j ∈ Finset.range N, (JcosAffineCellHigh N j cb Ab Rb).2)

lemma Js_affine_bounds_of_domain {N : Nat} (hN : 2 ≤ N)
    {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s)
    (hRle : Rbar s ≤ 5 / 2) :
    qval (JcosAffineTotalBox N cb Ab Rb).1 ≤ Js c s ∧
      Js c s ≤ qval (JcosAffineTotalBox N cb Ab Rb).2 := by
  have hAle : Abar s < -1 := lt_trans hAlt hcneg
  have hR1 : 1 < Rbar s := by linarith
  have hp : ∀ θ : ℝ, 1 ≤ Rbar s - 1 ∧ 1 ≤ JLreal c (Rbar s) θ ∧
      1 ≤ JDreal (Abar s) (Rbar s) θ ∧ 1 ≤ JEreal (Rbar s) θ ∧
      1 ≤ JQreal c (Abar s) (Rbar s) θ := by
    intro θ
    exact Jdomain_pos hAlt hcneg hRtwo
  have hcont : ∀ j < N, ContinuousOn
      (fun θ : ℝ => gjGen c (Abar s) (Rbar s) θ)
      (Set.Icc (gridAng N j) (gridAng N (j + 1))) := by
    intro j hj
    apply gjGen_continuousOn
    intro θ _hθ
    exact zero_lt_one.trans_le (hp θ).2.2.2.2
  have hcellLow : ∀ j < N,
      qval (JcosAffineCellLow N j cb Ab Rb).1 ≤
        ∫ θ in (gridAng N j)..(gridAng N (j + 1)), gjGen c (Abar s) (Rbar s) θ := by
    intro j hj
    let C := p4ToP3Lower (JfactorLowerP4 N j cb Ab Rb) (yCellBox N j)
    have hcell_mem : gridAng N j ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)) := by
      refine ⟨le_rfl, ?_⟩
      have h := (cell_grid_basic hN hj).1
      simpa [gridAng] using h
    -- recover the pointwise bound for arbitrary θ in the cell
    have hJfull : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
        (qval C.1.1 + qval C.2.1.1 * (Real.sin θ ^ 2) +
          qval C.2.2.1.1 * (Real.sin θ ^ 2) ^ 2 +
          qval C.2.2.2.1 * (Real.sin θ ^ 2) ^ 3 ≤
          gjFactor c (Abar s) (Rbar s) θ) ∧
        (Sound C.1 (qval C.1.1) ∧ Sound C.2.1 (qval C.2.1.1) ∧
          Sound C.2.2.1 (qval C.2.2.1.1) ∧ Sound C.2.2.2 (qval C.2.2.2.1)) := by
      intro θ hθ
      simpa [C] using JfactorLowerP4_eval_le (N := N) (j := j) hN hj hc hA hR
        hcneg hAle hRtwo hRle hθ
    -- soundness of coefficient boxes (independent of θ)
    have hSnd := (hJfull (gridAng N j) hcell_mem).2
    refine cosPolyCell_lower_sound (N := N) (j := j) hN hj
      hSnd.1 hSnd.2.1 hSnd.2.2.1 hSnd.2.2.2 (hcont j hj) ?_
    intro θ hθ
    have hθ' : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)) := hθ
    have hle := (hJfull θ hθ').1
    have hcos : 0 ≤ Real.cos θ := grid_cos_nonneg hN hj hθ'
    have hmul := mul_le_mul_of_nonneg_right hle hcos
    have heq : qval C.1.1 * Real.cos θ +
        qval C.2.1.1 * (Real.sin θ ^ 2 * Real.cos θ) +
        qval C.2.2.1.1 * (Real.sin θ ^ 4 * Real.cos θ) +
        qval C.2.2.2.1 * (Real.sin θ ^ 6 * Real.cos θ) =
        Real.cos θ * (qval C.1.1 + qval C.2.1.1 * Real.sin θ ^ 2 +
          qval C.2.2.1.1 * (Real.sin θ ^ 2) ^ 2 +
          qval C.2.2.2.1 * (Real.sin θ ^ 2) ^ 3) := by
      ring
    rw [heq, gjGen_eq_cos_mul_factor]
    simpa [mul_comm] using hmul
  have hcellHigh : ∀ j < N,
      (∫ θ in (gridAng N j)..(gridAng N (j + 1)), gjGen c (Abar s) (Rbar s) θ) ≤
        qval (JcosAffineCellHigh N j cb Ab Rb).2 := by
    intro j hj
    let C := p4ToP3Upper (JfactorUpperP4 N j cb Ab Rb) (yCellBox N j)
    have hcell_mem : gridAng N j ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)) := by
      refine ⟨le_rfl, ?_⟩
      have h := (cell_grid_basic hN hj).1
      simpa [gridAng] using h
    have hJfull : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
        (gjFactor c (Abar s) (Rbar s) θ ≤
          qval C.1.2 + qval C.2.1.2 * (Real.sin θ ^ 2) +
            qval C.2.2.1.2 * (Real.sin θ ^ 2) ^ 2 +
            qval C.2.2.2.2 * (Real.sin θ ^ 2) ^ 3) ∧
        (Sound C.1 (qval C.1.2) ∧ Sound C.2.1 (qval C.2.1.2) ∧
          Sound C.2.2.1 (qval C.2.2.1.2) ∧ Sound C.2.2.2 (qval C.2.2.2.2)) := by
      intro θ hθ
      simpa [C] using JfactorUpperP4_eval_ge (N := N) (j := j) hN hj hc hA hR
        hcneg hAle hRtwo hRle hθ
    have hSnd := (hJfull (gridAng N j) hcell_mem).2
    refine cosPolyCell_upper_sound (N := N) (j := j) hN hj
      hSnd.1 hSnd.2.1 hSnd.2.2.1 hSnd.2.2.2 (hcont j hj) ?_
    intro θ hθ
    have hθ' : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)) := hθ
    have hle := (hJfull θ hθ').1
    have hcos : 0 ≤ Real.cos θ := grid_cos_nonneg hN hj hθ'
    have hmul := mul_le_mul_of_nonneg_right hle hcos
    have heq : qval C.1.2 * Real.cos θ +
        qval C.2.1.2 * (Real.sin θ ^ 2 * Real.cos θ) +
        qval C.2.2.1.2 * (Real.sin θ ^ 4 * Real.cos θ) +
        qval C.2.2.2.2 * (Real.sin θ ^ 6 * Real.cos θ) =
        Real.cos θ * (qval C.1.2 + qval C.2.1.2 * Real.sin θ ^ 2 +
          qval C.2.2.1.2 * (Real.sin θ ^ 2) ^ 2 +
          qval C.2.2.2.2 * (Real.sin θ ^ 2) ^ 3) := by
      ring
    rw [heq, gjGen_eq_cos_mul_factor]
    simpa [mul_comm] using hmul
  have hint : ∀ j < N, IntervalIntegrable
      (fun θ : ℝ => gjGen c (Abar s) (Rbar s) θ) volume
      (gridAng N j) (gridAng N (j + 1)) := by
    intro j hj
    have hab : gridAng N j ≤ gridAng N (j + 1) := by
      have h := (cell_grid_basic hN hj).1
      simpa [gridAng] using h
    exact (hcont j hj).intervalIntegrable_of_Icc (μ := volume) hab
  have hg := cellGrid_bounds (N := N) hN
    (lo := fun j => JcosAffineCellLow N j cb Ab Rb)
    (hi := fun j => JcosAffineCellHigh N j cb Ab Rb)
    (f := fun θ => gjGen c (Abar s) (Rbar s) θ)
    hcellLow hcellHigh hint
  have hJs : Js c s = ∫ θ in (0 : ℝ)..(Real.pi / 2), gjGen c (Abar s) (Rbar s) θ := by
    rw [Js_eq_theta c s hAlt hcneg hR1]
    apply intervalIntegral.integral_congr
    intro θ _hθ
    exact gJth_eq_gjGen c s θ
  rw [hJs]
  simpa [JcosAffineTotalBox] using hg

end CD005Interval
