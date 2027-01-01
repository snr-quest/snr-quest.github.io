import IntervalJCos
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

def JQpolyReal (c A R : ℝ) : Poly3Real :=
  let v := R - 1
  let l0 := 1 - c
  let d0 := 1 - A
  let q0 := d0 * 2
  let q1 := d0 * v + v * 2
  let q2 := v * v
  ⟨l0 * q0, l0 * q1 + v * q0, l0 * q2 + v * q1, v * q2⟩

def JQpolyBoxes (cb Ab Rb : QBox) : Poly3Boxes :=
  let v := JvRaw Rb
  let l0 := boxSub (boxConst 1) cb
  let d0 := boxSub (boxConst 1) Ab
  let q0 := boxMul d0 (boxConst 2)
  let q1 := boxAdd (boxMul d0 v) (boxMul v (boxConst 2))
  let q2 := boxMul v v
  ⟨boxMul l0 q0, boxAdd (boxMul l0 q1) (boxMul v q0),
    boxAdd (boxMul l0 q2) (boxMul v q1), boxMul v q2⟩

def eval3Box (P : Poly3Boxes) (y : QBox) : QBox :=
  boxAdd P.c0 (boxMul y (boxAdd P.c1 (boxMul y (boxAdd P.c2 (boxMul P.c3 y)))))

def JQcellSafeBox (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  qTightBox (eval3Box (JQpolyBoxes cb Ab Rb) (yCellBox N j))

def fHalfTangentA (qb : QBox) : ℝ := (3 / 2 : ℝ) * fHalf (qval qb.1)
def fHalfTangentB (qb : QBox) : ℝ := -((1 / 2 : ℝ) * f3Half (qval qb.1))
def fHalfSecantB (qb : QBox) : ℝ :=
  (fHalf (qval qb.2) - fHalf (qval qb.1)) / (qval qb.2 - qval qb.1)
def fHalfSecantA (qb : QBox) : ℝ := fHalf (qval qb.1) - fHalfSecantB qb * qval qb.1

def JdMagLowerReal (N j : Nat) (cb Ab Rb : QBox) (c A R : ℝ) : Poly3Real :=
  affine3Real (fHalfTangentA (JQcellSafeBox N j cb Ab Rb))
    (fHalfTangentB (JQcellSafeBox N j cb Ab Rb)) (JQpolyReal c A R)

def JdMagUpperReal (N j : Nat) (cb Ab Rb : QBox) (c A R : ℝ) : Poly3Real :=
  affine3Real (fHalfSecantA (JQcellSafeBox N j cb Ab Rb))
    (fHalfSecantB (JQcellSafeBox N j cb Ab Rb)) (JQpolyReal c A R)

def JdMagLowerPoly (N j : Nat) (cb Ab Rb : QBox) : Poly3Boxes :=
  let qb := JQcellSafeBox N j cb Ab Rb
  let tf := tangentFHalfBox qb
  affine3Box tf.1 tf.2 (JQpolyBoxes cb Ab Rb)

def JdMagUpperPoly (N j : Nat) (cb Ab Rb : QBox) : Poly3Boxes :=
  let qb := JQcellSafeBox N j cb Ab Rb
  let sf := secantFHalfBox qb
  affine3Box sf.1 sf.2 (JQpolyBoxes cb Ab Rb)

def JdLowPoly (N j : Nat) (cb Ab Rb : QBox) : Poly3Boxes :=
  scale3Box (boxNeg (boxSqrtPos (JvBox Rb))) (JdMagUpperPoly N j cb Ab Rb)

def JdHighPoly (N j : Nat) (cb Ab Rb : QBox) : Poly3Boxes :=
  scale3Box (boxNeg (boxSqrtPos (JvBox Rb))) (JdMagLowerPoly N j cb Ab Rb)

def JdLowReal (N j : Nat) (cb Ab Rb : QBox) (c A R : ℝ) : Poly3Real :=
  scale3Real (-Real.sqrt (R - 1)) (JdMagUpperReal N j cb Ab Rb c A R)

def JdHighReal (N j : Nat) (cb Ab Rb : QBox) (c A R : ℝ) : Poly3Real :=
  scale3Real (-Real.sqrt (R - 1)) (JdMagLowerReal N j cb Ab Rb c A R)

def JdAffineCellLow (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  let P := JdLowPoly N j cb Ab Rb
  cosPolyBox P.c0 P.c1 P.c2 P.c3 (momentsAt N j)

def JdAffineCellHigh (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  let P := JdHighPoly N j cb Ab Rb
  cosPolyBox P.c0 P.c1 P.c2 P.c3 (momentsAt N j)

lemma eval3Box_sound {P : Poly3Boxes} {Q : Poly3Real} {y : QBox} {yv : ℝ}
    (hP : PolySound P Q) (hy : Sound y yv) :
    Sound (eval3Box P y) (eval3 Q yv) := by
  have h3 := boxMul_sound hP.2.2.2 hy
  have h2 := boxAdd_sound hP.2.2.1 h3
  have h2y := boxMul_sound hy h2
  have h1 := boxAdd_sound hP.2.1 h2y
  have h1y := boxMul_sound hy h1
  have h0 := boxAdd_sound hP.1 h1y
  unfold eval3Box
  convert h0 using 1 <;> dsimp [eval3] <;> ring

lemma eval3_JQpolyReal (c A R θ : ℝ) :
    eval3 (JQpolyReal c A R) (Real.sin θ ^ 2) = JQLreal c A R θ := by
  unfold eval3 JQpolyReal JQLreal JLreal JQreal JDreal JEreal
  ring

lemma JQpolyBoxes_sound {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) :
    PolySound (JQpolyBoxes cb Ab Rb) (JQpolyReal c A R) := by
  have hv : Sound (JvRaw Rb) (R - 1) := JvRaw_sound hR
  have hl0 : Sound (boxSub (boxConst 1) cb) (1 - c) := by
    simpa using boxSub_sound (boxConst_sound 1) hc
  have hd0 : Sound (boxSub (boxConst 1) Ab) (1 - A) := by
    simpa using boxSub_sound (boxConst_sound 1) hA
  have hq0 := boxMul_sound hd0 (boxConst_sound 2)
  have hq1 := boxAdd_sound (boxMul_sound hd0 hv) (boxMul_sound hv (boxConst_sound 2))
  have hq2 := boxMul_sound hv hv
  have h0 := boxMul_sound hl0 hq0
  have h1 := boxAdd_sound (boxMul_sound hl0 hq1) (boxMul_sound hv hq0)
  have h2 := boxAdd_sound (boxMul_sound hl0 hq2) (boxMul_sound hv hq1)
  have h3 := boxMul_sound hv hq2
  exact ⟨h0, h1, h2, h3⟩

lemma JQcellSafeBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R θ : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R)
    (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)))
    (hLQ : 1 ≤ JQLreal c A R θ) :
    Sound (JQcellSafeBox N j cb Ab Rb) (JQLreal c A R θ) := by
  have hy : Sound (yCellBox N j) (Real.sin θ ^ 2) := by
    apply yCellBox_sound hN hj
    simpa [gridAng] using hθ
  have hraw := eval3Box_sound (JQpolyBoxes_sound hc hA hR) hy
  rw [eval3_JQpolyReal] at hraw
  simpa [JQcellSafeBox] using qTightBox_sound hraw hLQ

lemma JdMagLowerPoly_sound {N j : Nat} {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) :
    PolySound (JdMagLowerPoly N j cb Ab Rb) (JdMagLowerReal N j cb Ab Rb c A R) := by
  have hcoef := tangentFHalfBox_sound (qb := JQcellSafeBox N j cb Ab Rb) (qTightBox_lo_pos _)
  have h := affine3Box_sound hcoef.1 hcoef.2 (JQpolyBoxes_sound hc hA hR)
  simpa [JdMagLowerPoly, JdMagLowerReal, fHalfTangentA, fHalfTangentB] using h

lemma JdMagUpperPoly_sound {N j : Nat} {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) :
    PolySound (JdMagUpperPoly N j cb Ab Rb) (JdMagUpperReal N j cb Ab Rb c A R) := by
  let qb := JQcellSafeBox N j cb Ab Rb
  have hlt : qb.1 < qb.2 := qTightBox_lt _
  have hpos1 : 0 < qb.1 := qTightBox_lo_pos _
  have hpos2 : 0 < qb.2 := lt_trans hpos1 hlt
  have hcoef := secantFHalfBox_sound (qb := qb) hpos1 hpos2 hlt
  have h := affine3Box_sound hcoef.1 hcoef.2 (JQpolyBoxes_sound hc hA hR)
  simpa [JdMagUpperPoly, JdMagUpperReal, fHalfSecantA, fHalfSecantB, qb] using h

lemma JdLowPoly_sound {N j : Nat} {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) (hv : 1 ≤ R - 1) :
    PolySound (JdLowPoly N j cb Ab Rb) (JdLowReal N j cb Ab Rb c A R) := by
  have hvbox : Sound (JvBox Rb) (R - 1) := qTightBox_sound (JvRaw_sound hR) hv
  have hsqrt : Sound (boxSqrtPos (JvBox Rb)) (Real.sqrt (R - 1)) :=
    boxSqrtPos_sound hvbox (qTightBox_lo_pos _)
  have h := scale3Box_sound (boxNeg_sound hsqrt) (JdMagUpperPoly_sound (N := N) (j := j) hc hA hR)
  simpa [JdLowPoly, JdLowReal] using h

lemma JdHighPoly_sound {N j : Nat} {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) (hv : 1 ≤ R - 1) :
    PolySound (JdHighPoly N j cb Ab Rb) (JdHighReal N j cb Ab Rb c A R) := by
  have hvbox : Sound (JvBox Rb) (R - 1) := qTightBox_sound (JvRaw_sound hR) hv
  have hsqrt : Sound (boxSqrtPos (JvBox Rb)) (Real.sqrt (R - 1)) :=
    boxSqrtPos_sound hvbox (qTightBox_lo_pos _)
  have h := scale3Box_sound (boxNeg_sound hsqrt) (JdMagLowerPoly_sound (N := N) (j := j) hc hA hR)
  simpa [JdHighPoly, JdHighReal] using h

lemma eval3_JdMagLowerReal (N j : Nat) (cb Ab Rb : QBox) (c A R θ : ℝ) :
    eval3 (JdMagLowerReal N j cb Ab Rb c A R) (Real.sin θ ^ 2) =
      fHalfTangentA (JQcellSafeBox N j cb Ab Rb) +
        fHalfTangentB (JQcellSafeBox N j cb Ab Rb) * JQLreal c A R θ := by
  unfold JdMagLowerReal
  rw [eval3_affine3Real, eval3_JQpolyReal]

lemma eval3_JdMagUpperReal (N j : Nat) (cb Ab Rb : QBox) (c A R θ : ℝ) :
    eval3 (JdMagUpperReal N j cb Ab Rb c A R) (Real.sin θ ^ 2) =
      fHalfSecantA (JQcellSafeBox N j cb Ab Rb) +
        fHalfSecantB (JQcellSafeBox N j cb Ab Rb) * JQLreal c A R θ := by
  unfold JdMagUpperReal
  rw [eval3_affine3Real, eval3_JQpolyReal]

lemma eval3_JdLowReal (N j : Nat) (cb Ab Rb : QBox) (c A R θ : ℝ) :
    eval3 (JdLowReal N j cb Ab Rb c A R) (Real.sin θ ^ 2) =
      -Real.sqrt (R - 1) * (fHalfSecantA (JQcellSafeBox N j cb Ab Rb) +
        fHalfSecantB (JQcellSafeBox N j cb Ab Rb) * JQLreal c A R θ) := by
  unfold JdLowReal
  rw [eval3_scale3Real, eval3_JdMagUpperReal]

lemma eval3_JdHighReal (N j : Nat) (cb Ab Rb : QBox) (c A R θ : ℝ) :
    eval3 (JdHighReal N j cb Ab Rb c A R) (Real.sin θ ^ 2) =
      -Real.sqrt (R - 1) * (fHalfTangentA (JQcellSafeBox N j cb Ab Rb) +
        fHalfTangentB (JQcellSafeBox N j cb Ab Rb) * JQLreal c A R θ) := by
  unfold JdHighReal
  rw [eval3_scale3Real, eval3_JdMagLowerReal]

lemma JdAffineCellLow_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) (hv : 1 ≤ R - 1)
    (hpos : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), 1 ≤ JQLreal c A R θ) :
    qval (JdAffineCellLow N j cb Ab Rb).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), gjcGen c A R θ := by
  have hP := JdLowPoly_sound (N := N) (j := j) hc hA hR hv
  have hf : ContinuousOn (fun θ : ℝ => gjcGen c A R θ)
      (Set.Icc (gridAng N j) (gridAng N (j + 1))) := by
    apply gjcGen_continuousOn
    intro θ hθ
    exact zero_lt_one.trans_le (hpos θ hθ)
  unfold JdAffineCellLow
  apply cosPolyCell_lower_sound hN hj hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 hf
  intro θ hθ
  let qb := JQcellSafeBox N j cb Ab Rb
  have hqmem : Sound qb (JQLreal c A R θ) := by
    apply JQcellSafeBox_sound hN hj hc hA hR (by simpa [gridAng] using hθ)
    exact hpos θ hθ
  have hlt : qb.1 < qb.2 := qTightBox_lt _
  have hpos1 : 0 < qb.1 := qTightBox_lo_pos _
  have hpos2 : 0 < qb.2 := lt_trans hpos1 hlt
  have hqlpos : 0 < qval qb.1 := by
    unfold qval
    exact div_pos (by exact_mod_cast hpos1) RSCALE_pos
  have hqhpos : 0 < qval qb.2 := by
    unfold qval
    exact div_pos (by exact_mod_cast hpos2) RSCALE_pos
  have hlt_real : qval qb.1 < qval qb.2 := by
    unfold qval
    exact div_lt_div_of_pos_right (by exact_mod_cast hlt) RSCALE_pos
  have hsec := secant_fHalf_upper (ql := qval qb.1) (qh := qval qb.2)
    (q := JQLreal c A R θ) hqlpos hqhpos hqmem.1 hqmem.2 hlt_real
  have hsec' : fHalf (JQLreal c A R θ) ≤
      fHalfSecantA qb + fHalfSecantB qb * JQLreal c A R θ := by
    convert hsec using 1 <;> simp [fHalfSecantA, fHalfSecantB, qb] <;> ring
  have hcos := grid_cos_nonneg hN hj hθ
  have hmul := mul_le_mul_of_nonneg_left hsec'
    (mul_nonneg (Real.sqrt_nonneg (R - 1)) hcos)
  have heq : (JdLowReal N j cb Ab Rb c A R).x0 * Real.cos θ +
      (JdLowReal N j cb Ab Rb c A R).x1 * (Real.sin θ ^ 2 * Real.cos θ) +
      (JdLowReal N j cb Ab Rb c A R).x2 * (Real.sin θ ^ 4 * Real.cos θ) +
      (JdLowReal N j cb Ab Rb c A R).x3 * (Real.sin θ ^ 6 * Real.cos θ) =
      eval3 (JdLowReal N j cb Ab Rb c A R) (Real.sin θ ^ 2) * Real.cos θ := by
    unfold eval3
    ring
  rw [heq, eval3_JdLowReal]
  have hactual : gjcGen c A R θ =
      -(Real.sqrt (R - 1) * Real.cos θ * fHalf (JQLreal c A R θ)) := by
    unfold gjcGen fHalf
    ring
  rw [hactual]
  convert neg_le_neg hmul using 1 <;> ring

lemma JdAffineCellHigh_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) (hv : 1 ≤ R - 1)
    (hpos : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), 1 ≤ JQLreal c A R θ) :
    (∫ θ in (gridAng N j)..(gridAng N (j + 1)), gjcGen c A R θ) ≤
      qval (JdAffineCellHigh N j cb Ab Rb).2 := by
  have hP := JdHighPoly_sound (N := N) (j := j) hc hA hR hv
  have hf : ContinuousOn (fun θ : ℝ => gjcGen c A R θ)
      (Set.Icc (gridAng N j) (gridAng N (j + 1))) := by
    apply gjcGen_continuousOn
    intro θ hθ
    exact zero_lt_one.trans_le (hpos θ hθ)
  unfold JdAffineCellHigh
  apply cosPolyCell_upper_sound hN hj hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 hf
  intro θ hθ
  let qb := JQcellSafeBox N j cb Ab Rb
  have hqmem : Sound qb (JQLreal c A R θ) := by
    apply JQcellSafeBox_sound hN hj hc hA hR (by simpa [gridAng] using hθ)
    exact hpos θ hθ
  have hlt : qb.1 < qb.2 := qTightBox_lt _
  have hpos1 : 0 < qb.1 := qTightBox_lo_pos _
  have hqlpos : 0 < qval qb.1 := by
    unfold qval
    exact div_pos (by exact_mod_cast hpos1) RSCALE_pos
  have hqle_real : qval qb.1 ≤ qval qb.2 := qval_mono hlt.le
  have htan := tangent_fHalf_lower (ql := qval qb.1) (qh := qval qb.2)
    (m := qval qb.1) (q := JQLreal c A R θ) hqlpos (le_refl _) hqle_real hqmem.1 hqmem.2
  have htan' : fHalfTangentA qb + fHalfTangentB qb * JQLreal c A R θ ≤
      fHalf (JQLreal c A R θ) := by
    convert htan using 1 <;> simp [fHalfTangentA, fHalfTangentB, qb] <;> ring
  have hcos := grid_cos_nonneg hN hj hθ
  have hmul := mul_le_mul_of_nonneg_left htan'
    (mul_nonneg (Real.sqrt_nonneg (R - 1)) hcos)
  have heq : (JdHighReal N j cb Ab Rb c A R).x0 * Real.cos θ +
      (JdHighReal N j cb Ab Rb c A R).x1 * (Real.sin θ ^ 2 * Real.cos θ) +
      (JdHighReal N j cb Ab Rb c A R).x2 * (Real.sin θ ^ 4 * Real.cos θ) +
      (JdHighReal N j cb Ab Rb c A R).x3 * (Real.sin θ ^ 6 * Real.cos θ) =
      eval3 (JdHighReal N j cb Ab Rb c A R) (Real.sin θ ^ 2) * Real.cos θ := by
    unfold eval3
    ring
  rw [heq, eval3_JdHighReal]
  have hactual : gjcGen c A R θ =
      -(Real.sqrt (R - 1) * Real.cos θ * fHalf (JQLreal c A R θ)) := by
    unfold gjcGen fHalf
    ring
  rw [hactual]
  convert neg_le_neg hmul using 1 <;> ring

def JdAffineTotalBox (N : Nat) (cb Ab Rb : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (JdAffineCellLow N j cb Ab Rb).1,
   ∑ j ∈ Finset.range N, (JdAffineCellHigh N j cb Ab Rb).2)

lemma JsDeriv_affine_bounds_of_domain {N : Nat} (hN : 2 ≤ N)
    {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s) :
    qval (JdAffineTotalBox N cb Ab Rb).1 ≤ JsDeriv c s ∧
      JsDeriv c s ≤ qval (JdAffineTotalBox N cb Ab Rb).2 := by
  have hp : ∀ θ : ℝ, 1 ≤ Rbar s - 1 ∧ 1 ≤ JLreal c (Rbar s) θ ∧
      1 ≤ JDreal (Abar s) (Rbar s) θ ∧ 1 ≤ JEreal (Rbar s) θ ∧
      1 ≤ JQreal c (Abar s) (Rbar s) θ := by
    intro θ
    exact Jdomain_pos hAlt hcneg hRtwo
  have hQL : ∀ θ : ℝ, 1 ≤ JQLreal c (Abar s) (Rbar s) θ := by
    intro θ
    exact JQLdomain_pos hAlt hcneg hRtwo
  have hg := cellGrid_bounds hN (lo := fun j => JdAffineCellLow N j cb Ab Rb)
    (hi := fun j => JdAffineCellHigh N j cb Ab Rb)
    (f := fun θ => gjcGen c (Abar s) (Rbar s) θ)
    (by
      intro j hj
      apply JdAffineCellLow_sound hN hj hc hA hR (hp 0).1
      intro θ hθ
      exact hQL θ)
    (by
      intro j hj
      apply JdAffineCellHigh_sound hN hj hc hA hR (hp 0).1
      intro θ hθ
      exact hQL θ)
    (by
      intro j hj
      have hab : gridAng N j ≤ gridAng N (j + 1) := by
        have h := (cell_grid_basic hN hj).1
        simpa [gridAng] using h
      have hQpos : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
          0 < JQLreal c (Abar s) (Rbar s) θ := by
        intro θ hθ
        exact zero_lt_one.trans_le (hQL θ)
      exact (gjcGen_continuousOn hQpos).intervalIntegrable_of_Icc (μ := volume) hab)
  have hJs : JsDeriv c s =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), gjcGen c (Abar s) (Rbar s) θ := by
    unfold JsDeriv
    apply intervalIntegral.integral_congr
    intro θ _
    exact gJc_eq_gjcGen c s θ
  rw [hJs]
  exact hg

end CD005Interval
