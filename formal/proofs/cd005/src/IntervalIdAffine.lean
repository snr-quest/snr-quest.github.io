import IntervalPoly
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

def IdAffineCellLow (N j : Nat) (cb Ab : QBox) : QBox :=
  let qb := I_cellQBox N j cb Ab
  let qq := QI_poly cb Ab
  let sf := secantFHalfBox qb
  let cc := I_polyAffine (boxConst (-1)) qq.1 qq.2.1 qq.2.2 sf.1 sf.2
  poly012Box cc.1 cc.2.1 cc.2.2 (momentsAt N j)

def IdAffineCellHigh (N j : Nat) (cb Ab : QBox) : QBox :=
  let qb := I_cellQBox N j cb Ab
  let qq := QI_poly cb Ab
  let tf := tangentFHalfBox qb
  let cc := I_polyAffine (boxConst (-1)) qq.1 qq.2.1 qq.2.2 tf.1 tf.2
  poly012Box cc.1 cc.2.1 cc.2.2 (momentsAt N j)

lemma IdAffineCellLow_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab : QBox} {c A : ℝ} (hc : Sound cb c) (hA : Sound Ab A)
    (hpos : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), 1 ≤ Qreal c A θ) :
    qval (IdAffineCellLow N j cb Ab).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), giDerivGen c A θ := by
  have hqbox : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      Sound (I_cellQBox N j cb Ab) (Qreal c A θ) := by
    intro θ hθ
    have hy : Sound (yCellBox N j) (Real.sin θ ^ 2) := by
      apply yCellBox_sound hN hj
      simpa [gridAng] using hθ
    have hqraw : Sound (QI_cell cb Ab (yCellBox N j)) (Qreal c A θ) := by
      simpa [Qreal] using QI_cell_sound hc hA hy
    simpa [I_cellQBox] using qSafeBox_sound hqraw (hpos θ hθ)
  let qb := I_cellQBox N j cb Ab
  have hlt : qb.1 < qb.2 := qSafeBox_lt _
  have hposint : 0 < qb.1 := qSafeBox_lo_pos _
  have hpos2 : 0 < qb.2 := lt_trans hposint hlt
  have hqlpos : 0 < qval qb.1 := by
    unfold qval
    exact div_pos (by exact_mod_cast hposint) RSCALE_pos
  have hqhpos : 0 < qval qb.2 := by
    unfold qval
    exact div_pos (by exact_mod_cast hpos2) RSCALE_pos
  have hlt_real : qval qb.1 < qval qb.2 := by
    unfold qval
    exact div_lt_div_of_pos_right (by exact_mod_cast hlt) RSCALE_pos
  let B0 : ℝ := (fHalf (qval qb.2) - fHalf (qval qb.1)) / (qval qb.2 - qval qb.1)
  let A0 : ℝ := fHalf (qval qb.1) - B0 * qval qb.1
  have hscoef := secantFHalfBox_sound (qb := qb) hposint hpos2 hlt
  have hA0 : Sound (secantFHalfBox qb).1 A0 := hscoef.1
  have hB0 : Sound (secantFHalfBox qb).2 B0 := hscoef.2
  have hpoly := QI_poly_sound hc hA
  have h2d : Sound (boxConst (-1)) (-1 : ℝ) := boxConst_sound _
  let cc := I_polyAffine (boxConst (-1)) (QI_poly cb Ab).1 (QI_poly cb Ab).2.1
    (QI_poly cb Ab).2.2 (secantFHalfBox qb).1 (secantFHalfBox qb).2
  let d0 : ℝ := (-1) * (A0 + B0 * ((c - A) * (1 - c)))
  let d1 : ℝ := (-1) * (B0 * ((-1 - c) * (1 - 2 * c + A)))
  let d2 : ℝ := (-1) * (B0 * (-(-1 - c) ^ 2))
  have hcc : Sound cc.1 d0 ∧ Sound cc.2.1 d1 ∧ Sound cc.2.2 d2 := by
    simpa [cc, d0, d1, d2] using
      (I_polyAffine_sound h2d hpoly.1 hpoly.2.1 hpoly.2.2 hA0 hB0)
  have hf : ContinuousOn (fun θ : ℝ => giDerivGen c A θ)
      (Set.Icc (gridAng N j) (gridAng N (j + 1))) := giDerivGen_continuousOn hpos
  unfold IdAffineCellLow
  apply poly012Cell_lower_sound hN hj hcc.1 hcc.2.1 hcc.2.2 hf
  intro θ hθ
  have hqmem := hqbox θ hθ
  have hsec := secant_fHalf_upper (ql := qval qb.1) (qh := qval qb.2)
    (q := Qreal c A θ) hqlpos hqhpos hqmem.1 hqmem.2 hlt_real
  have hactual : giDerivGen c A θ = -fHalf (Qreal c A θ) := by
    unfold giDerivGen fHalf
    ring
  change d0 + d1 * Real.sin θ ^ 2 + d2 * Real.sin θ ^ 4 ≤ giDerivGen c A θ
  have heq : d0 + d1 * Real.sin θ ^ 2 + d2 * Real.sin θ ^ 4 =
      -(A0 + B0 * Qreal c A θ) := by
    dsimp [d0, d1, d2]
    rw [Qreal_eq_poly]
    ring
  rw [heq, hactual]
  exact neg_le_neg hsec

lemma IdAffineCellHigh_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab : QBox} {c A : ℝ} (hc : Sound cb c) (hA : Sound Ab A)
    (hpos : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), 1 ≤ Qreal c A θ) :
    (∫ θ in (gridAng N j)..(gridAng N (j + 1)), giDerivGen c A θ) ≤
      qval (IdAffineCellHigh N j cb Ab).2 := by
  have hqbox : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      Sound (I_cellQBox N j cb Ab) (Qreal c A θ) := by
    intro θ hθ
    have hy : Sound (yCellBox N j) (Real.sin θ ^ 2) := by
      apply yCellBox_sound hN hj
      simpa [gridAng] using hθ
    have hqraw : Sound (QI_cell cb Ab (yCellBox N j)) (Qreal c A θ) := by
      simpa [Qreal] using QI_cell_sound hc hA hy
    simpa [I_cellQBox] using qSafeBox_sound hqraw (hpos θ hθ)
  let qb := I_cellQBox N j cb Ab
  have hlt : qb.1 < qb.2 := qSafeBox_lt _
  have hposint : 0 < qb.1 := qSafeBox_lo_pos _
  have hqlpos : 0 < qval qb.1 := by
    unfold qval
    exact div_pos (by exact_mod_cast hposint) RSCALE_pos
  have hqle_real : qval qb.1 ≤ qval qb.2 := qval_mono hlt.le
  have htcoef := tangentFHalfBox_sound (qb := qb) hposint
  let A0 : ℝ := (3 / 2 : ℝ) * fHalf (qval qb.1)
  let B0 : ℝ := -((1 / 2 : ℝ) * f3Half (qval qb.1))
  have hA0 : Sound (tangentFHalfBox qb).1 A0 := htcoef.1
  have hB0 : Sound (tangentFHalfBox qb).2 B0 := htcoef.2
  have hpoly := QI_poly_sound hc hA
  have h2d : Sound (boxConst (-1)) (-1 : ℝ) := boxConst_sound _
  let cc := I_polyAffine (boxConst (-1)) (QI_poly cb Ab).1 (QI_poly cb Ab).2.1
    (QI_poly cb Ab).2.2 (tangentFHalfBox qb).1 (tangentFHalfBox qb).2
  let d0 : ℝ := (-1) * (A0 + B0 * ((c - A) * (1 - c)))
  let d1 : ℝ := (-1) * (B0 * ((-1 - c) * (1 - 2 * c + A)))
  let d2 : ℝ := (-1) * (B0 * (-(-1 - c) ^ 2))
  have hcc : Sound cc.1 d0 ∧ Sound cc.2.1 d1 ∧ Sound cc.2.2 d2 := by
    simpa [cc, d0, d1, d2] using
      (I_polyAffine_sound h2d hpoly.1 hpoly.2.1 hpoly.2.2 hA0 hB0)
  have hf : ContinuousOn (fun θ : ℝ => giDerivGen c A θ)
      (Set.Icc (gridAng N j) (gridAng N (j + 1))) := giDerivGen_continuousOn hpos
  unfold IdAffineCellHigh
  apply poly012Cell_upper_sound hN hj hcc.1 hcc.2.1 hcc.2.2 hf
  intro θ hθ
  have hqmem := hqbox θ hθ
  have htan := tangent_fHalf_lower (ql := qval qb.1) (qh := qval qb.2)
    (m := qval qb.1) (q := Qreal c A θ) hqlpos (le_refl _) hqle_real hqmem.1 hqmem.2
  have hactual : giDerivGen c A θ = -fHalf (Qreal c A θ) := by
    unfold giDerivGen fHalf
    ring
  change giDerivGen c A θ ≤ d0 + d1 * Real.sin θ ^ 2 + d2 * Real.sin θ ^ 4
  have heq : d0 + d1 * Real.sin θ ^ 2 + d2 * Real.sin θ ^ 4 =
      -(A0 + B0 * Qreal c A θ) := by
    dsimp [d0, d1, d2]
    rw [Qreal_eq_poly]
    ring
  rw [heq, hactual]
  exact neg_le_neg htan

def IdAffineTotalBox (N : Nat) (cb Ab : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (IdAffineCellLow N j cb Ab).1,
   ∑ j ∈ Finset.range N, (IdAffineCellHigh N j cb Ab).2)

lemma IsDeriv_affine_bounds {N : Nat} (hN : 2 ≤ N) {cb Ab : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s))
    (hQge : ∀ j < N, ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      1 ≤ Qreal c (Abar s) θ) :
    qval (IdAffineTotalBox N cb Ab).1 ≤ IsDeriv c s ∧
      IsDeriv c s ≤ qval (IdAffineTotalBox N cb Ab).2 := by
  have hg := cellGrid_bounds hN (lo := fun j => IdAffineCellLow N j cb Ab)
    (hi := fun j => IdAffineCellHigh N j cb Ab) (f := fun θ => giDerivGen c (Abar s) θ)
    (by intro j hj; exact IdAffineCellLow_sound hN hj hc hA (hQge j hj))
    (by intro j hj; exact IdAffineCellHigh_sound hN hj hc hA (hQge j hj))
    (by
      intro j hj
      have hab : gridAng N j ≤ gridAng N (j + 1) := by
        have h := (cell_grid_basic hN hj).1
        simpa [gridAng] using h
      exact (giDerivGen_continuousOn (hQge j hj)).intervalIntegrable_of_Icc
        (μ := volume) hab)
  have hIs : IsDeriv c s = ∫ θ in (0 : ℝ)..(Real.pi / 2), giDerivGen c (Abar s) θ := by
    unfold IsDeriv
    apply intervalIntegral.integral_congr
    intro θ _
    exact gIp_eq_giDerivGen c s θ
  rw [hIs]
  exact hg

lemma IsDeriv_affine_bounds_of_box {N : Nat} (hN : 2 ≤ N) {cb Ab : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hcneg : c < -1)
    (hca : 1 ≤ qval cb.1 - qval Ab.2) :
    qval (IdAffineTotalBox N cb Ab).1 ≤ IsDeriv c s ∧
      IsDeriv c s ≤ qval (IdAffineTotalBox N cb Ab).2 := by
  apply IsDeriv_affine_bounds hN hc hA
  intro j hj θ hθ
  exact Qreal_ge_one hc hA hcneg hca θ

end CD005Interval
