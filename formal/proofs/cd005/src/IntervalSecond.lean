import IntervalJDeriv
import SecondDeriv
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

def QIcGenY (c A y : ℝ) : ℝ :=
  (1 - y) * ((1 - c - (-1 - c) * y) - (c - A + (-1 - c) * y))

def giSecondGen (c A θ : ℝ) : ℝ :=
  QIcGenY c A (Real.sin θ ^ 2) / (2 * (Real.sqrt (Qreal c A θ)) ^ 3)

def gjSecondGen (c A R θ : ℝ) : ℝ :=
  (Real.sqrt (R - 1) * Real.cos θ * (-JQreal c A R θ)) /
    (2 * (Real.sqrt (JQLreal c A R θ)) ^ 3)

def QIcBox (cb Ab yb : QBox) : QBox :=
  let d := boxSub (boxConst (-1)) cb
  let tA := boxAdd (boxSub cb Ab) (boxMul d yb)
  let opos := boxSub (boxSub (boxConst 1) cb) (boxMul d yb)
  boxMul (boxSub (boxConst 1) yb) (boxSub opos tA)

def den3Box (qb : QBox) : QBox :=
  qTightBox (boxMul (boxConst 2) (powBox (boxSqrtPos qb) 3))

def invDen3Box (qb : QBox) : QBox := boxInvPos (den3Box qb)

def IppCellBox (N j : Nat) (cb Ab : QBox) : QBox :=
  boxMul (QIcBox cb Ab (yCellBox N j)) (invDen3Box (I_cellQBox N j cb Ab))

def JppNumBox (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxMul (JdNumBox N j Rb) (boxNeg (JqBox cb Ab Rb (yCellBox N j)))

def JppCellBox (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxMul (JppNumBox N j cb Ab Rb) (invDen3Box (JqLBox cb Ab Rb (yCellBox N j)))

lemma QIc_eq_QIcGenY (c s θ : ℝ) :
    QIc c s θ = QIcGenY c (Abar s) (Real.sin θ ^ 2) := by
  have hsin : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  have hfac : 2 + (-1 - c) * Real.cos θ ^ 2 =
      1 - c - (-1 - c) * Real.sin θ ^ 2 := by
    have h1 : (2 + (-1 - c) * Real.cos θ ^ 2) -
        (1 - c - (-1 - c) * Real.sin θ ^ 2) =
        (-1 - c) * (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) := by ring
    rw [hsin] at h1
    linarith
  unfold QIc QIcGenY
  rw [hcos]
  ring

lemma QJ_eq_JQLreal (c s θ : ℝ) : QJ c s θ = JQLreal c (Abar s) (Rbar s) θ := by
  rfl

lemma QJc_eq_neg_JQreal (c s θ : ℝ) :
    QJc c s θ = -JQreal c (Abar s) (Rbar s) θ := by
  unfold QJc JQreal JDreal JEreal
  ring

lemma gIpp_eq_giSecondGen (c s θ : ℝ) : gIpp c s θ = giSecondGen c (Abar s) θ := by
  unfold gIpp giSecondGen
  rw [QI_eq_Qreal, QIc_eq_QIcGenY]

lemma gJpp_eq_gjSecondGen (c s θ : ℝ) :
    gJpp c s θ = gjSecondGen c (Abar s) (Rbar s) θ := by
  unfold gJpp gjSecondGen
  rw [QJ_eq_JQLreal, QJc_eq_neg_JQreal]

lemma QIcBox_sound {cb Ab yb : QBox} {c A y : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hy : Sound yb y) :
    Sound (QIcBox cb Ab yb) (QIcGenY c A y) := by
  have hd : Sound (boxSub (boxConst (-1)) cb) (-1 - c) := by
    have h := boxSub_sound (boxConst_sound (-1)) hc
    convert h using 1 <;> ring
  have htA := boxAdd_sound (boxSub_sound hc hA) (boxMul_sound hd hy)
  have hop := boxSub_sound (boxSub_sound (boxConst_sound 1) hc) (boxMul_sound hd hy)
  have hcos := boxSub_sound (boxConst_sound 1) hy
  have h := boxMul_sound hcos (boxSub_sound hop htA)
  dsimp [QIcBox, QIcGenY]
  convert h using 1 <;> ring

lemma invDen3Box_sound {qb : QBox} {q : ℝ}
    (hq : Sound qb q) (hpos : 0 < qb.1) (hq1 : 1 ≤ q) :
    Sound (invDen3Box qb) (1 / (2 * (Real.sqrt q) ^ 3)) := by
  have hs : Sound (boxSqrtPos qb) (Real.sqrt q) := boxSqrtPos_sound hq hpos
  have hp : Sound (powBox (boxSqrtPos qb) 3) ((Real.sqrt q) ^ 3) := powBox_sound hs 3
  have hd : Sound (boxMul (boxConst 2) (powBox (boxSqrtPos qb) 3))
      (2 * (Real.sqrt q) ^ 3) := by
    simpa using boxMul_sound (boxConst_sound 2) hp
  have hsqrt : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq1
  have hden : 1 ≤ 2 * (Real.sqrt q) ^ 3 := by
    have := one_le_pow₀ hsqrt (n := 3)
    linarith
  have hsafe : Sound (den3Box qb) (2 * (Real.sqrt q) ^ 3) :=
    qTightBox_sound hd hden
  have hi := boxInvPos_sound hsafe (qTightBox_lo_pos _)
  simpa [invDen3Box] using hi

lemma IppCellBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab : QBox} {c A θ : ℝ} (hc : Sound cb c) (hA : Sound Ab A)
    (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)))
    (hQ : 1 ≤ Qreal c A θ) :
    Sound (IppCellBox N j cb Ab) (giSecondGen c A θ) := by
  have hy : Sound (yCellBox N j) (Real.sin θ ^ 2) := by
    apply yCellBox_sound hN hj
    simpa [gridAng] using hθ
  have hqraw : Sound (QI_cell cb Ab (yCellBox N j)) (Qreal c A θ) := by
    simpa [Qreal] using QI_cell_sound hc hA hy
  have hqbox : Sound (I_cellQBox N j cb Ab) (Qreal c A θ) := by
    simpa [I_cellQBox] using qSafeBox_sound hqraw hQ
  have hnum : Sound (QIcBox cb Ab (yCellBox N j))
      (QIcGenY c A (Real.sin θ ^ 2)) := QIcBox_sound hc hA hy
  have hinv : Sound (invDen3Box (I_cellQBox N j cb Ab))
      (1 / (2 * (Real.sqrt (Qreal c A θ)) ^ 3)) :=
    invDen3Box_sound hqbox (qTightBox_lo_pos _) hQ
  have h := boxMul_sound hnum hinv
  simpa [IppCellBox, giSecondGen, div_eq_mul_inv, one_div] using h

lemma giSecondGen_continuousOn {c A a b : ℝ}
    (hQ : ∀ θ ∈ Set.Icc a b, 1 ≤ Qreal c A θ) :
    ContinuousOn (fun θ : ℝ => giSecondGen c A θ) (Set.Icc a b) := by
  have hnum : Continuous (fun θ : ℝ => QIcGenY c A (Real.sin θ ^ 2)) := by
    unfold QIcGenY
    fun_prop
  have hQcont : Continuous (fun θ : ℝ => Qreal c A θ) := by
    unfold Qreal
    fun_prop
  have hden : Continuous (fun θ : ℝ => 2 * (Real.sqrt (Qreal c A θ)) ^ 3) :=
    continuous_const.mul (hQcont.sqrt.pow 3)
  have hne : ∀ θ ∈ Set.Icc a b, 2 * (Real.sqrt (Qreal c A θ)) ^ 3 ≠ 0 := by
    intro θ hθ
    have hq := zero_lt_one.trans_le (hQ θ hθ)
    have := Real.sqrt_pos.mpr hq
    positivity
  unfold giSecondGen
  exact hnum.continuousOn.div hden.continuousOn hne

lemma IsDeriv2_bounds {N : Nat} (hN : 2 ≤ N) {cb Ab : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s))
    (hQge : ∀ j < N, ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      1 ≤ Qreal c (Abar s) θ) :
    qval (∑ j ∈ Finset.range N, (constCellLow N (IppCellBox N j cb Ab)).1) ≤
        IsDeriv2 c s ∧
      IsDeriv2 c s ≤
        qval (∑ j ∈ Finset.range N, (constCellHigh N (IppCellBox N j cb Ab)).2) := by
  have hg := constGrid_bounds hN
    (B := fun j => IppCellBox N j cb Ab) (f := fun θ => giSecondGen c (Abar s) θ)
    (by
      intro j hj θ hθ
      exact IppCellBox_sound hN hj hc hA hθ (hQge j hj θ hθ))
    (by
      intro j hj
      exact giSecondGen_continuousOn (hQge j hj))
  have hIs : IsDeriv2 c s = ∫ θ in (0 : ℝ)..(Real.pi / 2), giSecondGen c (Abar s) θ := by
    unfold IsDeriv2
    apply intervalIntegral.integral_congr
    intro θ _
    exact gIpp_eq_giSecondGen c s θ
  rw [hIs]
  exact hg

lemma IsDeriv2_bounds_of_box {N : Nat} (hN : 2 ≤ N) {cb Ab : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hcneg : c < -1)
    (hca : 1 ≤ qval cb.1 - qval Ab.2) :
    qval (∑ j ∈ Finset.range N, (constCellLow N (IppCellBox N j cb Ab)).1) ≤
        IsDeriv2 c s ∧
      IsDeriv2 c s ≤
        qval (∑ j ∈ Finset.range N, (constCellHigh N (IppCellBox N j cb Ab)).2) := by
  apply IsDeriv2_bounds hN hc hA
  intro j hj θ hθ
  exact Qreal_ge_one hc hA hcneg hca θ

lemma JppCellBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R θ : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R)
    (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)))
    (hv : 1 ≤ R - 1) (hL : 1 ≤ JLreal c R θ)
    (hD : 1 ≤ JDreal A R θ) (hE : 1 ≤ JEreal R θ)
    (hQ : 1 ≤ JQreal c A R θ) (hLQ : 1 ≤ JQLreal c A R θ) :
    Sound (JppCellBox N j cb Ab Rb) (gjSecondGen c A R θ) := by
  have hy : Sound (yCellBox N j) (Real.sin θ ^ 2) := by
    apply yCellBox_sound hN hj
    simpa [gridAng] using hθ
  have hco : Sound (cosCellBox N j) (Real.cos θ) := by
    apply cosCellBox_sound hN hj
    simpa [gridAng] using hθ
  have hvraw : Sound (JvRaw Rb) (R - 1) := JvRaw_sound hR
  have hvbox : Sound (JvBox Rb) (R - 1) := qTightBox_sound hvraw hv
  have hlraw : Sound (JlRaw cb Rb (yCellBox N j)) (JLreal c R θ) := by
    simpa [JLreal] using JlRaw_sound hc hR hy
  have hdraw : Sound (JdRaw Ab Rb (yCellBox N j)) (JDreal A R θ) := by
    simpa [JDreal] using JdRaw_sound hA hR hy
  have heraw : Sound (JeRaw Rb (yCellBox N j)) (JEreal R θ) := by
    simpa [JEreal] using JeRaw_sound hR hy
  have hlbox : Sound (JlBox cb Rb (yCellBox N j)) (JLreal c R θ) :=
    qTightBox_sound hlraw hL
  have hdbox : Sound (JdBox Ab Rb (yCellBox N j)) (JDreal A R θ) :=
    qTightBox_sound hdraw hD
  have hebox : Sound (JeBox Rb (yCellBox N j)) (JEreal R θ) :=
    qTightBox_sound heraw hE
  have hqraw : Sound (boxMul (JdBox Ab Rb (yCellBox N j)) (JeBox Rb (yCellBox N j)))
      (JQreal c A R θ) := boxMul_sound hdbox hebox
  have hqbox : Sound (JqBox cb Ab Rb (yCellBox N j)) (JQreal c A R θ) :=
    qTightBox_sound hqraw hQ
  have hqLraw : Sound (boxMul (JlBox cb Rb (yCellBox N j))
      (JqBox cb Ab Rb (yCellBox N j))) (JQLreal c A R θ) := by
    simpa [JQLreal] using boxMul_sound hlbox hqbox
  have hqLbox : Sound (JqLBox cb Ab Rb (yCellBox N j)) (JQLreal c A R θ) :=
    qTightBox_sound hqLraw hLQ
  have hsqrtv : Sound (boxSqrtPos (JvBox Rb)) (Real.sqrt (R - 1)) :=
    boxSqrtPos_sound hvbox (qTightBox_lo_pos _)
  have hbase : Sound (JdNumBox N j Rb) (Real.sqrt (R - 1) * Real.cos θ) := by
    simpa [JdNumBox] using boxMul_sound hsqrtv hco
  have hnum : Sound (JppNumBox N j cb Ab Rb)
      (Real.sqrt (R - 1) * Real.cos θ * (-JQreal c A R θ)) := by
    have h := boxMul_sound hbase (boxNeg_sound hqbox)
    simpa [JppNumBox, mul_assoc] using h
  have hinv : Sound (invDen3Box (JqLBox cb Ab Rb (yCellBox N j)))
      (1 / (2 * (Real.sqrt (JQLreal c A R θ)) ^ 3)) :=
    invDen3Box_sound hqLbox (qTightBox_lo_pos _) hLQ
  have h := boxMul_sound hnum hinv
  simpa [JppCellBox, gjSecondGen, div_eq_mul_inv, one_div, mul_assoc] using h

lemma gjSecondGen_continuousOn {c A R a b : ℝ}
    (hQ : ∀ θ ∈ Set.Icc a b, 1 ≤ JQLreal c A R θ) :
    ContinuousOn (fun θ : ℝ => gjSecondGen c A R θ) (Set.Icc a b) := by
  have hnum : Continuous (fun θ : ℝ =>
      Real.sqrt (R - 1) * Real.cos θ * (-JQreal c A R θ)) := by
    unfold JQreal JDreal JEreal
    fun_prop
  have hQcont : Continuous (fun θ : ℝ => JQLreal c A R θ) := by
    unfold JQLreal JLreal JQreal JDreal JEreal
    fun_prop
  have hden : Continuous (fun θ : ℝ => 2 * (Real.sqrt (JQLreal c A R θ)) ^ 3) :=
    continuous_const.mul (hQcont.sqrt.pow 3)
  have hne : ∀ θ ∈ Set.Icc a b, 2 * (Real.sqrt (JQLreal c A R θ)) ^ 3 ≠ 0 := by
    intro θ hθ
    have hq := zero_lt_one.trans_le (hQ θ hθ)
    have := Real.sqrt_pos.mpr hq
    positivity
  unfold gjSecondGen
  exact hnum.continuousOn.div hden.continuousOn hne

lemma JsDeriv2_bounds_of_domain {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s) :
    qval (∑ j ∈ Finset.range N,
      (constCellLow N (JppCellBox N j cb Ab Rb)).1) ≤ JsDeriv2 c s ∧
      JsDeriv2 c s ≤ qval (∑ j ∈ Finset.range N,
        (constCellHigh N (JppCellBox N j cb Ab Rb)).2) := by
  have hp : ∀ θ : ℝ, 1 ≤ Rbar s - 1 ∧ 1 ≤ JLreal c (Rbar s) θ ∧
      1 ≤ JDreal (Abar s) (Rbar s) θ ∧ 1 ≤ JEreal (Rbar s) θ ∧
      1 ≤ JQreal c (Abar s) (Rbar s) θ := by
    intro θ
    exact Jdomain_pos hAlt hcneg hRtwo
  have hQL : ∀ θ : ℝ, 1 ≤ JQLreal c (Abar s) (Rbar s) θ := by
    intro θ
    exact JQLdomain_pos hAlt hcneg hRtwo
  have hg := constGrid_bounds hN
    (B := fun j => JppCellBox N j cb Ab Rb)
    (f := fun θ => gjSecondGen c (Abar s) (Rbar s) θ)
    (by
      intro j hj θ hθ
      obtain ⟨hv, hL, hD, hE, hQ⟩ := hp θ
      exact JppCellBox_sound hN hj hc hA hR hθ hv hL hD hE hQ (hQL θ))
    (by
      intro j hj
      apply gjSecondGen_continuousOn
      intro θ hθ
      exact hQL θ)
  have hJs : JsDeriv2 c s =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), gjSecondGen c (Abar s) (Rbar s) θ := by
    unfold JsDeriv2
    apply intervalIntegral.integral_congr
    intro θ _
    exact gJpp_eq_gjSecondGen c s θ
  rw [hJs]
  exact hg

end CD005Interval
