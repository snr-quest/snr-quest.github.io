import IntervalIsDeriv
set_option linter.all false

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

def JQLreal (c A R θ : ℝ) : ℝ := JLreal c R θ * JQreal c A R θ

def gjcGen (c A R θ : ℝ) : ℝ :=
  -((Real.sqrt (R - 1) * Real.cos θ) / Real.sqrt (JQLreal c A R θ))

def JqLBox (cb Ab Rb yb : QBox) : QBox :=
  qTightBox (boxMul (JlBox cb Rb yb) (JqBox cb Ab Rb yb))

def JdNumBox (N j : Nat) (Rb : QBox) : QBox :=
  boxMul (boxSqrtPos (JvBox Rb)) (cosCellBox N j)

def JdDenBox (cb Ab Rb : QBox) (N j : Nat) : QBox :=
  boxSqrtPos (JqLBox cb Ab Rb (yCellBox N j))

def JdCellBox (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxNeg (boxMul (JdNumBox N j Rb) (boxInvPos (JdDenBox cb Ab Rb N j)))

lemma JdCellBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R θ : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R)
    (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)))
    (hv : 1 ≤ R - 1) (hL : 1 ≤ JLreal c R θ)
    (hD : 1 ≤ JDreal A R θ) (hE : 1 ≤ JEreal R θ)
    (hQ : 1 ≤ JQreal c A R θ) (hLQ : 1 ≤ JQLreal c A R θ) :
    Sound (JdCellBox N j cb Ab Rb) (gjcGen c A R θ) := by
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
  have hnum : Sound (JdNumBox N j Rb) (Real.sqrt (R - 1) * Real.cos θ) := by
    simpa [JdNumBox] using boxMul_sound hsqrtv hco
  have hsqrtq : Sound (JdDenBox cb Ab Rb N j) (Real.sqrt (JQLreal c A R θ)) := by
    simpa [JdDenBox] using boxSqrtPos_sound hqLbox (qTightBox_lo_pos _)
  have hinv : Sound (boxInvPos (JdDenBox cb Ab Rb N j))
      (1 / Real.sqrt (JQLreal c A R θ)) :=
    boxInvPos_sound hsqrtq (boxSqrtPos_lo_pos (qTightBox_lo_pos _))
  have hneg := boxNeg_sound (boxMul_sound hnum hinv)
  simpa [JdCellBox, gjcGen, div_eq_mul_inv, one_div] using hneg

lemma gjcGen_continuousOn {c A R a b : ℝ}
    (hQpos : ∀ θ ∈ Set.Icc a b, 0 < JQLreal c A R θ) :
    ContinuousOn (fun θ : ℝ => gjcGen c A R θ) (Set.Icc a b) := by
  have hQcont : Continuous (fun θ : ℝ => JQLreal c A R θ) := by
    unfold JQLreal JLreal JQreal JDreal JEreal
    fun_prop
  have hnum : Continuous (fun θ : ℝ => Real.sqrt (R - 1) * Real.cos θ) := by fun_prop
  have hden : ContinuousOn (fun θ : ℝ => Real.sqrt (JQLreal c A R θ)) (Set.Icc a b) :=
    hQcont.continuousOn.sqrt
  have hne : ∀ θ ∈ Set.Icc a b, Real.sqrt (JQLreal c A R θ) ≠ 0 := by
    intro θ hθ
    exact (Real.sqrt_pos.mpr (hQpos θ hθ)).ne'
  unfold gjcGen
  exact (hnum.continuousOn.div hden hne).neg

lemma gJc_eq_gjcGen (c s θ : ℝ) : gJc c s θ = gjcGen c (Abar s) (Rbar s) θ := by
  unfold gJc gjcGen QJ JQLreal JQreal JDreal JEreal JLreal
  ring

lemma JQLdomain_pos {c A R θ : ℝ} (hAc : A < c) (hc : c < -1) (hR : 2 ≤ R) :
    1 ≤ JQLreal c A R θ := by
  obtain ⟨_, hL, _, _, hQ⟩ := Jdomain_pos (θ := θ) hAc hc hR
  unfold JQLreal
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hQ)]

lemma JsDeriv_bounds_of_domain {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s) :
    qval (∑ j ∈ Finset.range N,
      (constCellLow N (JdCellBox N j cb Ab Rb)).1) ≤ JsDeriv c s ∧
      JsDeriv c s ≤ qval (∑ j ∈ Finset.range N,
        (constCellHigh N (JdCellBox N j cb Ab Rb)).2) := by
  have hp : ∀ θ : ℝ, 1 ≤ Rbar s - 1 ∧ 1 ≤ JLreal c (Rbar s) θ ∧
      1 ≤ JDreal (Abar s) (Rbar s) θ ∧ 1 ≤ JEreal (Rbar s) θ ∧
      1 ≤ JQreal c (Abar s) (Rbar s) θ := by
    intro θ
    exact Jdomain_pos hAlt hcneg hRtwo
  have hQL : ∀ θ : ℝ, 1 ≤ JQLreal c (Abar s) (Rbar s) θ := by
    intro θ
    exact JQLdomain_pos hAlt hcneg hRtwo
  have hg := constGrid_bounds hN
    (B := fun j => JdCellBox N j cb Ab Rb)
    (f := fun θ => gjcGen c (Abar s) (Rbar s) θ)
    (by
      intro j hj θ hθ
      obtain ⟨hv, hL, hD, hE, hQ⟩ := hp θ
      exact JdCellBox_sound hN hj hc hA hR hθ hv hL hD hE hQ (hQL θ))
    (by
      intro j hj
      apply gjcGen_continuousOn
      intro θ hθ
      exact zero_lt_one.trans_le (hQL θ))
  have hJs : JsDeriv c s =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), gjcGen c (Abar s) (Rbar s) θ := by
    unfold JsDeriv
    apply intervalIntegral.integral_congr
    intro θ _
    exact gJc_eq_gjcGen c s θ
  rw [hJs]
  exact hg

end CD005Interval
