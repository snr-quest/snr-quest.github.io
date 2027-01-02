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

def gjFactor (c A R θ : ℝ) : ℝ :=
  2 * Real.sqrt (R - 1) * Real.sqrt (JLreal c R θ) / Real.sqrt (JQreal c A R θ)

def JfactorBox (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxMul
    (boxMul (boxMul (boxConst 2) (boxSqrtPos (JvBox Rb)))
      (boxSqrtPos (JlBox cb Rb (yCellBox N j))))
    (boxInvPos (JdenBox cb Ab Rb N j))

def JcosCellLow (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxMul (K0Box N j) (boxPoint (JfactorBox N j cb Ab Rb).1)

def JcosCellHigh (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  boxMul (K0Box N j) (boxPoint (JfactorBox N j cb Ab Rb).2)

def JcosTotalBox (N : Nat) (cb Ab Rb : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (JcosCellLow N j cb Ab Rb).1,
   ∑ j ∈ Finset.range N, (JcosCellHigh N j cb Ab Rb).2)

lemma gjGen_eq_cos_mul_factor (c A R θ : ℝ) :
    gjGen c A R θ = Real.cos θ * gjFactor c A R θ := by
  unfold gjGen gjFactor
  ring

lemma JfactorBox_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R θ : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R)
    (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)))
    (hv : 1 ≤ R - 1) (hL : 1 ≤ JLreal c R θ)
    (hD : 1 ≤ JDreal A R θ) (hE : 1 ≤ JEreal R θ)
    (hQ : 1 ≤ JQreal c A R θ) :
    Sound (JfactorBox N j cb Ab Rb) (gjFactor c A R θ) := by
  have hy : Sound (yCellBox N j) (Real.sin θ ^ 2) := by
    apply yCellBox_sound hN hj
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
  have hsqrtv : Sound (boxSqrtPos (JvBox Rb)) (Real.sqrt (R - 1)) :=
    boxSqrtPos_sound hvbox (qTightBox_lo_pos _)
  have hsqrtl : Sound (boxSqrtPos (JlBox cb Rb (yCellBox N j)))
      (Real.sqrt (JLreal c R θ)) :=
    boxSqrtPos_sound hlbox (qTightBox_lo_pos _)
  have hsqrtq : Sound (JdenBox cb Ab Rb N j) (Real.sqrt (JQreal c A R θ)) := by
    simpa [JdenBox] using boxSqrtPos_sound hqbox (qTightBox_lo_pos _)
  have hinv : Sound (boxInvPos (JdenBox cb Ab Rb N j))
      (1 / Real.sqrt (JQreal c A R θ)) :=
    boxInvPos_sound hsqrtq (boxSqrtPos_lo_pos (qTightBox_lo_pos _))
  have hnum := boxMul_sound (boxMul_sound (boxConst_sound 2) hsqrtv) hsqrtl
  have h := boxMul_sound hnum hinv
  simpa [JfactorBox, gjFactor, div_eq_mul_inv, one_div, mul_assoc] using h

lemma cosConstCell_lower_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {B : QBox} {g f : ℝ → ℝ}
    (hB : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), Sound B (g θ))
    (hf : ContinuousOn f (Set.Icc (gridAng N j) (gridAng N (j + 1))))
    (hpoint : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      qval B.1 * Real.cos θ ≤ f θ) :
    qval (boxMul (K0Box N j) (boxPoint B.1)).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ := by
  let a : ℝ := gridAng N j
  let b : ℝ := gridAng N (j + 1)
  have hab : a ≤ b := by
    have h := (cell_grid_basic hN hj).1
    simpa [a, b, gridAng] using h
  have hmb := momentsAt_sound (N := N) (j := j) hN
  have hk0 : Sound (K0Box N j) (RKm j N 0) := by
    simpa [momentsAt] using hmb.2.2.2.2.1
  have hmul := boxMul_sound hk0 (boxPoint_sound B.1)
  let P : ℝ → ℝ := fun θ => qval B.1 * Real.cos θ
  have hPcont : ContinuousOn P (Set.Icc a b) := by
    dsimp [P]
    fun_prop
  have hPint : IntervalIntegrable P volume a b :=
    hPcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hf' : ContinuousOn f (Set.Icc a b) := by simpa [a, b] using hf
  have hfint : IntervalIntegrable f volume a b :=
    hf'.intervalIntegrable_of_Icc (μ := volume) hab
  have hpoint' : ∀ θ ∈ Set.Icc a b, P θ ≤ f θ := by
    intro θ hθ
    exact hpoint θ (by simpa [a, b] using hθ)
  have hmono := intervalIntegral.integral_mono_on hab hPint hfint hpoint'
  have hPval : (∫ θ in a..b, P θ) = qval B.1 * RKm j N 0 := by
    dsimp [P]
    rw [intervalIntegral.integral_const_mul]
    have hcos : (∫ θ in a..b, Real.cos θ) = RKm j N 0 := by
      simpa [RKm, a, b, gridAng] using (integral_sin_cos_pow 0 a b)
    rw [hcos]
  have hfin : qval (boxMul (K0Box N j) (boxPoint B.1)).1 ≤ qval B.1 * RKm j N 0 := by
    have h := hmul.1
    convert h using 1 <;> ring
  rw [← hPval] at hfin
  apply hfin.trans
  simpa [a, b] using hmono

lemma cosConstCell_upper_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {B : QBox} {g f : ℝ → ℝ}
    (hB : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)), Sound B (g θ))
    (hf : ContinuousOn f (Set.Icc (gridAng N j) (gridAng N (j + 1))))
    (hpoint : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      f θ ≤ qval B.2 * Real.cos θ) :
    (∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ) ≤
      qval (boxMul (K0Box N j) (boxPoint B.2)).2 := by
  let a : ℝ := gridAng N j
  let b : ℝ := gridAng N (j + 1)
  have hab : a ≤ b := by
    have h := (cell_grid_basic hN hj).1
    simpa [a, b, gridAng] using h
  have hmb := momentsAt_sound (N := N) (j := j) hN
  have hk0 : Sound (K0Box N j) (RKm j N 0) := by
    simpa [momentsAt] using hmb.2.2.2.2.1
  have hmul := boxMul_sound hk0 (boxPoint_sound B.2)
  let P : ℝ → ℝ := fun θ => qval B.2 * Real.cos θ
  have hPcont : ContinuousOn P (Set.Icc a b) := by
    dsimp [P]
    fun_prop
  have hPint : IntervalIntegrable P volume a b :=
    hPcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hf' : ContinuousOn f (Set.Icc a b) := by simpa [a, b] using hf
  have hfint : IntervalIntegrable f volume a b :=
    hf'.intervalIntegrable_of_Icc (μ := volume) hab
  have hpoint' : ∀ θ ∈ Set.Icc a b, f θ ≤ P θ := by
    intro θ hθ
    exact hpoint θ (by simpa [a, b] using hθ)
  have hmono := intervalIntegral.integral_mono_on hab hfint hPint hpoint'
  have hPval : (∫ θ in a..b, P θ) = qval B.2 * RKm j N 0 := by
    dsimp [P]
    rw [intervalIntegral.integral_const_mul]
    have hcos : (∫ θ in a..b, Real.cos θ) = RKm j N 0 := by
      simpa [RKm, a, b, gridAng] using (integral_sin_cos_pow 0 a b)
    rw [hcos]
  have hfin : qval B.2 * RKm j N 0 ≤ qval (boxMul (K0Box N j) (boxPoint B.2)).2 := by
    have h := hmul.2
    convert h using 1 <;> ring
  rw [← hPval] at hfin
  refine le_trans ?_ hfin
  simpa [a, b] using hmono

lemma grid_cos_nonneg {N j : Nat} (hN : 2 ≤ N) (hj : j < N) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1))) : 0 ≤ Real.cos θ := by
  have hb := cell_grid_basic hN hj
  have hθ0 : 0 ≤ θ := by
    have h : 0 ≤ gridAng N j := by simpa [gridAng] using hb.2.1
    exact h.trans hθ.1
  have hθπ : θ ≤ Real.pi / 2 := hθ.2.trans (by simpa [gridAng] using hb.2.2)
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> linarith [Real.pi_pos]

lemma JcosCellLow_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) (hv : 1 ≤ R - 1)
    (hpos : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      1 ≤ JLreal c R θ ∧ 1 ≤ JDreal A R θ ∧ 1 ≤ JEreal R θ ∧ 1 ≤ JQreal c A R θ) :
    qval (JcosCellLow N j cb Ab Rb).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), gjGen c A R θ := by
  have hB : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      Sound (JfactorBox N j cb Ab Rb) (gjFactor c A R θ) := by
    intro θ hθ
    obtain ⟨hL, hD, hE, hQ⟩ := hpos θ hθ
    exact JfactorBox_sound hN hj hc hA hR (by simpa [gridAng] using hθ) hv hL hD hE hQ
  have hf : ContinuousOn (fun θ : ℝ => gjGen c A R θ)
      (Set.Icc (gridAng N j) (gridAng N (j + 1))) := by
    apply gjGen_continuousOn
    intro θ hθ
    exact zero_lt_one.trans_le (hpos θ hθ).2.2.2
  unfold JcosCellLow
  apply cosConstCell_lower_sound hN hj hB hf
  intro θ hθ
  have hb := hB θ hθ
  have hcos := grid_cos_nonneg hN hj hθ
  have hmul := mul_le_mul_of_nonneg_right hb.1 hcos
  rw [gjGen_eq_cos_mul_factor]
  convert hmul using 1 <;> ring

lemma JcosCellHigh_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c A R : ℝ}
    (hc : Sound cb c) (hA : Sound Ab A) (hR : Sound Rb R) (hv : 1 ≤ R - 1)
    (hpos : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      1 ≤ JLreal c R θ ∧ 1 ≤ JDreal A R θ ∧ 1 ≤ JEreal R θ ∧ 1 ≤ JQreal c A R θ) :
    (∫ θ in (gridAng N j)..(gridAng N (j + 1)), gjGen c A R θ) ≤
      qval (JcosCellHigh N j cb Ab Rb).2 := by
  have hB : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      Sound (JfactorBox N j cb Ab Rb) (gjFactor c A R θ) := by
    intro θ hθ
    obtain ⟨hL, hD, hE, hQ⟩ := hpos θ hθ
    exact JfactorBox_sound hN hj hc hA hR (by simpa [gridAng] using hθ) hv hL hD hE hQ
  have hf : ContinuousOn (fun θ : ℝ => gjGen c A R θ)
      (Set.Icc (gridAng N j) (gridAng N (j + 1))) := by
    apply gjGen_continuousOn
    intro θ hθ
    exact zero_lt_one.trans_le (hpos θ hθ).2.2.2
  unfold JcosCellHigh
  apply cosConstCell_upper_sound hN hj hB hf
  intro θ hθ
  have hb := hB θ hθ
  have hcos := grid_cos_nonneg hN hj hθ
  have hmul := mul_le_mul_of_nonneg_right hb.2 hcos
  rw [gjGen_eq_cos_mul_factor]
  convert hmul using 1 <;> ring

lemma Js_cos_bounds_of_domain {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hAlt : Abar s < c) (hcneg : c < -1) (hRtwo : 2 ≤ Rbar s) :
    qval (JcosTotalBox N cb Ab Rb).1 ≤ Js c s ∧
      Js c s ≤ qval (JcosTotalBox N cb Ab Rb).2 := by
  have hp : ∀ θ : ℝ, 1 ≤ Rbar s - 1 ∧ 1 ≤ JLreal c (Rbar s) θ ∧
      1 ≤ JDreal (Abar s) (Rbar s) θ ∧ 1 ≤ JEreal (Rbar s) θ ∧
      1 ≤ JQreal c (Abar s) (Rbar s) θ := by
    intro θ
    exact Jdomain_pos hAlt hcneg hRtwo
  have hg := cellGrid_bounds hN (lo := fun j => JcosCellLow N j cb Ab Rb)
    (hi := fun j => JcosCellHigh N j cb Ab Rb) (f := fun θ => gjGen c (Abar s) (Rbar s) θ)
    (by
      intro j hj
      apply JcosCellLow_sound hN hj hc hA hR (hp 0).1
      intro θ hθ
      exact (hp θ).2)
    (by
      intro j hj
      apply JcosCellHigh_sound hN hj hc hA hR (hp 0).1
      intro θ hθ
      exact (hp θ).2)
    (by
      intro j hj
      have hab : gridAng N j ≤ gridAng N (j + 1) := by
        have h := (cell_grid_basic hN hj).1
        simpa [gridAng] using h
      have hQpos : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
          0 < JQreal c (Abar s) (Rbar s) θ := by
        intro θ hθ
        exact zero_lt_one.trans_le (hp θ).2.2.2.2
      exact (gjGen_continuousOn hQpos).intervalIntegrable_of_Icc (μ := volume) hab)
  have hJs : Js c s = ∫ θ in (0 : ℝ)..(Real.pi / 2), gjGen c (Abar s) (Rbar s) θ := by
    rw [Js_eq_theta c s hAlt hcneg (by linarith [(hp 0).1])]
    apply intervalIntegral.integral_congr
    intro θ _
    exact gJth_eq_gjGen c s θ
  rw [hJs]
  exact hg

end CD005Interval
