import Phi
import Concrete
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

open CD005Interval

lemma one_le_Qreal_of_gap (c A θ : ℝ) (hc : c < -1) (hca : 1 ≤ c - A) :
    1 ≤ Qreal c A θ := by
  have hd : 0 ≤ -1 - c := by linarith
  have hsin_nonneg : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hsin_le_one : Real.sin θ ^ 2 ≤ 1 := by
    have h := Real.sin_sq_add_cos_sq θ
    have h2 := sq_nonneg (Real.cos θ)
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

lemma IsDeriv_eq_int_giDerivGen (c s : ℝ) :
    IsDeriv c s = ∫ θ in (0 : ℝ)..(π / 2), giDerivGen c (Abar s) θ := by
  unfold IsDeriv
  apply intervalIntegral.integral_congr
  intro θ _
  exact gIp_eq_giDerivGen c s θ

lemma JsDeriv_eq_int_gjcGen (c s : ℝ) :
    JsDeriv c s = ∫ θ in (0 : ℝ)..(π / 2), gjcGen c (Abar s) (Rbar s) θ := by
  unfold JsDeriv
  apply intervalIntegral.integral_congr
  intro θ _
  exact gJc_eq_gjcGen c s θ

lemma continuousOn_IsDeriv_in_s (c : ℝ)
    (_hcA : ∀ s ∈ Icc sLo sHi, Abar s < c) (hc : c < -1)
    (hgap : ∀ s ∈ Icc sLo sHi, 1 ≤ c - Abar s) :
    ContinuousOn (fun s => IsDeriv c s) (Icc sLo sHi) := by
  rw [continuousOn_iff_continuous_domRestrict]
  set S : Set ℝ := Icc sLo sHi with hS
  have hAcont : Continuous (fun s : S => Abar s.1) :=
    continuousOn_Abar_window.domRestrict
  have hf : Continuous (Function.uncurry (fun (s : S) (θ : ℝ) => giDerivGen c (Abar s.1) θ)) := by
    have hsin : Continuous (fun q : S × ℝ => Real.sin q.2) := Real.continuous_sin.comp continuous_snd
    have hcos : Continuous (fun q : S × ℝ => Real.cos q.2) := Real.continuous_cos.comp continuous_snd
    have hsin2 : Continuous (fun q : S × ℝ => Real.sin q.2 ^ 2) := hsin.pow 2
    have hcos2 : Continuous (fun q : S × ℝ => Real.cos q.2 ^ 2) := hcos.pow 2
    have hA' : Continuous (fun q : S × ℝ => Abar q.1.1) := hAcont.comp continuous_fst
    have hu : Continuous (fun q : S × ℝ => -1 - c) := continuous_const
    have hnum : Continuous (fun q : S × ℝ => c - Abar q.1.1 + (-1 - c) * Real.sin q.2 ^ 2) :=
      (continuous_const.sub hA').add (hu.mul hsin2)
    have hnum2 : Continuous (fun q : S × ℝ => 1 - c - (-1 - c) * Real.sin q.2 ^ 2) :=
      (continuous_const.sub continuous_const).sub (hu.mul hsin2)
    have hdenarg : Continuous (fun q : S × ℝ => Qreal c (Abar q.1.1) q.2) := by
      unfold Qreal
      exact hnum.mul hnum2
    have hdenpos : ∀ q : S × ℝ, 0 < Real.sqrt (Qreal c (Abar q.1.1) q.2) := by
      intro q
      exact Real.sqrt_pos.mpr (zero_lt_one.trans_le
        (one_le_Qreal_of_gap c (Abar q.1.1) q.2 hc (hgap q.1.1 q.1.2)))
    have hsqrt : Continuous (fun q : S × ℝ => Real.sqrt (Qreal c (Abar q.1.1) q.2)) :=
      hdenarg.sqrt
    have hdiv := (continuous_const : Continuous fun _ : S × ℝ => (-1 : ℝ)).div hsqrt
      (fun q => (hdenpos q).ne')
    convert hdiv using 1
    funext q
    simp [Function.uncurry, giDerivGen, neg_div]
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (s : S) (θ : ℝ) => giDerivGen c (Abar s.1) θ) hf 0 (π / 2)
  convert hint using 1
  funext s
  change IsDeriv c s.1 = _
  exact IsDeriv_eq_int_giDerivGen c s.1

lemma continuousOn_JsDeriv_in_s (c : ℝ)
    (hcA : ∀ s ∈ Icc sLo sHi, Abar s < c) (hc : c < -1) :
    ContinuousOn (fun s => JsDeriv c s) (Icc sLo sHi) := by
  rw [continuousOn_iff_continuous_domRestrict]
  set S : Set ℝ := Icc sLo sHi with hS
  have hAcont : Continuous (fun s : S => Abar s.1) := continuousOn_Abar_window.domRestrict
  have hRcont : Continuous (fun s : S => Rbar s.1) := continuousOn_Rbar_window.domRestrict
  have hf : Continuous (Function.uncurry (fun (s : S) (θ : ℝ) => gjcGen c (Abar s.1) (Rbar s.1) θ)) := by
    have hsin : Continuous (fun q : S × ℝ => Real.sin q.2) := Real.continuous_sin.comp continuous_snd
    have hcos : Continuous (fun q : S × ℝ => Real.cos q.2) := Real.continuous_cos.comp continuous_snd
    have hsin2 : Continuous (fun q : S × ℝ => Real.sin q.2 ^ 2) := hsin.pow 2
    have hA' : Continuous (fun q : S × ℝ => Abar q.1.1) := hAcont.comp continuous_fst
    have hR' : Continuous (fun q : S × ℝ => Rbar q.1.1) := hRcont.comp continuous_fst
    have hv : Continuous (fun q : S × ℝ => Rbar q.1.1 - 1) := hR'.sub continuous_const
    have ht : Continuous (fun q : S × ℝ => 1 + (Rbar q.1.1 - 1) * Real.sin q.2 ^ 2) :=
      continuous_const.add (hv.mul hsin2)
    have hJL : Continuous (fun q : S × ℝ => JLreal c (Rbar q.1.1) q.2) := by
      unfold JLreal
      exact ht.sub continuous_const
    have hJD : Continuous (fun q : S × ℝ => JDreal (Abar q.1.1) (Rbar q.1.1) q.2) := by
      unfold JDreal
      exact ht.sub hA'
    have hJE : Continuous (fun q : S × ℝ => JEreal (Rbar q.1.1) q.2) := by
      unfold JEreal
      exact continuous_const.add (hv.mul hsin2)
    have hJQ : Continuous (fun q : S × ℝ => JQreal c (Abar q.1.1) (Rbar q.1.1) q.2) := by
      unfold JQreal
      exact hJD.mul hJE
    have hJQL : Continuous (fun q : S × ℝ => JQLreal c (Abar q.1.1) (Rbar q.1.1) q.2) := by
      unfold JQLreal
      exact hJL.mul hJQ
    have hdenpos : ∀ q : S × ℝ, 0 < Real.sqrt (JQLreal c (Abar q.1.1) (Rbar q.1.1) q.2) := by
      intro q
      have hs := q.1.2
      have hop := window_mem_open hs
      have hR2 : 2 ≤ Rbar q.1.1 := (Rbar_window_lower hs).le
      have hQ := JQLdomain_pos (c := c) (A := Abar q.1.1) (R := Rbar q.1.1)
        (hcA q.1.1 hs) hc hR2 (θ := q.2)
      exact Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hQ)
    have hnum : Continuous (fun q : S × ℝ => -(Real.sqrt (Rbar q.1.1 - 1) * Real.cos q.2)) := by
      exact (hv.sqrt.mul hcos).neg
    have hsqrt : Continuous (fun q : S × ℝ => Real.sqrt (JQLreal c (Abar q.1.1) (Rbar q.1.1) q.2)) :=
      hJQL.sqrt
    have hdiv := hnum.div hsqrt (fun q => (hdenpos q).ne')
    convert hdiv using 1
    funext q
    simp [Function.uncurry, gjcGen, neg_div]
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (s : S) (θ : ℝ) => gjcGen c (Abar s.1) (Rbar s.1) θ) hf 0 (π / 2)
  convert hint using 1
  funext s
  change JsDeriv c s.1 = _
  exact JsDeriv_eq_int_gjcGen c s.1

lemma continuousOn_Nperiod_in_s (c : ℝ)
    (hcA : ∀ s ∈ Icc sLo sHi, Abar s < c) (hc : c < -1)
    (hgap : ∀ s ∈ Icc sLo sHi, 1 ≤ c - Abar s) :
    ContinuousOn (fun s => Nperiod c s) (Icc sLo sHi) := by
  have hI := continuousOn_Is_in_s c hcA hc
  have hJ := continuousOn_Js_in_s c hcA hc
  have hId := continuousOn_IsDeriv_in_s c hcA hc hgap
  have hJd := continuousOn_JsDeriv_in_s c hcA hc
  unfold Nperiod
  exact ((hJd.const_mul 2).mul hI).sub (hJ.mul hId)

end CD005Scalar
