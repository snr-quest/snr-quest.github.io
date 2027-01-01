import DerivSigns
set_option linter.all false

set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

/-- Second derivatives of the two period integrals, in theta form. -/
def QJc (c s θ : ℝ) : ℝ :=
  -((1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) *
    (2 + (Rbar s - 1) * Real.sin θ ^ 2))

def gIpp (c s θ : ℝ) : ℝ :=
  QIc c s θ / (2 * (Real.sqrt (QI c s θ)) ^ 3)

def gJpp (c s θ : ℝ) : ℝ :=
  (Real.sqrt (Rbar s - 1) * Real.cos θ * QJc c s θ) /
    (2 * (Real.sqrt (QJ c s θ)) ^ 3)

def IsDeriv2 (c s : ℝ) : ℝ := ∫ θ in (0:ℝ)..(π / 2), gIpp c s θ
def JsDeriv2 (c s : ℝ) : ℝ := ∫ θ in (0:ℝ)..(π / 2), gJpp c s θ

lemma hasDerivAt_neg_const_div_sqrt {K c Q' : ℝ} {Q : ℝ → ℝ}
    (hQ : 0 < Q c) (hderiv : HasDerivAt Q Q' c) :
    HasDerivAt (fun z => -K / Real.sqrt (Q z))
      (K * Q' / (2 * (Real.sqrt (Q c)) ^ 3)) c := by
  have hsne : Real.sqrt (Q c) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hsqrt := hderiv.sqrt hQ.ne'
  have hconst : HasDerivAt (fun _ : ℝ => -K) 0 c := hasDerivAt_const c (-K)
  have hquot := hconst.div hsqrt hsne
  convert hquot using 1
  field_simp [hsne]
  ring_nf

lemma hasDerivAt_QJ_c (c s θ : ℝ) :
    HasDerivAt (fun z => QJ z s θ) (QJc c s θ) c := by
  unfold QJ QJc
  set t : ℝ := 1 + (Rbar s - 1) * Real.sin θ ^ 2 with ht
  set C : ℝ := (t - Abar s) * (2 + (Rbar s - 1) * Real.sin θ ^ 2) with hC
  change HasDerivAt (fun z => (t - z) * C) (-C) c
  have hlin : HasDerivAt (fun z : ℝ => t - z) (-1) c := by
    have h := (hasDerivAt_id c).const_sub t
    convert h using 1
    all_goals first | (funext z; simp) | ring
  have hmul := hlin.mul_const C
  convert hmul using 1 <;> ring

lemma hasDerivAt_gIp_c (c s θ : ℝ) (hA : Abar s < c) (hc : c < -1) :
    HasDerivAt (fun z => gIp z s θ) (gIpp c s θ) c := by
  have h := hasDerivAt_neg_const_div_sqrt (K := 1)
    (Q := fun z => QI z s θ) (Q' := QIc c s θ)
    (QI_pos hA hc θ) (hasDerivAt_QI_c c s θ)
  simpa [gIp, gIpp] using h

lemma hasDerivAt_gJc_c (c s θ : ℝ) (hA : Abar s < c) (hc : c < -1)
    (hR : 1 < Rbar s) :
    HasDerivAt (fun z => gJc z s θ) (gJpp c s θ) c := by
  have h := hasDerivAt_neg_const_div_sqrt (K := Real.sqrt (Rbar s - 1) * Real.cos θ)
    (Q := fun z => QJ z s θ) (Q' := QJc c s θ)
    (QJ_pos hA hc hR θ) (hasDerivAt_QJ_c c s θ)
  simpa [gJc, gJpp, mul_assoc] using h

lemma continuousOn_gIp (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    ContinuousOn (fun θ => gIp c s θ) (Icc 0 (π / 2)) := by
  have hden : Continuous (fun θ => Real.sqrt (QI c s θ)) := (continuous_QI c s).sqrt
  have hne : ∀ θ : ℝ, Real.sqrt (QI c s θ) ≠ 0 := by
    intro θ
    exact (Real.sqrt_pos.mpr (QI_pos hA hc θ)).ne'
  unfold gIp
  exact continuousOn_const.div hden.continuousOn (fun θ _ => hne θ)

lemma continuous_QJc (c s : ℝ) : Continuous (fun θ => QJc c s θ) := by
  unfold QJc
  fun_prop

lemma continuous_QJc_pair (s : ℝ) : Continuous (fun p : ℝ × ℝ => QJc p.1 s p.2) := by
  unfold QJc
  fun_prop

lemma continuousOn_gIpp (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    ContinuousOn (fun θ => gIpp c s θ) (Icc 0 (π / 2)) := by
  have hnum : Continuous (fun θ => QIc c s θ) := continuous_QIc c s
  have hden : Continuous (fun θ => 2 * (Real.sqrt (QI c s θ)) ^ 3) := by
    exact continuous_const.mul ((continuous_QI c s).sqrt.pow 3)
  have hne : ∀ θ : ℝ, 2 * (Real.sqrt (QI c s θ)) ^ 3 ≠ 0 := by
    intro θ
    have := Real.sqrt_pos.mpr (QI_pos hA hc θ)
    positivity
  unfold gIpp
  exact (hnum.div hden hne).continuousOn

lemma continuousOn_gJpp (c s : ℝ) (hA : Abar s < c) (hc : c < -1)
    (hR : 1 < Rbar s) :
    ContinuousOn (fun θ => gJpp c s θ) (Icc 0 (π / 2)) := by
  have hnum : Continuous (fun θ =>
      Real.sqrt (Rbar s - 1) * Real.cos θ * QJc c s θ) := by
    exact (continuous_const.mul Real.continuous_cos).mul (continuous_QJc c s)
  have hden : Continuous (fun θ => 2 * (Real.sqrt (QJ c s θ)) ^ 3) := by
    exact continuous_const.mul ((continuous_QJ c s).sqrt.pow 3)
  have hne : ∀ θ : ℝ, 2 * (Real.sqrt (QJ c s θ)) ^ 3 ≠ 0 := by
    intro θ
    have := Real.sqrt_pos.mpr (QJ_pos hA hc hR θ)
    positivity
  unfold gJpp
  exact (hnum.div hden hne).continuousOn

lemma continuousOn_gIpp_pair (s : ℝ) (c δ : ℝ) (hδ : 0 < δ)
    (hdom : ∀ x ∈ Icc (c - δ) (c + δ), Abar s < x ∧ x < -1) :
    ContinuousOn (fun p : ℝ × ℝ => gIpp p.1 s p.2)
      (Icc (c - δ) (c + δ) ×ˢ Icc 0 (π / 2)) := by
  have hnum : Continuous (fun p : ℝ × ℝ => QIc p.1 s p.2) := continuous_QIc_pair s
  have hden : Continuous (fun p : ℝ × ℝ => 2 * (Real.sqrt (QI p.1 s p.2)) ^ 3) := by
    exact continuous_const.mul ((continuous_QI_pair s).sqrt.pow 3)
  have hne : ∀ p ∈ Icc (c - δ) (c + δ) ×ˢ Icc (0:ℝ) (π / 2),
      2 * (Real.sqrt (QI p.1 s p.2)) ^ 3 ≠ 0 := by
    intro p hp
    have hd := hdom p.1 hp.1
    have := Real.sqrt_pos.mpr (QI_pos hd.1 hd.2 p.2)
    positivity
  unfold gIpp
  exact hnum.continuousOn.div hden.continuousOn hne

lemma continuousOn_gJpp_pair (s : ℝ) (c δ : ℝ) (hδ : 0 < δ)
    (hdom : ∀ x ∈ Icc (c - δ) (c + δ), Abar s < x ∧ x < -1) (hR : 1 < Rbar s) :
    ContinuousOn (fun p : ℝ × ℝ => gJpp p.1 s p.2)
      (Icc (c - δ) (c + δ) ×ˢ Icc 0 (π / 2)) := by
  have hnum : Continuous (fun p : ℝ × ℝ =>
      Real.sqrt (Rbar s - 1) * Real.cos p.2 * QJc p.1 s p.2) := by
    exact (continuous_const.mul (Real.continuous_cos.comp continuous_snd)).mul
      (continuous_QJc_pair s)
  have hden : Continuous (fun p : ℝ × ℝ => 2 * (Real.sqrt (QJ p.1 s p.2)) ^ 3) := by
    exact continuous_const.mul ((continuous_QJ_pair s).sqrt.pow 3)
  have hne : ∀ p ∈ Icc (c - δ) (c + δ) ×ˢ Icc (0:ℝ) (π / 2),
      2 * (Real.sqrt (QJ p.1 s p.2)) ^ 3 ≠ 0 := by
    intro p hp
    have hd := hdom p.1 hp.1
    have := Real.sqrt_pos.mpr (QJ_pos hd.1 hd.2 hR p.2)
    positivity
  unfold gJpp
  exact hnum.continuousOn.div hden.continuousOn hne

lemma hasDerivAt_integral_of_pair_continuous {F F' : ℝ → ℝ → ℝ} {c δ : ℝ}
    (hδ : 0 < δ)
    (hFcont : ∀ x ∈ Icc (c - δ) (c + δ),
      ContinuousOn (fun y => F x y) (Icc 0 (π / 2)))
    (hderiv : ∀ x ∈ Icc (c - δ) (c + δ), ∀ y ∈ Icc (0:ℝ) (π / 2),
      HasDerivAt (fun z => F z y) (F' x y) x)
    (hpair : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2)
      (Icc (c - δ) (c + δ) ×ˢ Icc 0 (π / 2))) :
    HasDerivAt (fun x => ∫ y in (0:ℝ)..(π / 2), F x y)
      (∫ y in (0:ℝ)..(π / 2), F' c y) c := by
  have hcompact : IsCompact (Icc (c - δ) (c + δ) ×ˢ Icc (0:ℝ) (π / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hpair
  have hbound : ∀ x ∈ Icc (c - δ) (c + δ), ∀ y ∈ Icc (0:ℝ) (π / 2),
      |F' x y| ≤ M := by
    intro x hx y hy
    have h := hM (x, y) ⟨hx, hy⟩
    simpa [Real.norm_eq_abs] using h
  exact hasDerivAt_intervalIntegral (a := (0:ℝ)) (b := π / 2) (c := c) (δ := δ) (M := M)
    (by positivity) hδ hFcont hderiv hbound

lemma hasDerivAt_IsDeriv (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    HasDerivAt (fun z => IsDeriv z s) (IsDeriv2 c s) c := by
  set δ : ℝ := min ((c - Abar s) / 2) ((-1 - c) / 2) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) (by linarith)
  have hdom : ∀ x ∈ Icc (c - δ) (c + δ), Abar s < x ∧ x < -1 := by
    intro x hx
    have hd1 : δ ≤ (c - Abar s) / 2 := min_le_left _ _
    have hd2 : δ ≤ (-1 - c) / 2 := min_le_right _ _
    constructor <;> linarith [hx.1, hx.2]
  have hFcont : ∀ x ∈ Icc (c - δ) (c + δ),
      ContinuousOn (fun θ => gIp x s θ) (Icc 0 (π / 2)) := by
    intro x hx
    exact continuousOn_gIp x s (hdom x hx).1 (hdom x hx).2
  have hderiv : ∀ x ∈ Icc (c - δ) (c + δ), ∀ θ ∈ Icc (0:ℝ) (π / 2),
      HasDerivAt (fun z => gIp z s θ) (gIpp x s θ) x := by
    intro x hx θ _
    exact hasDerivAt_gIp_c x s θ (hdom x hx).1 (hdom x hx).2
  have hd := hasDerivAt_integral_of_pair_continuous (F := fun x θ => gIp x s θ)
    (F' := fun x θ => gIpp x s θ) (c := c) (δ := δ) hδ hFcont hderiv
    (continuousOn_gIpp_pair s c δ hδ hdom)
  simpa [IsDeriv, IsDeriv2] using hd

lemma hasDerivAt_JsDeriv (c s : ℝ) (hA : Abar s < c) (hc : c < -1)
    (hR : 1 < Rbar s) :
    HasDerivAt (fun z => JsDeriv z s) (JsDeriv2 c s) c := by
  set δ : ℝ := min ((c - Abar s) / 2) ((-1 - c) / 2) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) (by linarith)
  have hdom : ∀ x ∈ Icc (c - δ) (c + δ), Abar s < x ∧ x < -1 := by
    intro x hx
    have hd1 : δ ≤ (c - Abar s) / 2 := min_le_left _ _
    have hd2 : δ ≤ (-1 - c) / 2 := min_le_right _ _
    constructor <;> linarith [hx.1, hx.2]
  have hFcont : ∀ x ∈ Icc (c - δ) (c + δ),
      ContinuousOn (fun θ => gJc x s θ) (Icc 0 (π / 2)) := by
    intro x hx
    exact continuousOn_gJc x s (hdom x hx).1 (hdom x hx).2 hR
  have hderiv : ∀ x ∈ Icc (c - δ) (c + δ), ∀ θ ∈ Icc (0:ℝ) (π / 2),
      HasDerivAt (fun z => gJc z s θ) (gJpp x s θ) x := by
    intro x hx θ _
    exact hasDerivAt_gJc_c x s θ (hdom x hx).1 (hdom x hx).2 hR
  have hd := hasDerivAt_integral_of_pair_continuous (F := fun x θ => gJc x s θ)
    (F' := fun x θ => gJpp x s θ) (c := c) (δ := δ) hδ hFcont hderiv
    (continuousOn_gJpp_pair s c δ hδ hdom hR)
  simpa [JsDeriv, JsDeriv2] using hd

end CD005Scalar
