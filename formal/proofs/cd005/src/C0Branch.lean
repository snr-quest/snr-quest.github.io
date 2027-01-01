import DerivSigns
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology

namespace CD005Scalar

def Pval (c s : ℝ) : ℝ := Is c s - Js c s

lemma hasDerivAt_Pval (c s : ℝ) (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) :
    HasDerivAt (fun z => Pval z s) (IsDeriv c s - JsDeriv c s) c := by
  have h1 := hasDerivAt_Is' c s hA hc
  have h2 := hasDerivAt_Js' c s hA hc hR
  have h := h1.sub h2
  convert h using 1
  funext z
  rfl

lemma Pval_strictAnti (s : ℝ) (hs : s ∈ Icc sLo sHi) {c1 c2 : ℝ}
    (hA : Abar s < c1) (hc : c2 < -1) (h12 : c1 < c2) :
    Pval c2 s < Pval c1 s := by
  have hopen := window_mem_open hs
  have hR : 1 < Rbar s := one_lt_Rbar hopen.1 hopen.2
  have hcont : ContinuousOn (fun z => Pval z s) (Icc c1 c2) := by
    intro x hx
    have hxA : Abar s < x := by linarith [hx.1]
    have hxc : x < -1 := by linarith [hx.2, hc]
    exact (hasDerivAt_Pval x s hxA hxc hR).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioo c1 c2,
      HasDerivAt (fun z => Pval z s) (IsDeriv x s - JsDeriv x s) x := by
    intro x hx
    have hxA : Abar s < x := by linarith [hx.1]
    have hxc : x < -1 := by linarith [hx.2, hc]
    exact hasDerivAt_Pval x s hxA hxc hR
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun z => Pval z s)
    (fun x => IsDeriv x s - JsDeriv x s) h12 hcont hderiv
  have hξA : Abar s < ξ := by linarith [hξ.1]
  have hξc : ξ < -1 := by linarith [hξ.2, hc]
  have hneg := Deriv_comparison ξ s hs hξA hξc hR
  have hslope : (Pval c2 s - Pval c1 s) / (c2 - c1) = IsDeriv ξ s - JsDeriv ξ s := by
    rw [← hξeq]
  have hden : 0 < c2 - c1 := by linarith
  have hnum_neg : Pval c2 s - Pval c1 s < 0 := by
    have : (Pval c2 s - Pval c1 s) / (c2 - c1) < 0 := by
      rw [hslope]
      exact sub_neg.mpr hneg.1
    have hmul := mul_lt_mul_of_pos_right this hden
    field_simp [hden.ne'] at hmul
    linarith
  linarith

lemma Pval_pos_at_left' (s : ℝ) (hs : s ∈ Icc sLo sHi) :
    0 < Pval (Abar s + 1 / 1000) s := by
  simpa [Pval] using Pval_pos_at_left s hs

lemma Pval_neg_at_right' (s : ℝ) (hs : s ∈ Icc sLo sHi) :
    Pval (-1 - 1 / 1000) s < 0 := by
  simpa [Pval] using Pval_neg_at_right s hs

lemma exists_c0 (s : ℝ) (hs : s ∈ Icc sLo sHi) :
    ∃ c : ℝ, Abar s < c ∧ c < -1 ∧ Pval c s = 0 := by
  have hA := Abar_window_coarse hs
  have hopen := window_mem_open hs
  have hR : 1 < Rbar s := one_lt_Rbar hopen.1 hopen.2
  set c1 : ℝ := Abar s + 1 / 1000 with hc1def
  set c2 : ℝ := -1 - 1 / 1000 with hc2def
  have hc2val : c2 = (-1001 : ℝ) / 1000 := by rw [hc2def]; norm_num
  have hc12 : c1 < c2 := by rw [hc1def, hc2def]; linarith [hA.2]
  have hcont : ContinuousOn (fun z => Pval z s) (Icc c1 c2) := by
    intro x hx
    have hxA : Abar s < x := by linarith [hx.1, hc1def]
    have hxc : x < -1 := by linarith [hx.2, hc2def]
    exact (hasDerivAt_Pval x s hxA hxc hR).continuousAt.continuousWithinAt
  have hp1 : 0 < Pval c1 s := Pval_pos_at_left' s hs
  have hp2 : Pval c2 s < 0 := Pval_neg_at_right' s hs
  have hmem : (0 : ℝ) ∈ Icc (Pval c2 s) (Pval c1 s) := ⟨hp2.le, hp1.le⟩
  have himg := intermediate_value_Icc' hc12.le hcont hmem
  obtain ⟨c, hcIcc, hcP⟩ := himg
  refine ⟨c, ?_, ?_, hcP⟩
  · have : c1 ≤ c := hcIcc.1
    linarith [hc1def]
  · have : c ≤ c2 := hcIcc.2
    linarith [hc2def]

lemma exists_unique_c0 (s : ℝ) (hs : s ∈ Icc sLo sHi) :
    ∃! c : ℝ, Abar s < c ∧ c < -1 ∧ Pval c s = 0 := by
  obtain ⟨c, hA, hc, hP⟩ := exists_c0 s hs
  refine ⟨c, ⟨hA, hc, hP⟩, ?_⟩
  intro c' hc'
  rcases lt_trichotomy c' c with hlt | heq | hgt
  · have hlt' := Pval_strictAnti s hs hc'.1 hc hlt
    rw [hc'.2.2, hP] at hlt'
    exact absurd hlt' (lt_irrefl 0)
  · exact heq
  · have hlt' := Pval_strictAnti s hs hA hc'.2.1 hgt
    rw [hP, hc'.2.2] at hlt'
    exact absurd hlt' (lt_irrefl 0)

lemma Pval_deriv_le_neg (c s : ℝ) (hs : s ∈ Icc sLo sHi) (hA : Abar s < c) (hc : c < -1)
    (hR : 1 < Rbar s) : IsDeriv c s - JsDeriv c s ≤ -(1 : ℝ) / 100 := by
  have hAcoarse := Abar_window_coarse hs
  have hRcoarse := Rbar_window_coarse hs
  have hRlower := Rbar_window_lower hs
  have hpi := pi_bounds
  have hαpos : 0 < -1 - Abar s := by linarith [hAcoarse.2]
  have hαlow : 59 < -1 - Abar s := by linarith [hAcoarse.2]
  have hαup : -1 - Abar s < 60 := by linarith [hAcoarse.1]
  have hwpos : 0 < 1 - c := by linarith
  have hwle : 1 - c ≤ 62 := by linarith [hA, hAcoarse.1]
  have hwpos' : 0 ≤ 1 - c := hwpos.le
  have hvpos : 0 < Rbar s - 1 := by linarith [hR]
  have hvup : Rbar s - 1 < (3 : ℝ) / 2 := by linarith [hRcoarse]
  have hA2 : 2 * (1 - Abar s) * (1 - c) = 2 * ((-1 - Abar s) + 2) * (1 - c) := by ring
  -- IsDeriv lower bound and JsDeriv upper bound
  have hY := IsDeriv_bound c s hA hc
  have hX := JsDeriv_bound c s hs hA hc hR
  -- factor the two bounds by 1/sqrt(1-c)
  have hsqrw : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr hwpos
  have hYfac : (π / 2) / Real.sqrt ((-1 - Abar s) * (1 - c)) =
      (1 / Real.sqrt (1 - c)) * ((π / 2) / Real.sqrt (-1 - Abar s)) := by
    rw [Real.sqrt_mul hαpos.le]
    field_simp [(Real.sqrt_pos.mpr hαpos).ne', hsqrw.ne']
  have hXfac : Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) =
      (1 / Real.sqrt (1 - c)) *
        (Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s))) := by
    have h2pos : 0 < 2 * (1 - Abar s) := by linarith [hAcoarse.1]
    rw [show 2 * (1 - Abar s) * (1 - c) = (2 * (1 - Abar s)) * (1 - c) by ring,
      Real.sqrt_mul h2pos.le]
    field_simp [(Real.sqrt_pos.mpr h2pos).ne', hsqrw.ne']
  -- bound the bracket B = (pi/2)/sqrt(alpha) - sqrt(v)/sqrt(2(1-A))
  have hsqrtα_lt8 : Real.sqrt (-1 - Abar s) < 8 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 8)]
    linarith
  have hterm1 : (392 : ℝ) / 2000 < (π / 2) / Real.sqrt (-1 - Abar s) := by
    have h1 : (392 : ℝ) / 2000 < (π / 2) / 8 := by
      have : (π / 2) > 1.57 := by linarith [hpi.1]
      have : (1.57 : ℝ) / 8 = 157 / 800 := by norm_num
      rw [show (392:ℝ)/2000 = 49/250 by norm_num]
      rw [div_eq_mul_inv]
      nlinarith [this, show (0:ℝ) < 1/8 by norm_num]
    have h2 : (π / 2) / 8 < (π / 2) / Real.sqrt (-1 - Abar s) := by
      have hpos : 0 < Real.sqrt (-1 - Abar s) := Real.sqrt_pos.mpr hαpos
      rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 8) hpos]
      have hpipos : 0 < π / 2 := by positivity
      nlinarith [hsqrtα_lt8, hpipos]
    linarith
  have hsqrtv_lt : Real.sqrt (Rbar s - 1) < (123 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 123 / 100)]
    nlinarith [hvup]
  have hsqrtden_gt : (11 : ℝ) < Real.sqrt (2 * (1 - Abar s)) := by
    have h2A : 2 * (1 - Abar s) > 122 := by linarith [hAcoarse.2, hA]
    -- wait 1-A = alpha+2 > 61 since alpha>59
    have hα : 1 - Abar s = (-1 - Abar s) + 2 := by ring
    have : (1 : ℝ) - Abar s > 61 := by linarith [hαlow]
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 11)]
    norm_num
    nlinarith
  have hterm2 : Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s)) < (112 : ℝ) / 1000 := by
    have hdenpos : 0 < Real.sqrt (2 * (1 - Abar s)) := Real.sqrt_pos.mpr (by linarith [hAcoarse.1])
    have hnumpos : 0 ≤ Real.sqrt (Rbar s - 1) := Real.sqrt_nonneg _
    rw [div_lt_iff₀ hdenpos]
    have h1 : Real.sqrt (Rbar s - 1) < 123 / 100 := hsqrtv_lt
    have h2 : (11 : ℝ) < Real.sqrt (2 * (1 - Abar s)) := hsqrtden_gt
    have h3 : Real.sqrt (Rbar s - 1) * (11 : ℝ) < (123 / 100) * Real.sqrt (2 * (1 - Abar s)) := by
      nlinarith [h1, h2, hnumpos, hdenpos]
    nlinarith [h1, h2, hnumpos, hdenpos]
  have hB : (84 : ℝ) / 1000 < (π / 2) / Real.sqrt (-1 - Abar s) -
      Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s)) := by linarith
  have hinv : (1 : ℝ) / 8 ≤ 1 / Real.sqrt (1 - c) := by
    have hsqrt_lt : Real.sqrt (1 - c) < 8 := by
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 8)]
      nlinarith
    -- 1/8 < 1/sqrt
    have hpos : 0 < Real.sqrt (1 - c) := hsqrw
    have := one_div_lt_one_div_of_lt hpos hsqrt_lt -- maybe orientation
    linarith
  have hgap : (1 : ℝ) / 100 ≤ (π / 2) / Real.sqrt ((-1 - Abar s) * (1 - c)) -
      Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) := by
    rw [hYfac, hXfac, ← mul_sub]
    have hlinv : 0 < 1 / Real.sqrt (1 - c) := by positivity
    have : (84 : ℝ) / 1000 * (1 / 8) ≤
        (1 / Real.sqrt (1 - c)) * ((π / 2) / Real.sqrt (-1 - Abar s) -
          Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s))) := by
      have hBle : (84 : ℝ) / 1000 ≤
          (π / 2) / Real.sqrt (-1 - Abar s) - Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s)) := hB.le
      nlinarith [hinv, hlinv, hB]
    norm_num at this ⊢
    linarith
  -- conclude
  have hA1 : (π / 2) / Real.sqrt ((-1 - Abar s) * (1 - c)) ≤ -IsDeriv c s := hY
  have hB1 : -JsDeriv c s ≤ Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) := hX
  linarith

lemma Pval_sub_le (s : ℝ) (hs : s ∈ Icc sLo sHi) {c1 c2 : ℝ}
    (hA : Abar s < c1) (hc : c2 < -1) (h12 : c1 < c2) :
    Pval c2 s - Pval c1 s ≤ -((1 : ℝ) / 100) * (c2 - c1) := by
  have hopen := window_mem_open hs
  have hR : 1 < Rbar s := one_lt_Rbar hopen.1 hopen.2
  have hcont : ContinuousOn (fun z => Pval z s) (Icc c1 c2) := by
    intro x hx
    have hxA : Abar s < x := by linarith [hx.1]
    have hxc : x < -1 := by linarith [hx.2, hc]
    exact (hasDerivAt_Pval x s hxA hxc hR).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioo c1 c2,
      HasDerivAt (fun z => Pval z s) (IsDeriv x s - JsDeriv x s) x := by
    intro x hx
    have hxA : Abar s < x := by linarith [hx.1]
    have hxc : x < -1 := by linarith [hx.2, hc]
    exact hasDerivAt_Pval x s hxA hxc hR
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun z => Pval z s)
    (fun x => IsDeriv x s - JsDeriv x s) h12 hcont hderiv
  have hξA : Abar s < ξ := by linarith [hξ.1]
  have hξc : ξ < -1 := by linarith [hξ.2, hc]
  have hderb := Pval_deriv_le_neg ξ s hs hξA hξc hR
  have hslope : (Pval c2 s - Pval c1 s) / (c2 - c1) = IsDeriv ξ s - JsDeriv ξ s := by
    rw [← hξeq]
  have hden : 0 < c2 - c1 := by linarith
  have hdiv : (Pval c2 s - Pval c1 s) / (c2 - c1) ≤ -(1 : ℝ) / 100 := by
    rw [hslope]; exact hderb
  have hmul := (div_le_iff₀ hden).mp hdiv
  linarith

noncomputable def c0Fun (s : ℝ) : ℝ :=
  if hs : s ∈ Icc sLo sHi then Classical.choose (exists_c0 s hs) else 0

lemma c0Fun_spec {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    Abar s < c0Fun s ∧ c0Fun s < -1 ∧ Pval (c0Fun s) s = 0 := by
  unfold c0Fun
  rw [dif_pos hs]
  exact Classical.choose_spec (exists_c0 s hs)

lemma c0Fun_unique {s c : ℝ} (hs : s ∈ Icc sLo sHi)
    (hA : Abar s < c) (hc : c < -1) (hP : Pval c s = 0) : c = c0Fun s := by
  obtain ⟨hA0, hc0, hP0⟩ := c0Fun_spec hs
  rcases lt_trichotomy c (c0Fun s) with hlt | heq | hgt
  · have h := Pval_sub_le s hs hA hc0 hlt
    rw [hP, hP0] at h
    nlinarith
  · exact heq
  · have h := Pval_sub_le s hs hA0 hc hgt
    rw [hP0, hP] at h
    nlinarith

/-- Quantitative branch-separation gap for the zero-growth branch `c0`:
`|Pval c s| ≥ |c - c0Fun s| / 100` everywhere in the scalar domain. -/
lemma Pval_quant_gap {s c : ℝ} (hs : s ∈ Icc sLo sHi)
    (hA : Abar s < c) (hc : c < -1) :
    |c - c0Fun s| / 100 ≤ |Pval c s| := by
  obtain ⟨hA0, hc0, hP0⟩ := c0Fun_spec hs
  rcases le_total c (c0Fun s) with hle | hge
  · rcases eq_or_lt_of_le hle with heq | hlt
    · subst heq; simp [hP0]
    · have h := Pval_sub_le s hs hA hc0 hlt
      rw [hP0] at h
      have hPpos : 0 < Pval c s := by nlinarith
      rw [abs_of_pos hPpos]
      rw [show c - c0Fun s = -(c0Fun s - c) by ring, abs_neg,
        abs_of_pos (by linarith : 0 < c0Fun s - c)]
      linarith
  · rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq; simp [hP0]
    · have h := Pval_sub_le s hs hA0 hc hgt
      rw [hP0] at h
      have hPneg : Pval c s < 0 := by nlinarith
      rw [abs_of_neg hPneg]
      rw [abs_of_pos (by linarith : 0 < c - c0Fun s)]
      linarith

lemma Pval_pos_of_gt_A' (s c : ℝ) (hs : s ∈ Icc sLo sHi)
    (hA1 : Abar s < c) (hc1 : c < -1) (hulow : (58 : ℝ) < -1 - c) :
    0 < Pval c s := by
  have h := Pval_pos_of_gt_A s c hs hA1 hc1 hulow
  simpa [Pval] using h

lemma Pval_pos_at_neg60 (s : ℝ) (hs : s ∈ Icc sLo sHi) :
    0 < Pval (-60) s := by
  have hA := Abar_window_coarse hs
  have h := Pval_pos_of_gt_A' s (-60) hs (by linarith [hA.2]) (by norm_num)
    (by norm_num)
  exact h

lemma c0Fun_gt_neg60 {s : ℝ} (hs : s ∈ Icc sLo sHi) : (-60 : ℝ) < c0Fun s := by
  obtain ⟨hA, hc, hP⟩ := c0Fun_spec hs
  have hpos := Pval_pos_at_neg60 s hs
  rcases lt_trichotomy (c0Fun s) (-60) with hlt | heq | hgt
  · have hmono := Pval_strictAnti s hs hA (by norm_num : (-60 : ℝ) < -1) hlt
    rw [hP] at hmono
    linarith
  · rw [heq] at hP
    linarith
  · exact hgt

end CD005Scalar



