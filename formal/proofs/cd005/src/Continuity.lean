import C0Branch
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology

namespace CD005Scalar

lemma continuous_sin_pi_mul : Continuous (fun s : ℝ => Real.sin (π * s)) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

lemma continuous_cos_pi_mul : Continuous (fun s : ℝ => Real.cos (π * s)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

lemma continuousOn_Abar_window : ContinuousOn Abar (Icc sLo sHi) := by
  have hnum : Continuous (fun s : ℝ => 1 + Real.cos (π / 8) * Real.cos (π * s)) :=
    continuous_const.add (continuous_const.mul continuous_cos_pi_mul)
  have hden : Continuous (fun s : ℝ => Real.sin (π / 8) * Real.sin (π * s)) :=
    continuous_const.mul continuous_sin_pi_mul
  have h := (hnum.neg).continuousOn.div hden.continuousOn (by
    intro s hs
    have hw := sin_cos_pi_mul_window_bounds hs
    have h8 := sin_cos_pi_div_eight_bounds
    have h1 : 0 < Real.sin (π * s) := by linarith [hw.1]
    have h2 : 0 < Real.sin (π / 8) := by linarith [h8.1]
    positivity)
  have hfun : Abar = fun s : ℝ => (-(1 + Real.cos (π / 8) * Real.cos (π * s))) /
      (Real.sin (π / 8) * Real.sin (π * s)) := by
    funext s; unfold Abar; ring
  rw [hfun]
  exact h

lemma continuousOn_Rbar_window : ContinuousOn Rbar (Icc sLo sHi) := by
  have hnum : Continuous (fun s : ℝ => 1 - Real.cos (π / 8) * Real.cos (π * s)) :=
    continuous_const.sub (continuous_const.mul continuous_cos_pi_mul)
  have hden : Continuous (fun s : ℝ => Real.sin (π / 8) * Real.sin (π * s)) :=
    continuous_const.mul continuous_sin_pi_mul
  have h := hnum.continuousOn.div hden.continuousOn (by
    intro s hs
    have hw := sin_cos_pi_mul_window_bounds hs
    have h8 := sin_cos_pi_div_eight_bounds
    have h1 : 0 < Real.sin (π * s) := by linarith [hw.1]
    have h2 : 0 < Real.sin (π / 8) := by linarith [h8.1]
    positivity)
  unfold Rbar
  exact h

lemma continuousOn_Is_in_s_of_subset (c : ℝ) {T : Set ℝ} (hT : T ⊆ Icc sLo sHi)
    (hcA : ∀ s ∈ T, Abar s < c) (hc : c < -1) :
    ContinuousOn (fun s => Is c s) T := by
  rw [continuousOn_iff_continuous_restrict]
  set S : Set ℝ := T with hS
  have hAcont : Continuous (fun s : S => Abar s.1) :=
    (continuousOn_Abar_window.mono hT).restrict
  have hf : Continuous (Function.uncurry (fun (s : S) (θ : ℝ) => gIth c s.1 θ)) := by
    have hsin : Continuous (fun p : S × ℝ => Real.sin p.2) := Real.continuous_sin.comp continuous_snd
    have hcos : Continuous (fun p : S × ℝ => Real.cos p.2) := Real.continuous_cos.comp continuous_snd
    have hsin2 : Continuous (fun p : S × ℝ => Real.sin p.2 ^ 2) := hsin.pow 2
    have hcos2 : Continuous (fun p : S × ℝ => Real.cos p.2 ^ 2) := hcos.pow 2
    have hnum : Continuous (fun p : S × ℝ => 2 * (-1 - c) * Real.sin p.2 ^ 2) :=
      (continuous_const.mul continuous_const).mul hsin2
    have ht : Continuous (fun p : S × ℝ => c + (-1 - c) * Real.sin p.2 ^ 2) :=
      continuous_const.add (continuous_const.mul hsin2)
    have hdenarg : Continuous (fun p : S × ℝ =>
        ((c + (-1 - c) * Real.sin p.2 ^ 2) - Abar p.1.1) *
          (2 + (-1 - c) * Real.cos p.2 ^ 2)) :=
      (ht.sub (hAcont.comp continuous_fst)).mul
        (continuous_const.add (continuous_const.mul hcos2))
    have hdenpos : ∀ p : S × ℝ, 0 <
        ((c + (-1 - c) * Real.sin p.2 ^ 2) - Abar p.1.1) *
          (2 + (-1 - c) * Real.cos p.2 ^ 2) := by
      intro p; exact QI_pos (hcA p.1.1 p.1.2) hc p.2
    have hsqrt : Continuous (fun p : S × ℝ => Real.sqrt (
        ((c + (-1 - c) * Real.sin p.2 ^ 2) - Abar p.1.1) *
          (2 + (-1 - c) * Real.cos p.2 ^ 2))) := hdenarg.sqrt
    have hdiv := hnum.div hsqrt (fun p => (Real.sqrt_pos.mpr (hdenpos p)).ne')
    unfold Function.uncurry gIth
    exact hdiv
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (s : S) (θ : ℝ) => gIth c s.1 θ) hf 0 (π / 2)
  convert hint using 1
  funext s
  change Is c s.1 = ∫ (θ : ℝ) in (0:ℝ)..(π / 2), gIth c s.1 θ
  exact Is_eq_theta c s.1 hc (hcA s.1 s.2)

lemma continuousOn_Is_in_s (c : ℝ)
    (hcA : ∀ s ∈ Icc sLo sHi, Abar s < c) (hc : c < -1) :
    ContinuousOn (fun s => Is c s) (Icc sLo sHi) :=
  continuousOn_Is_in_s_of_subset c subset_rfl hcA hc

lemma continuousOn_Js_in_s_of_subset (c : ℝ) {T : Set ℝ} (hT : T ⊆ Icc sLo sHi)
    (hcA : ∀ s ∈ T, Abar s < c) (hc : c < -1) :
    ContinuousOn (fun s => Js c s) T := by
  rw [continuousOn_iff_continuous_restrict]
  set S : Set ℝ := T with hS
  have hAcont : Continuous (fun s : S => Abar s.1) :=
    (continuousOn_Abar_window.mono hT).restrict
  have hRcont : Continuous (fun s : S => Rbar s.1) :=
    (continuousOn_Rbar_window.mono hT).restrict
  have hf : Continuous (Function.uncurry (fun (s : S) (θ : ℝ) => gJth c s.1 θ)) := by
    have hsin : Continuous (fun p : S × ℝ => Real.sin p.2) := Real.continuous_sin.comp continuous_snd
    have hcos : Continuous (fun p : S × ℝ => Real.cos p.2) := Real.continuous_cos.comp continuous_snd
    have hsin2 : Continuous (fun p : S × ℝ => Real.sin p.2 ^ 2) := hsin.pow 2
    have hvcont : Continuous (fun p : S × ℝ => Rbar p.1.1 - 1) :=
      (hRcont.comp continuous_fst).sub continuous_const
    have ht : Continuous (fun p : S × ℝ => 1 + (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2) :=
      continuous_const.add (hvcont.mul hsin2)
    have hsqrt1 : Continuous (fun p : S × ℝ => Real.sqrt (Rbar p.1.1 - 1)) := hvcont.sqrt
    have hsqrt2 : Continuous (fun p : S × ℝ => Real.sqrt (1 + (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2 - c)) :=
      (ht.sub continuous_const).sqrt
    have hnum : Continuous (fun p : S × ℝ => 2 * Real.sqrt (Rbar p.1.1 - 1) * Real.cos p.2 *
        Real.sqrt (1 + (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2 - c)) :=
      ((continuous_const.mul hsqrt1).mul hcos).mul hsqrt2
    have hdenarg : Continuous (fun p : S × ℝ =>
        ((1 + (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2) - Abar p.1.1) *
          (2 + (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2)) :=
      (ht.sub (hAcont.comp continuous_fst)).mul (continuous_const.add (hvcont.mul hsin2))
    have hdenpos : ∀ p : S × ℝ, 0 <
        ((1 + (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2) - Abar p.1.1) *
          (2 + (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2) := by
      intro p
      have hop := window_mem_open (hT p.1.2)
      have hR1 := one_lt_Rbar hop.1 hop.2
      have hA1 := hcA p.1.1 p.1.2
      have h1 : 0 < 1 + (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2 - Abar p.1.1 := by
        have : 0 ≤ (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2 := by positivity
        linarith
      have h2 : 0 < 2 + (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2 := by positivity
      exact mul_pos h1 h2
    have hsqrtden : Continuous (fun p : S × ℝ => Real.sqrt (
        ((1 + (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2) - Abar p.1.1) *
          (2 + (Rbar p.1.1 - 1) * Real.sin p.2 ^ 2))) := hdenarg.sqrt
    have hdiv := hnum.div hsqrtden (fun p => (Real.sqrt_pos.mpr (hdenpos p)).ne')
    unfold Function.uncurry gJth
    exact hdiv
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (s : S) (θ : ℝ) => gJth c s.1 θ) hf 0 (π / 2)
  convert hint using 1
  funext s
  change Js c s.1 = ∫ (θ : ℝ) in (0:ℝ)..(π / 2), gJth c s.1 θ
  exact Js_eq_theta c s.1 (hcA s.1 s.2) hc
    (one_lt_Rbar (window_mem_open (hT s.2)).1 (window_mem_open (hT s.2)).2)

lemma continuousOn_Js_in_s (c : ℝ)
    (hcA : ∀ s ∈ Icc sLo sHi, Abar s < c) (hc : c < -1) :
    ContinuousOn (fun s => Js c s) (Icc sLo sHi) :=
  continuousOn_Js_in_s_of_subset c subset_rfl hcA hc

lemma continuousOn_Pval_in_s_of_subset (c : ℝ) {T : Set ℝ} (hT : T ⊆ Icc sLo sHi)
    (hcA : ∀ s ∈ T, Abar s < c) (hc : c < -1) :
    ContinuousOn (fun s => Pval c s) T := by
  exact (continuousOn_Is_in_s_of_subset c hT hcA hc).sub
    (continuousOn_Js_in_s_of_subset c hT hcA hc)


lemma continuousWithinAt_c0Fun {s0 : ℝ} (hs0 : s0 ∈ Icc sLo sHi) :
    ContinuousWithinAt c0Fun (Icc sLo sHi) s0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨hA0, hc0, hP0⟩ := c0Fun_spec hs0
  set c00 : ℝ := c0Fun s0 with hc00
  set η : ℝ := min (ε / 2) (min ((c00 - Abar s0) / 2) ((-1 - c00) / 2)) with hηdef
  have hηpos : 0 < η := by
    rw [hηdef]
    apply lt_min (by linarith)
    exact lt_min (by linarith) (by linarith)
  have hηε : η < ε := by
    have h1 : η ≤ ε / 2 := by rw [hηdef]; exact min_le_left _ _
    linarith
  have hηA : η < c00 - Abar s0 := by
    have h1 : η ≤ min ((c00 - Abar s0) / 2) ((-1 - c00) / 2) := by
      rw [hηdef]; exact min_le_right _ _
    have h2 : min ((c00 - Abar s0) / 2) ((-1 - c00) / 2) ≤ (c00 - Abar s0) / 2 := min_le_left _ _
    linarith [hA0]
  have hη1 : η < -1 - c00 := by
    have h1 : η ≤ min ((c00 - Abar s0) / 2) ((-1 - c00) / 2) := by
      rw [hηdef]; exact min_le_right _ _
    have h2 : min ((c00 - Abar s0) / 2) ((-1 - c00) / 2) ≤ (-1 - c00) / 2 := min_le_right _ _
    linarith [hc0]
  set cm : ℝ := c00 - η with hcmdef
  set cp : ℝ := c00 + η with hcpdef
  have hcmA : Abar s0 < cm := by rw [hcmdef]; linarith
  have hcm1 : cm < -1 := by rw [hcmdef]; linarith
  have hcpA : Abar s0 < cp := by rw [hcpdef]; linarith [hA0, hηpos]
  have hcp1 : cp < -1 := by rw [hcpdef]; linarith
  have hcm_lt_c00 : cm < c00 := by rw [hcmdef]; linarith
  have hc00_lt_cp : c00 < cp := by rw [hcpdef]; linarith
  have hPcm0 : 0 < Pval cm s0 := by
    have hmono := Pval_strictAnti s0 hs0 hcmA hc0 hcm_lt_c00
    rw [hP0] at hmono
    exact hmono
  have hPcp0 : Pval cp s0 < 0 := by
    have hmono := Pval_strictAnti s0 hs0 hA0 hcp1 hc00_lt_cp
    rw [hP0] at hmono
    exact hmono
  -- T = points of the window where Abar s < cm
  set T : Set ℝ := Icc sLo sHi ∩ {s | Abar s < cm} with hTdef
  have hTIcc : T ⊆ Icc sLo sHi := fun x hx => hx.1
  have hs0T : s0 ∈ T := ⟨hs0, hcmA⟩
  have hcont_cm : ContinuousOn (fun s => Pval cm s) T :=
    continuousOn_Pval_in_s_of_subset cm hTIcc (fun s hs => hs.2) hcm1
  have hcm_lt_cp : cm < cp := by linarith
  have hcont_cp : ContinuousOn (fun s => Pval cp s) T :=
    continuousOn_Pval_in_s_of_subset cp hTIcc (fun s hs => lt_trans hs.2 hcm_lt_cp) hcp1
  have hcwat_cm := hcont_cm.continuousWithinAt hs0T
  have hcwat_cp := hcont_cp.continuousWithinAt hs0T
  -- also Abar is continuous at s0 inside the window
  have hAb_cwat : ContinuousWithinAt Abar (Icc sLo sHi) s0 :=
    continuousOn_Abar_window.continuousWithinAt hs0
  obtain ⟨δ0, hδ0, hδ0p⟩ := (Metric.continuousWithinAt_iff.mp hAb_cwat) (cm - Abar s0) (by linarith)
  obtain ⟨δ1, hδ1, hδ1p⟩ := (Metric.continuousWithinAt_iff.mp hcwat_cm) (Pval cm s0) hPcm0
  obtain ⟨δ2, hδ2, hδ2p⟩ := (Metric.continuousWithinAt_iff.mp hcwat_cp) (-Pval cp s0) (by linarith)
  refine ⟨min δ0 (min δ1 δ2), lt_min hδ0 (lt_min hδ1 hδ2), ?_⟩
  intro s hsIcc hdist
  have hd0 : dist s s0 < δ0 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd1 : dist s s0 < δ1 :=
    lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
  have hd2 : dist s s0 < δ2 :=
    lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
  have hAb_lt : Abar s < cm := by
    have hlt := hδ0p hsIcc hd0
    rw [Real.dist_eq] at hlt
    have hab := abs_lt.mp hlt
    linarith
  have hsT : s ∈ T := ⟨hsIcc, hAb_lt⟩
  have hsign_m : 0 < Pval cm s := by
    have hlt := hδ1p hsT hd1
    have hpos := hPcm0
    rw [Real.dist_eq] at hlt
    have := (abs_lt.mp hlt).1
    linarith
  have hsign_p : Pval cp s < 0 := by
    have hlt := hδ2p hsT hd2
    have hneg := hPcp0
    rw [Real.dist_eq] at hlt
    have := (abs_lt.mp hlt).2
    linarith
  rw [Real.dist_eq]
  -- show c0Fun s ∈ (cm, cp), hence distance to c00 < η < ε
  have hopen := window_mem_open hsIcc
  have hR : 1 < Rbar s := one_lt_Rbar hopen.1 hopen.2
  have hcont_c : ContinuousOn (fun c => Pval c s) (Icc cm cp) := by
    intro c hc
    have hcA : Abar s < c := by linarith [hAb_lt, hc.1]
    have hc1 : c < -1 := by linarith [hc.2, hcp1]
    exact (hasDerivAt_Pval c s hcA hc1 hR).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Icc (Pval cp s) (Pval cm s) := ⟨hsign_p.le, hsign_m.le⟩
  have himg := intermediate_value_Icc' (by linarith : cm ≤ cp) hcont_c hmem
  obtain ⟨c, hcIcc, hcP⟩ := himg
  have hcA : Abar s < c := by linarith [hAb_lt, hcIcc.1]
  have hc1 : c < -1 := by linarith [hcIcc.2, hcp1]
  have hceq : c = c0Fun s := c0Fun_unique hsIcc hcA hc1 hcP
  rw [hceq] at hcIcc
  have habs : |c0Fun s - c00| ≤ η := by
    rw [abs_le]
    constructor <;> linarith [hcIcc.1, hcIcc.2, hcmdef, hcpdef]
  linarith

lemma continuousOn_c0Fun : ContinuousOn c0Fun (Icc sLo sHi) := by
  intro s hs
  exact continuousWithinAt_c0Fun hs


lemma continuousOn_Is_joint {c1 c2 : ℝ}
    (hdom : ∀ c ∈ Icc c1 c2, ∀ s ∈ Icc sLo sHi, Abar s < c ∧ c < -1) :
    ContinuousOn (fun p : ℝ × ℝ => Is p.1 p.2) (Icc c1 c2 ×ˢ Icc sLo sHi) := by
  rw [continuousOn_iff_continuous_restrict]
  set R : Set (ℝ × ℝ) := Icc c1 c2 ×ˢ Icc sLo sHi with hRdef
  have hval : Continuous (fun p : R => p.1) := continuous_subtype_val
  have hcproj : Continuous (fun p : R => p.1.1) := continuous_fst.comp hval
  have hsproj : Continuous (fun p : R => p.1.2) := continuous_snd.comp hval
  have hAcont : Continuous (fun p : R => Abar p.1.2) :=
    continuousOn_Abar_window.comp_continuous hsproj (by intro p; exact p.2.2)
  have hf : Continuous (Function.uncurry (fun (p : R) (θ : ℝ) => gIth p.1.1 p.1.2 θ)) := by
    have hsin : Continuous (fun q : R × ℝ => Real.sin q.2) := Real.continuous_sin.comp continuous_snd
    have hcos : Continuous (fun q : R × ℝ => Real.cos q.2) := Real.continuous_cos.comp continuous_snd
    have hsin2 : Continuous (fun q : R × ℝ => Real.sin q.2 ^ 2) := hsin.pow 2
    have hcos2 : Continuous (fun q : R × ℝ => Real.cos q.2 ^ 2) := hcos.pow 2
    have hc' : Continuous (fun q : R × ℝ => q.1.1.1) := hcproj.comp continuous_fst
    have hA' : Continuous (fun q : R × ℝ => Abar q.1.1.2) := hAcont.comp continuous_fst
    have hu : Continuous (fun q : R × ℝ => -1 - q.1.1.1) := continuous_const.sub hc'
    have hnum : Continuous (fun q : R × ℝ => 2 * (-1 - q.1.1.1) * Real.sin q.2 ^ 2) :=
      (continuous_const.mul hu).mul hsin2
    have ht : Continuous (fun q : R × ℝ => q.1.1.1 + (-1 - q.1.1.1) * Real.sin q.2 ^ 2) :=
      hc'.add (hu.mul hsin2)
    have hdenarg : Continuous (fun q : R × ℝ =>
        ((q.1.1.1 + (-1 - q.1.1.1) * Real.sin q.2 ^ 2) - Abar q.1.1.2) *
          (2 + (-1 - q.1.1.1) * Real.cos q.2 ^ 2)) :=
      (ht.sub hA').mul (continuous_const.add (hu.mul hcos2))
    have hdenpos : ∀ q : R × ℝ, 0 <
        ((q.1.1.1 + (-1 - q.1.1.1) * Real.sin q.2 ^ 2) - Abar q.1.1.2) *
          (2 + (-1 - q.1.1.1) * Real.cos q.2 ^ 2) := by
      intro q
      have hd := hdom q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2
      exact QI_pos hd.1 hd.2 q.2
    have hsqrt : Continuous (fun q : R × ℝ => Real.sqrt (
        ((q.1.1.1 + (-1 - q.1.1.1) * Real.sin q.2 ^ 2) - Abar q.1.1.2) *
          (2 + (-1 - q.1.1.1) * Real.cos q.2 ^ 2))) := hdenarg.sqrt
    have hdiv := hnum.div hsqrt (fun q => (Real.sqrt_pos.mpr (hdenpos q)).ne')
    unfold Function.uncurry gIth
    exact hdiv
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (p : R) (θ : ℝ) => gIth p.1.1 p.1.2 θ) hf 0 (π / 2)
  convert hint using 1
  funext p
  change Is p.1.1 p.1.2 = ∫ (θ : ℝ) in (0:ℝ)..(π / 2), gIth p.1.1 p.1.2 θ
  exact Is_eq_theta p.1.1 p.1.2 (hdom p.1.1 p.2.1 p.1.2 p.2.2).2
    (hdom p.1.1 p.2.1 p.1.2 p.2.2).1

lemma continuousOn_Js_joint {c1 c2 : ℝ}
    (hdom : ∀ c ∈ Icc c1 c2, ∀ s ∈ Icc sLo sHi, Abar s < c ∧ c < -1) :
    ContinuousOn (fun p : ℝ × ℝ => Js p.1 p.2) (Icc c1 c2 ×ˢ Icc sLo sHi) := by
  rw [continuousOn_iff_continuous_restrict]
  set R : Set (ℝ × ℝ) := Icc c1 c2 ×ˢ Icc sLo sHi with hRdef
  have hval : Continuous (fun p : R => p.1) := continuous_subtype_val
  have hcproj : Continuous (fun p : R => p.1.1) := continuous_fst.comp hval
  have hsproj : Continuous (fun p : R => p.1.2) := continuous_snd.comp hval
  have hAcont : Continuous (fun p : R => Abar p.1.2) :=
    continuousOn_Abar_window.comp_continuous hsproj (by intro p; exact p.2.2)
  have hRcont : Continuous (fun p : R => Rbar p.1.2) :=
    continuousOn_Rbar_window.comp_continuous hsproj (by intro p; exact p.2.2)
  have hf : Continuous (Function.uncurry (fun (p : R) (θ : ℝ) => gJth p.1.1 p.1.2 θ)) := by
    have hsin : Continuous (fun q : R × ℝ => Real.sin q.2) := Real.continuous_sin.comp continuous_snd
    have hcos : Continuous (fun q : R × ℝ => Real.cos q.2) := Real.continuous_cos.comp continuous_snd
    have hsin2 : Continuous (fun q : R × ℝ => Real.sin q.2 ^ 2) := hsin.pow 2
    have hc' : Continuous (fun q : R × ℝ => q.1.1.1) := hcproj.comp continuous_fst
    have hA' : Continuous (fun q : R × ℝ => Abar q.1.1.2) := hAcont.comp continuous_fst
    have hR' : Continuous (fun q : R × ℝ => Rbar q.1.1.2) := hRcont.comp continuous_fst
    have hv : Continuous (fun q : R × ℝ => Rbar q.1.1.2 - 1) := hR'.sub continuous_const
    have ht : Continuous (fun q : R × ℝ => 1 + (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2) :=
      continuous_const.add (hv.mul hsin2)
    have hsqrt1 : Continuous (fun q : R × ℝ => Real.sqrt (Rbar q.1.1.2 - 1)) := hv.sqrt
    have hsqrt2 : Continuous (fun q : R × ℝ => Real.sqrt (1 + (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2 - q.1.1.1)) :=
      (ht.sub hc').sqrt
    have hnum : Continuous (fun q : R × ℝ => 2 * Real.sqrt (Rbar q.1.1.2 - 1) * Real.cos q.2 *
        Real.sqrt (1 + (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2 - q.1.1.1)) :=
      ((continuous_const.mul hsqrt1).mul hcos).mul hsqrt2
    have hdenarg : Continuous (fun q : R × ℝ =>
        ((1 + (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2) - Abar q.1.1.2) *
          (2 + (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2)) :=
      (ht.sub hA').mul (continuous_const.add (hv.mul hsin2))
    have hdenpos : ∀ q : R × ℝ, 0 <
        ((1 + (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2) - Abar q.1.1.2) *
          (2 + (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2) := by
      intro q
      have hd := hdom q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2
      have hop := window_mem_open q.1.2.2
      have hR1 := one_lt_Rbar hop.1 hop.2
      have h1 : 0 < 1 + (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2 - Abar q.1.1.2 := by
        have : 0 ≤ (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2 := by positivity
        linarith
      have h2 : 0 < 2 + (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2 := by positivity
      exact mul_pos h1 h2
    have hsqrtden : Continuous (fun q : R × ℝ => Real.sqrt (
        ((1 + (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2) - Abar q.1.1.2) *
          (2 + (Rbar q.1.1.2 - 1) * Real.sin q.2 ^ 2))) := hdenarg.sqrt
    have hdiv := hnum.div hsqrtden (fun q => (Real.sqrt_pos.mpr (hdenpos q)).ne')
    unfold Function.uncurry gJth
    exact hdiv
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (p : R) (θ : ℝ) => gJth p.1.1 p.1.2 θ) hf 0 (π / 2)
  convert hint using 1
  funext p
  change Js p.1.1 p.1.2 = ∫ (θ : ℝ) in (0:ℝ)..(π / 2), gJth p.1.1 p.1.2 θ
  have hop := window_mem_open p.2.2
  exact Js_eq_theta p.1.1 p.1.2 (hdom p.1.1 p.2.1 p.1.2 p.2.2).1
    (hdom p.1.1 p.2.1 p.1.2 p.2.2).2 (one_lt_Rbar hop.1 hop.2)


lemma continuousOn_comp_c0Fun (F : ℝ → ℝ → ℝ)
    (hF : ∀ c1 c2 : ℝ,
      (∀ c ∈ Icc c1 c2, ∀ s ∈ Icc sLo sHi, Abar s < c ∧ c < -1) →
      ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc c1 c2 ×ˢ Icc sLo sHi)) :
    ContinuousOn (fun s => F (c0Fun s) s) (Icc sLo sHi) := by
  rw [continuousOn_iff_continuous_restrict]
  set S : Set ℝ := Icc sLo sHi with hS
  have hc0contS : Continuous (fun s : S => c0Fun s.1) := continuousOn_c0Fun.restrict
  have hAcontS : Continuous (fun s : S => Abar s.1) := continuousOn_Abar_window.restrict
  refine continuous_iff_continuousAt.mpr ?_
  intro s0
  change ContinuousAt (fun s : S => F (c0Fun s.1) s.1) s0
  have hs0 : s0.1 ∈ Icc sLo sHi := s0.2
  obtain ⟨hA0, hc0, hP0⟩ := c0Fun_spec hs0
  have hc0gt : (-60 : ℝ) < c0Fun s0.1 := c0Fun_gt_neg60 hs0
  have hAb60 : Abar s0.1 < -60 := (Abar_window_coarse hs0).2
  set c1 : ℝ := (max (Abar s0.1) (-60) + c0Fun s0.1) / 2 with hc1def
  set c2 : ℝ := (c0Fun s0.1 + (-1)) / 2 with hc2def
  have hc1_gt60 : (-60 : ℝ) < c1 := by
    rw [hc1def]
    have hmax : (-60 : ℝ) ≤ max (Abar s0.1) (-60) := le_max_right _ _
    linarith
  have hc1_A : Abar s0.1 < c1 := by
    rw [hc1def]
    have hmax : Abar s0.1 ≤ max (Abar s0.1) (-60) := le_max_left _ _
    linarith
  have hc1_c0 : c1 < c0Fun s0.1 := by
    rw [hc1def]
    have hmax : max (Abar s0.1) (-60) < c0Fun s0.1 := max_lt hA0 hc0gt
    linarith
  have hc0_c2 : c0Fun s0.1 < c2 := by rw [hc2def]; linarith
  have hc2_neg : c2 < -1 := by rw [hc2def]; linarith
  have hdom : ∀ c ∈ Icc c1 c2, ∀ s ∈ Icc sLo sHi, Abar s < c ∧ c < -1 := by
    intro c hc s hs
    have hAb := Abar_window_coarse hs
    exact ⟨by linarith [hAb.2, hc1_gt60, hc.1], by linarith [hc.2, hc2_neg]⟩
  have hjoint := hF c1 c2 hdom
  have hmem : (c0Fun s0.1, s0.1) ∈ Icc c1 c2 ×ˢ Icc sLo sHi :=
    ⟨⟨hc1_c0.le, hc0_c2.le⟩, hs0⟩
  have hjoint_cwat := hjoint.continuousWithinAt hmem
  set U : Set S := {s : S | Abar s.1 < c1 ∧ c0Fun s.1 ∈ Icc c1 c2} with hUdef
  have hevA : ∀ᶠ s in 𝓝 s0, Abar s.1 < c1 :=
    (hAcontS.continuousAt (x := s0)).eventually (Iio_mem_nhds hc1_A)
  have hevL : ∀ᶠ s in 𝓝 s0, c1 < c0Fun s.1 :=
    (hc0contS.continuousAt (x := s0)).eventually (Ioi_mem_nhds hc1_c0)
  have hevR : ∀ᶠ s in 𝓝 s0, c0Fun s.1 < c2 :=
    (hc0contS.continuousAt (x := s0)).eventually (Iio_mem_nhds hc0_c2)
  have hU_mem : U ∈ 𝓝 s0 := by
    filter_upwards [hevA, hevL, hevR] with s hsA hsL hsR
    exact ⟨hsA, ⟨hsL.le, hsR.le⟩⟩
  have hg_cont : Continuous (fun s : S => (c0Fun s.1, s.1)) :=
    Continuous.prodMk hc0contS continuous_subtype_val
  have hg_cwat : ContinuousWithinAt (fun s : S => (c0Fun s.1, s.1)) U s0 :=
    hg_cont.continuousWithinAt
  have hmaps : Set.MapsTo (fun s : S => (c0Fun s.1, s.1)) U (Icc c1 c2 ×ˢ Icc sLo sHi) := by
    intro s hs
    exact ⟨hs.2, s.2⟩
  have hcomp := ContinuousWithinAt.comp
    (f := fun s : S => (c0Fun s.1, s.1)) (g := fun p : ℝ × ℝ => F p.1 p.2)
    (s := U) (t := Icc c1 c2 ×ˢ Icc sLo sHi) (x := s0)
    hjoint_cwat hg_cwat hmaps
  have hcompAt := hcomp.continuousAt hU_mem
  have hfun : (fun s : S => F (c0Fun s.1) s.1) =
      ((fun p : ℝ × ℝ => F p.1 p.2) ∘ fun s : S => (c0Fun s.1, s.1)) := by
    funext s; rfl
  rw [hfun]
  exact hcompAt

lemma continuousOn_I_c0Fun : ContinuousOn (fun s => Is (c0Fun s) s) (Icc sLo sHi) :=
  continuousOn_comp_c0Fun (fun c s => Is c s) (fun c1 c2 h => continuousOn_Is_joint h)

lemma continuousOn_J_c0Fun : ContinuousOn (fun s => Js (c0Fun s) s) (Icc sLo sHi) :=
  continuousOn_comp_c0Fun (fun c s => Js c s) (fun c1 c2 h => continuousOn_Js_joint h)


/-- Complete concrete certificate for the zero-growth branch `c0(s)` on the
full `s` window: existence, uniqueness, strict monotonicity with explicit
slope bound, quantitative isolation gap, continuity of the branch and of the
two period allocations along it, and `-60 < c0(s) < -1`. -/
theorem c0_branch_certificate :
    (∀ s ∈ Icc sLo sHi,
      Abar s < c0Fun s ∧ (-60 : ℝ) < c0Fun s ∧ c0Fun s < -1 ∧
      Is (c0Fun s) s = Js (c0Fun s) s ∧
      (∀ c : ℝ, Abar s < c ∧ c < -1 →
        (Is c s - Js c s = 0 → c = c0Fun s) ∧
        |c - c0Fun s| / 100 ≤ |Is c s - Js c s|) ∧
      (∀ c : ℝ, Abar s < c → c < -1 →
        HasDerivAt (fun z => Is z s) (IsDeriv c s) c ∧
        HasDerivAt (fun z => Js z s) (JsDeriv c s) c ∧
        IsDeriv c s < JsDeriv c s ∧ JsDeriv c s < 0 ∧
        IsDeriv c s - JsDeriv c s ≤ -(1 : ℝ) / 100)) ∧
    ContinuousOn c0Fun (Icc sLo sHi) ∧
    ContinuousOn (fun s => Is (c0Fun s) s) (Icc sLo sHi) ∧
    ContinuousOn (fun s => Js (c0Fun s) s) (Icc sLo sHi) := by
  refine ⟨?_, continuousOn_c0Fun, continuousOn_I_c0Fun, continuousOn_J_c0Fun⟩
  intro s hs
  obtain ⟨hA, hc, hP⟩ := c0Fun_spec hs
  have hopen := window_mem_open hs
  have hR := one_lt_Rbar hopen.1 hopen.2
  have hPval : Is (c0Fun s) s = Js (c0Fun s) s := by
    have := hP
    unfold Pval at this
    linarith
  refine ⟨hA, c0Fun_gt_neg60 hs, hc, hPval, ?_, ?_⟩
  · intro c hc
    obtain ⟨hcA, hc1⟩ := hc
    constructor
    · intro hzero
      exact c0Fun_unique hs hcA hc1 (by simpa [Pval] using hzero)
    · exact Pval_quant_gap hs hcA hc1
  · intro c hcA hc1
    have hcmp := Deriv_comparison c s hs hcA hc1 hR
    exact ⟨hasDerivAt_Is' c s hcA hc1, hasDerivAt_Js' c s hcA hc1 hR,
      hcmp.1, hcmp.2, Pval_deriv_le_neg c s hs hcA hc1 hR⟩

end CD005Scalar
