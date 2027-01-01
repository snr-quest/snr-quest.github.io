import AbarPos
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

lemma continuousOn_Is_Icc_Abar_c0 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ContinuousOn (fun c : ℝ => Is c s) (Icc (Abar s) (c0Fun s)) := by
  intro c hc
  rcases eq_or_lt_of_le hc.1 with hAeq | hAlt
  · have hcont := continuousWithinAt_Is_Abar hs
    have hmono : Icc (Abar s) (c0Fun s) ⊆ Ici (Abar s) := fun x hx => hx.1
    have hcont' := ContinuousWithinAt.mono hcont hmono
    simpa [hAeq] using hcont'
  · have hc1 : c < -1 := lt_of_le_of_lt hc.2 (c0Fun_spec hs).2.1
    exact (hasDerivAt_Is' c s hAlt hc1).continuousAt.continuousWithinAt

lemma continuousOn_Js_Icc_Abar_c0 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ContinuousOn (fun c : ℝ => Js c s) (Icc (Abar s) (c0Fun s)) := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  intro c hc
  rcases eq_or_lt_of_le hc.1 with hAeq | hAlt
  · have hcont := continuousWithinAt_Js_Abar hs
    have hmono : Icc (Abar s) (c0Fun s) ⊆ Ici (Abar s) := fun x hx => hx.1
    have hcont' := ContinuousWithinAt.mono hcont hmono
    simpa [hAeq] using hcont'
  · have hc1 : c < -1 := lt_of_le_of_lt hc.2 (c0Fun_spec hs).2.1
    exact (hasDerivAt_Js' c s hAlt hc1 hR1).continuousAt.continuousWithinAt

lemma continuousOn_Pval_Icc_Abar_c0 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ContinuousOn (fun c : ℝ => Pval c s) (Icc (Abar s) (c0Fun s)) := by
  unfold Pval
  exact (continuousOn_Is_Icc_Abar_c0 hs).sub (continuousOn_Js_Icc_Abar_c0 hs)

lemma Is_strictAnti_Icc_Abar_c0 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    StrictAntiOn (fun c : ℝ => Is c s) (Icc (Abar s) (c0Fun s)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun c => IsDeriv c s)
    (convex_Icc _ _) (continuousOn_Is_Icc_Abar_c0 hs) ?_ ?_
  · intro c hc
    have hc' : c ∈ Ioo (Abar s) (c0Fun s) := by
      simpa [interior_Icc, (c0Fun_spec hs).1] using hc
    have hc1 : c < -1 := lt_trans hc'.2 (c0Fun_spec hs).2.1
    exact (hasDerivAt_Is' c s hc'.1 hc1).hasDerivWithinAt
  · intro c hc
    have hc' : c ∈ Ioo (Abar s) (c0Fun s) := by
      simpa [interior_Icc, (c0Fun_spec hs).1] using hc
    have hc1 : c < -1 := lt_trans hc'.2 (c0Fun_spec hs).2.1
    exact IsDeriv_neg c s hc'.1 hc1

lemma Js_strictAnti_Icc_Abar_c0 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    StrictAntiOn (fun c : ℝ => Js c s) (Icc (Abar s) (c0Fun s)) := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun c => JsDeriv c s)
    (convex_Icc _ _) (continuousOn_Js_Icc_Abar_c0 hs) ?_ ?_
  · intro c hc
    have hc' : c ∈ Ioo (Abar s) (c0Fun s) := by
      simpa [interior_Icc, (c0Fun_spec hs).1] using hc
    have hc1 : c < -1 := lt_trans hc'.2 (c0Fun_spec hs).2.1
    exact (hasDerivAt_Js' c s hc'.1 hc1 hR1).hasDerivWithinAt
  · intro c hc
    have hc' : c ∈ Ioo (Abar s) (c0Fun s) := by
      simpa [interior_Icc, (c0Fun_spec hs).1] using hc
    have hc1 : c < -1 := lt_trans hc'.2 (c0Fun_spec hs).2.1
    exact JsDeriv_neg c s hc'.1 hc1 hR1

lemma Pval_strictAnti_Icc_Abar_c0 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    StrictAntiOn (fun c : ℝ => Pval c s) (Icc (Abar s) (c0Fun s)) := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun c => IsDeriv c s - JsDeriv c s)
    (convex_Icc _ _) (continuousOn_Pval_Icc_Abar_c0 hs) ?_ ?_
  · intro c hc
    have hc' : c ∈ Ioo (Abar s) (c0Fun s) := by
      simpa [interior_Icc, (c0Fun_spec hs).1] using hc
    have hc1 : c < -1 := lt_trans hc'.2 (c0Fun_spec hs).2.1
    exact (hasDerivAt_Pval c s hc'.1 hc1 hR1).hasDerivWithinAt
  · intro c hc
    have hc' : c ∈ Ioo (Abar s) (c0Fun s) := by
      simpa [interior_Icc, (c0Fun_spec hs).1] using hc
    have hc1 : c < -1 := lt_trans hc'.2 (c0Fun_spec hs).2.1
    have hle := Pval_deriv_le_neg c s hs hc'.1 hc1 hR1
    linarith

lemma Is_pos_Icc_Abar_c0 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ∀ c ∈ Icc (Abar s) (c0Fun s), 0 < Is c s := by
  intro c hc
  rcases eq_or_lt_of_le hc.1 with hAeq | hAlt
  · rw [← hAeq]; exact Is_Abar_pos hs
  · have hc1 : c < -1 := lt_of_le_of_lt hc.2 (c0Fun_spec hs).2.1
    exact Is_pos hAlt hc1

lemma Js_pos_Icc_Abar_c0 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ∀ c ∈ Icc (Abar s) (c0Fun s), 0 < Js c s := by
  intro c hc
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  rcases eq_or_lt_of_le hc.1 with hAeq | hAlt
  · rw [← hAeq]; exact Js_Abar_pos hs
  · have hc1 : c < -1 := lt_of_le_of_lt hc.2 (c0Fun_spec hs).2.1
    exact Js_pos hAlt hc1 hR1

lemma Is_c0Fun_eq_Js {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    Is (c0Fun s) s = Js (c0Fun s) s := by
  have h := (c0Fun_spec hs).2.2
  unfold Pval at h
  linarith

end CD005Scalar
