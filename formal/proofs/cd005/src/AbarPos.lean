import AbarContinuity
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

lemma continuousAt_gIth_theta (c s θ : ℝ) (hA : Abar s ≤ c) (hc : c < -1)
    (hsin : Real.sin θ ≠ 0) :
    ContinuousAt (fun θ : ℝ => gIth c s θ) θ := by
  have hu0 : 0 ≤ -1 - c := by linarith
  have hsin2pos : 0 < Real.sin θ ^ 2 := by positivity
  have hfirst : 0 < (c + (-1 - c) * Real.sin θ ^ 2) - Abar s := by
    have hdiff : 0 ≤ c - Abar s := sub_nonneg.mpr hA
    have hprod : 0 < (-1 - c) * Real.sin θ ^ 2 := by
      have : 0 < -1 - c := by linarith
      positivity
    linarith
  have hsecond : 0 < 2 + (-1 - c) * Real.cos θ ^ 2 := by
    nlinarith [sq_nonneg (Real.cos θ)]
  have hQpos : 0 < ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
      (2 + (-1 - c) * Real.cos θ ^ 2) := mul_pos hfirst hsecond
  have hsin2 : Continuous (fun θ : ℝ => Real.sin θ ^ 2) := Real.continuous_sin.pow 2
  have hcos2 : Continuous (fun θ : ℝ => Real.cos θ ^ 2) := Real.continuous_cos.pow 2
  have hu : Continuous (fun θ : ℝ => -1 - c) := continuous_const
  have hnumC : Continuous (fun θ : ℝ => 2 * (-1 - c) * Real.sin θ ^ 2) :=
    (continuous_const.mul hu).mul hsin2
  have htC : Continuous (fun θ : ℝ => c + (-1 - c) * Real.sin θ ^ 2) :=
    continuous_const.add (hu.mul hsin2)
  have hfacC : Continuous (fun θ : ℝ => 2 + (-1 - c) * Real.cos θ ^ 2) :=
    continuous_const.add (hu.mul hcos2)
  have hdenargC : Continuous (fun θ : ℝ =>
      ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2)) :=
    (htC.sub continuous_const).mul hfacC
  have hden : ContinuousAt (fun θ : ℝ => Real.sqrt
      (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2))) θ :=
    (hdenargC.continuousAt).sqrt
  have hne : Real.sqrt (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
  unfold gIth
  exact hnumC.continuousAt.div hden hne

lemma continuousOn_gIth_Icc_Abar {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ContinuousOn (fun θ : ℝ => gIth (Abar s) s θ) (Icc (0 : ℝ) (π / 2)) := by
  have hop := window_mem_open hs
  have hA_lt : Abar s < -1 := Abar_lt_neg_one hop.1 hop.2
  intro θ hθ
  by_cases hθz : θ = 0
  · subst θ
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set C : ℝ := Real.sqrt (2 * (-1 - Abar s)) with hCdef
    have hCpos : 0 < C := by
      rw [hCdef]
      exact Real.sqrt_pos.mpr (by linarith)
    refine ⟨ε / (C + 1), by positivity, ?_⟩
    intro y hy hdist
    have hg0 : gIth (Abar s) s 0 = 0 := by simp [gIth]
    rw [hg0, Real.dist_eq, sub_zero]
    have hle : |gIth (Abar s) s y| ≤ C * |Real.sin y| :=
      abs_gIth_le (Abar s) s y le_rfl hA_lt.le
    have hsinle : |Real.sin y| ≤ |y| := by
      have := Real.abs_sin_sub_sin_le y 0
      simpa using this
    have hdist_y : |y| = dist y 0 := by rw [Real.dist_eq]; ring_nf
    have hlt : |y| < ε / (C + 1) := by
      rw [hdist_y]
      simpa [Real.dist_eq] using hdist
    calc |gIth (Abar s) s y| ≤ C * |Real.sin y| := hle
      _ ≤ C * |y| := mul_le_mul_of_nonneg_left hsinle hCpos.le
      _ < C * (ε / (C + 1)) := mul_lt_mul_of_pos_left hlt hCpos
      _ < ε := by
        have h1 : C * (ε / (C + 1)) = ε * (C / (C + 1)) := by field_simp [hCpos.ne']
        rw [h1]
        have h2 : C / (C + 1) < 1 := by
          rw [div_lt_one (by linarith : 0 < C + 1)]
          linarith
        nlinarith
  · have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθz)
    have hsin : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ.2, Real.pi_pos])).ne'
    exact (continuousAt_gIth_theta (Abar s) s θ le_rfl hA_lt hsin).continuousWithinAt

lemma Is_Abar_pos {s : ℝ} (hs : s ∈ Icc sLo sHi) : 0 < Is (Abar s) s := by
  have hop := window_mem_open hs
  have hA_lt : Abar s < -1 := Abar_lt_neg_one hop.1 hop.2
  have hcont := continuousOn_gIth_Icc_Abar hs
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hint : IntervalIntegrable (fun θ : ℝ => gIth (Abar s) s θ) volume 0 (π / 2) :=
    hcont.intervalIntegrable_of_Icc hpi
  rw [Is_eq_theta_le (Abar s) s hA_lt le_rfl]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hint
  · intro θ hθ
    have hu : 0 < -1 - Abar s := by linarith
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hfirst : 0 < (Abar s + (-1 - Abar s) * Real.sin θ ^ 2) - Abar s := by
      rw [show (Abar s + (-1 - Abar s) * Real.sin θ ^ 2) - Abar s =
        (-1 - Abar s) * Real.sin θ ^ 2 by ring]
      positivity
    have hsecond : 0 < 2 + (-1 - Abar s) * Real.cos θ ^ 2 := by
      nlinarith [sq_nonneg (Real.cos θ)]
    have hQpos := mul_pos hfirst hsecond
    have hnum : 0 < 2 * (-1 - Abar s) * Real.sin θ ^ 2 := by positivity
    unfold gIth
    exact div_pos hnum (Real.sqrt_pos.mpr hQpos)
  · positivity

lemma Js_Abar_pos {s : ℝ} (hs : s ∈ Icc sLo sHi) : 0 < Js (Abar s) s := by
  have hop := window_mem_open hs
  have hA_lt : Abar s < -1 := Abar_lt_neg_one hop.1 hop.2
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hcont : Continuous (fun θ : ℝ => gJth (Abar s) s θ) := continuous_gJth_theta hs (Abar s)
  have hint : IntervalIntegrable (fun θ : ℝ => gJth (Abar s) s θ) volume 0 (π / 2) :=
    hcont.intervalIntegrable 0 (π / 2)
  rw [Js_eq_theta_le (Abar s) s le_rfl hA_lt hR1]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hint
  · intro θ hθ
    have hv : 0 < Rbar s - 1 := by linarith
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have ht : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
    have htA : 0 < 1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s := by linarith
    have h2 : 0 < 2 + (Rbar s - 1) * Real.sin θ ^ 2 := by linarith
    have hQpos := mul_pos htA h2
    have hnum : 0 < 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
        Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) := by
      have h1 : 0 < Real.sqrt (Rbar s - 1) := Real.sqrt_pos.mpr hv
      have h2' : 0 < Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) :=
        Real.sqrt_pos.mpr htA
      positivity
    unfold gJth
    exact div_pos hnum (Real.sqrt_pos.mpr hQpos)
  · positivity

lemma continuousWithinAt_Phi_Abar {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ContinuousWithinAt (fun c : ℝ => PhiOf Is Js c s) (Ici (Abar s)) (Abar s) := by
  have hIcont := continuousWithinAt_Is_Abar hs
  have hJcont := continuousWithinAt_Js_Abar hs
  have hIpos := Is_Abar_pos hs
  have hsqrtcont : ContinuousWithinAt (fun c : ℝ => Real.sqrt (Is c s)) (Ici (Abar s)) (Abar s) :=
    Real.continuous_sqrt.continuousWithinAt.comp hIcont (fun c _ => mem_univ (Is c s))
  have hsqrtpos : 0 < Real.sqrt (Is (Abar s) s) := Real.sqrt_pos.mpr hIpos
  have hdiv : ContinuousWithinAt
      (fun c : ℝ => Js c s / Real.sqrt (Is c s)) (Ici (Abar s)) (Abar s) :=
    hJcont.div hsqrtcont hsqrtpos.ne'
  simpa [PhiOf] using hdiv

end CD005Scalar
