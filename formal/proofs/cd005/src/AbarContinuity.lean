import AbarTheta
import WindowContinuity
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

/-- Pointwise bound for `gIth` valid on `Abar s ≤ c ≤ -1`. -/
lemma abs_gIth_le (c s θ : ℝ) (hA : Abar s ≤ c) (hc : c ≤ -1) :
    |gIth c s θ| ≤ Real.sqrt (2 * (-1 - Abar s)) * |Real.sin θ| := by
  have hu0 : 0 ≤ -1 - c := by linarith
  have hU0 : 0 ≤ -1 - Abar s := by linarith
  by_cases hsin : Real.sin θ = 0
  · simp [gIth, hsin]
  by_cases hcEq : c = -1
  · have hg0 : gIth c s θ = 0 := by
      subst c
      simp [gIth]
    rw [hg0, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hc_lt : c < -1 := lt_of_le_of_ne hc hcEq
  have hu_pos : 0 < -1 - c := by linarith
  have hsinPos : 0 < |Real.sin θ| := abs_pos.mpr hsin
  have hsin2pos : 0 < Real.sin θ ^ 2 := by positivity
  have hnum_pos : 0 < 2 * (-1 - c) * Real.sin θ ^ 2 := by positivity
  have hnum_nonneg : 0 ≤ 2 * (-1 - c) * Real.sin θ ^ 2 := hnum_pos.le
  have hQI_low : 2 * ((-1 - c) * Real.sin θ ^ 2) ≤ QI c s θ := by
    unfold QI
    have hf1 : (-1 - c) * Real.sin θ ^ 2 ≤ (c + (-1 - c) * Real.sin θ ^ 2) - Abar s := by
      linarith
    have hf2 : 2 ≤ 2 + (-1 - c) * Real.cos θ ^ 2 := by
      nlinarith [sq_nonneg (Real.cos θ)]
    have hf1nn : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := by positivity
    have hbnonneg : 0 ≤ (c + (-1 - c) * Real.sin θ ^ 2) - Abar s := by
      have : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := hf1nn
      linarith
    have hmul := mul_le_mul hf1 hf2 (by norm_num : (0 : ℝ) ≤ 2) hbnonneg
    linarith
  have hQI_pos : 0 < QI c s θ := by
    have h1 : 0 < 2 * ((-1 - c) * Real.sin θ ^ 2) := by
      have := hnum_pos
      linarith
    linarith
  have hQI_nonneg : 0 ≤ QI c s θ := hQI_pos.le
  have hPpos : 0 < Real.sqrt (2 * (-1 - c)) * |Real.sin θ| := by
    have h1 : 0 < Real.sqrt (2 * (-1 - c)) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos h1 hsinPos
  have hsqrt_low : Real.sqrt (2 * (-1 - c)) * |Real.sin θ| ≤ Real.sqrt (QI c s θ) := by
    have harg : 2 * ((-1 - c) * Real.sin θ ^ 2) = (2 * (-1 - c)) * Real.sin θ ^ 2 := by ring
    rw [harg] at hQI_low
    have h := Real.sqrt_le_sqrt hQI_low
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (-1 - c)),
      Real.sqrt_sq_eq_abs] at h
    exact h
  have hsqeq : (Real.sqrt (2 * (-1 - c)) * |Real.sin θ|) ^ 2 =
      2 * (-1 - c) * Real.sin θ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  have hg_nonneg : 0 ≤ gIth c s θ := by
    unfold gIth
    exact div_nonneg hnum_nonneg (Real.sqrt_nonneg _)
  have hg_le : gIth c s θ ≤ Real.sqrt (2 * (-1 - c)) * |Real.sin θ| := by
    change 2 * (-1 - c) * Real.sin θ ^ 2 / Real.sqrt (QI c s θ) ≤
      Real.sqrt (2 * (-1 - c)) * |Real.sin θ|
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hQI_pos)]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_low hPpos.le
    calc 2 * (-1 - c) * Real.sin θ ^ 2
        = (Real.sqrt (2 * (-1 - c)) * |Real.sin θ|) ^ 2 := hsqeq.symm
      _ = (Real.sqrt (2 * (-1 - c)) * |Real.sin θ|) *
            (Real.sqrt (2 * (-1 - c)) * |Real.sin θ|) := by ring
      _ ≤ _ := hmul
  rw [abs_of_nonneg hg_nonneg]
  calc gIth c s θ ≤ Real.sqrt (2 * (-1 - c)) * |Real.sin θ| := hg_le
    _ ≤ Real.sqrt (2 * (-1 - Abar s)) * |Real.sin θ| := by
      have huU : -1 - c ≤ -1 - Abar s := by linarith
      have h2 : 2 * (-1 - c) ≤ 2 * (-1 - Abar s) := by linarith
      have := Real.sqrt_le_sqrt h2
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)


lemma continuousOn_gIth_Ioc (c s : ℝ) (hA : Abar s ≤ c) (hc : c < -1) :
    ContinuousOn (fun θ : ℝ => gIth c s θ) (Set.uIoc (0 : ℝ) (π / 2)) := by
  intro θ hθ
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ π / 2)] at hθ
  have hθ0 : 0 < θ := hθ.1
  have hθ2 : θ ≤ π / 2 := hθ.2
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ2, Real.pi_pos])
  have hu : 0 ≤ -1 - c := by linarith
  have hsin2 : 0 < Real.sin θ ^ 2 := by positivity
  have hQpos : 0 < ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
      (2 + (-1 - c) * Real.cos θ ^ 2) := by
    have h1 : 0 < (c + (-1 - c) * Real.sin θ ^ 2) - Abar s := by
      have : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := by positivity
      have hcA : 0 ≤ c - Abar s := sub_nonneg.mpr hA
      nlinarith
    have h2 : 0 < 2 + (-1 - c) * Real.cos θ ^ 2 := by
      nlinarith [sq_nonneg (Real.cos θ)]
    exact mul_pos h1 h2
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
  have hnum : ContinuousAt (fun θ : ℝ => 2 * (-1 - c) * Real.sin θ ^ 2) θ := hnumC.continuousAt
  have hdenarg : ContinuousAt (fun θ : ℝ =>
      ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2)) θ := hdenargC.continuousAt
  have hden : ContinuousAt (fun θ : ℝ => Real.sqrt
      (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2))) θ := hdenarg.sqrt
  have hne : Real.sqrt (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
  unfold gIth
  exact (hnum.div hden hne).continuousWithinAt

lemma continuousAt_gIth_c_A (s θ : ℝ) (hA : Abar s < -1) (hsin : 0 < Real.sin θ) :
    ContinuousAt (fun c : ℝ => gIth c s θ) (Abar s) := by
  have hu : 0 < -1 - Abar s := by linarith
  have hQpos : 0 < ((-1 - Abar s) * Real.sin θ ^ 2) * (2 + (-1 - Abar s) * Real.cos θ ^ 2) := by
    have h1 : 0 < (-1 - Abar s) * Real.sin θ ^ 2 := by positivity
    have h2 : 0 < 2 + (-1 - Abar s) * Real.cos θ ^ 2 := by
      nlinarith [sq_nonneg (Real.cos θ)]
    exact mul_pos h1 h2
  have hQeq : (((Abar s + (-1 - Abar s) * Real.sin θ ^ 2) - Abar s) *
      (2 + (-1 - Abar s) * Real.cos θ ^ 2)) =
      ((-1 - Abar s) * Real.sin θ ^ 2) * (2 + (-1 - Abar s) * Real.cos θ ^ 2) := by
    ring
  have huC : Continuous (fun c : ℝ => -1 - c) := continuous_const.sub continuous_id
  have hnumC : Continuous (fun c : ℝ => 2 * (-1 - c) * Real.sin θ ^ 2) :=
    (continuous_const.mul huC).mul continuous_const
  have htC : Continuous (fun c : ℝ => c + (-1 - c) * Real.sin θ ^ 2) :=
    continuous_id.add (huC.mul continuous_const)
  have hfacC : Continuous (fun c : ℝ => 2 + (-1 - c) * Real.cos θ ^ 2) :=
    continuous_const.add (huC.mul continuous_const)
  have hdenargC : Continuous (fun c : ℝ =>
      ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2)) :=
    (htC.sub continuous_const).mul hfacC
  have hnum : ContinuousAt (fun c : ℝ => 2 * (-1 - c) * Real.sin θ ^ 2) (Abar s) := hnumC.continuousAt
  have hdenarg : ContinuousAt (fun c : ℝ =>
      ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2)) (Abar s) := hdenargC.continuousAt
  have hden : ContinuousAt (fun c : ℝ => Real.sqrt
      (((c + (-1 - c) * Real.sin θ ^ 2) - Abar s) *
        (2 + (-1 - c) * Real.cos θ ^ 2))) (Abar s) := hdenarg.sqrt
  have hne : Real.sqrt (((Abar s + (-1 - Abar s) * Real.sin θ ^ 2) - Abar s) *
        (2 + (-1 - Abar s) * Real.cos θ ^ 2)) ≠ 0 := by
    rw [hQeq]; exact (Real.sqrt_pos.mpr hQpos).ne'
  unfold gIth
  exact hnum.div hden hne

lemma continuousWithinAt_Is_Abar {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ContinuousWithinAt (fun c : ℝ => Is c s) (Ici (Abar s)) (Abar s) := by
  have hopen := window_mem_open hs
  have hA_lt : Abar s < -1 := Abar_lt_neg_one hopen.1 hopen.2
  set A : ℝ := Abar s with hAdef
  have hA_lt' : A < -1 := hA_lt
  set l : Filter ℝ := 𝓝[Ici A] A with hldef
  have hev_lt : ∀ᶠ c in l, c < -1 := by
    have h : ∀ᶠ c in 𝓝 A, c < -1 := Iio_mem_nhds hA_lt'
    exact nhdsWithin_le_nhds h
  have hev_mem : ∀ᶠ c in l, c ∈ Ici A := self_mem_nhdsWithin
  set bound : ℝ → ℝ := fun θ => Real.sqrt 2 * Real.sqrt (-1 - A) * |Real.sin θ| with hbounddef
  have hF_meas : ∀ᶠ c in l,
      AEStronglyMeasurable (fun θ : ℝ => gIth c s θ) (volume.restrict (Set.uIoc (0 : ℝ) (π / 2))) := by
    filter_upwards [hev_lt, hev_mem] with c hc hcA
    exact (continuousOn_gIth_Ioc c s hcA hc).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᶠ c in l, ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Set.uIoc (0 : ℝ) (π / 2) →
      ‖gIth c s θ‖ ≤ bound θ := by
    filter_upwards [hev_lt, hev_mem] with c hc hcA
    apply Eventually.of_forall
    intro θ _
    simpa [Real.norm_eq_abs] using abs_gIth_le c s θ hcA hc.le
  have hbound_int : IntervalIntegrable bound volume (0 : ℝ) (π / 2) := by
    have hcont : Continuous bound := by
      rw [hbounddef]
      exact continuous_const.mul (continuous_abs.comp continuous_sin)
    exact hcont.intervalIntegrable 0 (π / 2)
  have h_lim : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Set.uIoc (0 : ℝ) (π / 2) →
      Tendsto (fun c : ℝ => gIth c s θ) l (𝓝 (gIth A s θ)) := by
    apply Eventually.of_forall
    intro θ hθ
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ π / 2)] at hθ
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcont := continuousAt_gIth_c_A s θ hA_lt hsin
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hTend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := π / 2) (l := l)
    (F := fun c θ => gIth c s θ) (f := fun θ => gIth A s θ) (bound := bound)
    hF_meas h_bound hbound_int h_lim
  have htarget : Is A s = ∫ θ in (0 : ℝ)..(π / 2), gIth A s θ :=
    Is_eq_theta_le A s hA_lt le_rfl
  rw [← htarget] at hTend
  have heq : ∀ᶠ c in l, (∫ θ in (0 : ℝ)..(π / 2), gIth c s θ) = Is c s := by
    filter_upwards [hev_lt, hev_mem] with c hc hcA
    exact (Is_eq_theta_le c s hc hcA).symm
  exact hTend.congr' heq


lemma continuous_gJth_theta {s : ℝ} (hs : s ∈ Icc sLo sHi) (c : ℝ) :
    Continuous (fun θ : ℝ => gJth c s θ) := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  have hA1 : Abar s < 1 := by
    have h := Abar_lt_neg_one hop.1 hop.2
    linarith
  have hsin2 : Continuous (fun θ : ℝ => Real.sin θ ^ 2) := Real.continuous_sin.pow 2
  have hcos : Continuous (fun θ : ℝ => Real.cos θ) := Real.continuous_cos
  have hv : Continuous (fun θ : ℝ => Rbar s - 1) := continuous_const
  have ht : Continuous (fun θ : ℝ => 1 + (Rbar s - 1) * Real.sin θ ^ 2) :=
    continuous_const.add (hv.mul hsin2)
  have hnum : Continuous (fun θ : ℝ => 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
      Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) :=
    ((continuous_const.mul hcos).mul ((ht.sub continuous_const).sqrt))
  have hdenarg : Continuous (fun θ : ℝ =>
      ((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
        (2 + (Rbar s - 1) * Real.sin θ ^ 2)) :=
    ((ht.sub continuous_const).mul (continuous_const.add (hv.mul hsin2)))
  have hdenpos : ∀ θ : ℝ,
      0 < ((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
        (2 + (Rbar s - 1) * Real.sin θ ^ 2) := by
    intro θ
    have h1 : 0 < (1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s := by
      have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by
        have := sq_nonneg (Real.sin θ)
        positivity
      linarith
    have h2 : 0 < 2 + (Rbar s - 1) * Real.sin θ ^ 2 := by
      have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by
        have := sq_nonneg (Real.sin θ)
        positivity
      linarith
    exact mul_pos h1 h2
  have hden : Continuous (fun θ : ℝ => Real.sqrt
      (((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
        (2 + (Rbar s - 1) * Real.sin θ ^ 2))) := hdenarg.sqrt
  have hdiv := hnum.div hden (fun θ => (Real.sqrt_pos.mpr (hdenpos θ)).ne')
  unfold gJth
  exact hdiv

lemma continuousAt_gJth_c_A {s : ℝ} (hs : s ∈ Icc sLo sHi) (θ : ℝ) :
    ContinuousAt (fun c : ℝ => gJth c s θ) (Abar s) := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  have hA1 : Abar s < 1 := by
    have h := Abar_lt_neg_one hop.1 hop.2
    linarith
  have hdenargC : Continuous (fun c : ℝ =>
      ((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
        (2 + (Rbar s - 1) * Real.sin θ ^ 2)) := continuous_const
  have hdenpos : 0 < ((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
        (2 + (Rbar s - 1) * Real.sin θ ^ 2) := by
    have h1 : 0 < (1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s := by
      have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by
        have := sq_nonneg (Real.sin θ); positivity
      linarith
    have h2 : 0 < 2 + (Rbar s - 1) * Real.sin θ ^ 2 := by
      have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by
        have := sq_nonneg (Real.sin θ); positivity
      linarith
    exact mul_pos h1 h2
  have htC : Continuous (fun c : ℝ => 1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) :=
    continuous_const.sub continuous_id
  have hnumC : Continuous (fun c : ℝ => 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
      Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) :=
    (continuous_const.mul continuous_const).mul htC.sqrt
  have hdenC : Continuous (fun c : ℝ => Real.sqrt
      (((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
        (2 + (Rbar s - 1) * Real.sin θ ^ 2))) := hdenargC.sqrt
  have hne : Real.sqrt (((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
        (2 + (Rbar s - 1) * Real.sin θ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hdenpos).ne'
  unfold gJth
  exact hnumC.continuousAt.div hdenC.continuousAt hne

lemma continuousWithinAt_Js_Abar {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ContinuousWithinAt (fun c : ℝ => Js c s) (Ici (Abar s)) (Abar s) := by
  have hopen := window_mem_open hs
  have hA_lt : Abar s < -1 := Abar_lt_neg_one hopen.1 hopen.2
  have hR1 : 1 < Rbar s := one_lt_Rbar hopen.1 hopen.2
  set A : ℝ := Abar s with hAdef
  set l : Filter ℝ := 𝓝[Ici A] A with hldef
  have hev_lt : ∀ᶠ c in l, c < -1 := by
    have h : ∀ᶠ c in 𝓝 A, c < -1 := Iio_mem_nhds hA_lt
    exact nhdsWithin_le_nhds h
  have hev_mem : ∀ᶠ c in l, c ∈ Ici A := self_mem_nhdsWithin
  set bound : ℝ → ℝ := fun θ => gJth A s θ with hbounddef
  have hbound_cont : Continuous bound := continuous_gJth_theta hs A
  have hbound_int : IntervalIntegrable bound volume (0 : ℝ) (π / 2) :=
    hbound_cont.intervalIntegrable 0 (π / 2)
  have hF_meas : ∀ᶠ c in l,
      AEStronglyMeasurable (fun θ : ℝ => gJth c s θ) (volume.restrict (Set.uIoc (0 : ℝ) (π / 2))) := by
    filter_upwards [hev_lt, hev_mem] with c hc hcA
    exact (continuous_gJth_theta hs c).continuousOn.aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᶠ c in l, ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Set.uIoc (0 : ℝ) (π / 2) →
      ‖gJth c s θ‖ ≤ bound θ := by
    filter_upwards [hev_lt, hev_mem] with c hc hcA
    apply Eventually.of_forall
    intro θ hθ
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ π / 2)] at hθ
    have hθ0 : 0 < θ := hθ.1
    have hθ2 : θ ≤ π / 2 := hθ.2
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hv : 0 < Rbar s - 1 := by linarith
    have ht : 0 ≤ 1 + (Rbar s - 1) * Real.sin θ ^ 2 := by
      have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by positivity
      linarith
    have hdenpos : 0 < ((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s) *
        (2 + (Rbar s - 1) * Real.sin θ ^ 2) := by
      have h1 : 0 < (1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s := by
        have hnn : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by
          have := sq_nonneg (Real.sin θ); positivity
        linarith
      have h2 : 0 < 2 + (Rbar s - 1) * Real.sin θ ^ 2 := by
        have hnn : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by
          have := sq_nonneg (Real.sin θ); positivity
        linarith
      exact mul_pos h1 h2
    have htc_nonneg : 0 ≤ 1 + (Rbar s - 1) * Real.sin θ ^ 2 - c := by
      have : 0 ≤ (Rbar s - 1) * Real.sin θ ^ 2 := by
        have := sq_nonneg (Real.sin θ); positivity
      linarith
    have hAc : A ≤ c := hcA
    have htc_le : 1 + (Rbar s - 1) * Real.sin θ ^ 2 - c ≤
        1 + (Rbar s - 1) * Real.sin θ ^ 2 - A := by linarith
    have hsqrt_le := Real.sqrt_le_sqrt htc_le
    have hnonneg : 0 ≤ gJth c s θ := by
      unfold gJth
      have hnum : 0 ≤ 2 * Real.sqrt (Rbar s - 1) * Real.cos θ *
          Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) := by
        have h2 : 0 ≤ 2 * Real.sqrt (Rbar s - 1) := by
          have := Real.sqrt_nonneg (Rbar s - 1); positivity
        have := Real.sqrt_nonneg (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)
        positivity
      exact div_nonneg hnum (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    unfold gJth
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h2 : 0 ≤ 2 * Real.sqrt (Rbar s - 1) * Real.cos θ := by
      have := Real.sqrt_nonneg (Rbar s - 1)
      positivity
    exact mul_le_mul_of_nonneg_left hsqrt_le h2
  have h_lim : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Set.uIoc (0 : ℝ) (π / 2) →
      Tendsto (fun c : ℝ => gJth c s θ) l (𝓝 (gJth A s θ)) := by
    apply Eventually.of_forall
    intro θ _
    have hcont := continuousAt_gJth_c_A hs θ
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hTend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := π / 2) (l := l)
    (F := fun c θ => gJth c s θ) (f := fun θ => gJth A s θ) (bound := bound)
    hF_meas h_bound hbound_int h_lim
  have htarget : Js A s = ∫ θ in (0 : ℝ)..(π / 2), gJth A s θ :=
    Js_eq_theta_le A s (le_refl A) hA_lt hR1
  rw [← htarget] at hTend
  have heq : ∀ᶠ c in l, (∫ θ in (0 : ℝ)..(π / 2), gJth c s θ) = Js c s := by
    filter_upwards [hev_lt, hev_mem] with c hc hcA
    exact (Js_eq_theta_le c s hcA hc hR1).symm
  exact hTend.congr' heq

end CD005Scalar
