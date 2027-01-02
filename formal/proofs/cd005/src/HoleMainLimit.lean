import HoleIntegrable
set_option linter.all false

set_option maxHeartbeats 600000

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma continuous_contourFun_horizontal {A c z n : ℝ} (hn : n ≠ 0) :
    Continuous (fun x : ℝ => contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have him : (((x : ℂ) + (n : ℂ) * Complex.I)).im ≠ 0 := by
    have himv : (((x : ℂ) + (n : ℂ) * Complex.I)).im = n := by
      simp [Complex.add_im, Complex.mul_im]
    rw [himv]; exact hn
  have hc : ContinuousAt (contourFun A c z) ((x : ℂ) + (n : ℂ) * Complex.I) :=
    (differentiableAt_contourFun_im_ne (A := A) (c := c) (z := z) him).continuousAt
  have hpath : ContinuousAt (fun t : ℝ => (t : ℂ) + (n : ℂ) * Complex.I) x :=
    (Complex.continuous_ofReal.continuousAt).add continuousAt_const
  exact ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (n : ℂ) * Complex.I) hc hpath

lemma ae_mem_Ioo_of_mem_uIoc {p q : ℝ} (hpq : p < q) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc p q → x ∈ Set.Ioo p q := by
  rw [MeasureTheory.ae_iff]
  have hsub : {x : ℝ | ¬ (x ∈ Set.uIoc p q → x ∈ Set.Ioo p q)} ⊆ {q} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_imp] at hx
    obtain ⟨hxu, hxnot⟩ := hx
    rw [Set.uIoc_of_le (le_of_lt hpq), Set.mem_Ioc] at hxu
    obtain ⟨hp, hqle⟩ := hxu
    by_contra hne
    exact hxnot ⟨hp, lt_of_le_of_ne hqle hne⟩
  exact MeasureTheory.measure_mono_null hsub (by simp)

lemma tendsto_denom_plus (x z : ℝ) :
    Tendsto (fun n : ℝ => ((x : ℂ) + (n : ℂ) * Complex.I) - (z : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((x : ℂ) - (z : ℂ))) := by
  have hcont : Continuous (fun n : ℝ => ((x : ℂ) + (n : ℂ) * Complex.I) - (z : ℂ)) := by
    exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const
  have ht := hcont.tendsto 0
  have ht' := ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa using ht'

lemma tendsto_denom_minus (x z : ℝ) :
    Tendsto (fun n : ℝ => ((x : ℂ) - (n : ℂ) * Complex.I) - (z : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((x : ℂ) - (z : ℂ))) := by
  have hcont : Continuous (fun n : ℝ => ((x : ℂ) - (n : ℂ) * Complex.I) - (z : ℂ)) := by
    exact (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const
  have ht := hcont.tendsto 0
  have ht' := ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa using ht'

lemma eventually_n_in_zero_one :
    ∀ᶠ n : ℝ in 𝓝[>] (0 : ℝ), n ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with n hnlt hnpos
  exact ⟨hnpos, hnlt⟩

/-- Dominated-convergence theorem for one plate: the horizontal difference of
the two sides of the hole around `[p,q]` converges to the jump density. -/
theorem tendsto_plate_horizontal {A c z p q M : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hpq : p < q)
    (hpl : ∀ x ∈ Set.Ioo p q, (A < x ∧ x < c) ∨ (-1 < x ∧ x < 1))
    (hzout : z < p ∨ q < z)
    (hbound : ∀ x ∈ Set.Ioo p q, ∀ n ∈ Set.Ioo (0 : ℝ) 1,
      ‖contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I) -
          contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)‖ ≤
        M * ((Real.sqrt (x - p))⁻¹ + (Real.sqrt (q - x))⁻¹)) :
    Tendsto (fun ε : ℝ => ∫ x in p..q,
        (contourFun A c z ((x : ℂ) - (ε : ℂ) * Complex.I) -
          contourFun A c z ((x : ℂ) + (ε : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in p..q,
        2 * π * Complex.I * (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ)))) := by
  let F : ℝ → ℝ → ℂ := fun n x =>
    contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I) -
      contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)
  let f : ℝ → ℂ := fun x =>
    2 * π * Complex.I * (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ))
  let bound : ℝ → ℝ := fun x =>
    M * ((Real.sqrt (x - p))⁻¹ + (Real.sqrt (q - x))⁻¹)
  have hL : IntervalIntegrable (fun x : ℝ => (Real.sqrt (x - p))⁻¹) volume p q :=
    intervalIntegrable_inv_sqrt_sub hpq
  have hR : IntervalIntegrable (fun x : ℝ => (Real.sqrt (q - x))⁻¹) volume p q :=
    intervalIntegrable_inv_sqrt_sub_right hpq
  have hbound_int : IntervalIntegrable bound volume p q := by
    have hsum : IntervalIntegrable (fun x : ℝ =>
        (Real.sqrt (x - p))⁻¹ + (Real.sqrt (q - x))⁻¹) volume p q := hL.add hR
    exact hsum.const_mul M
  have hF_meas : ∀ᶠ n : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc p q)) := by
    filter_upwards [eventually_n_in_zero_one] with n hn
    have hnne : n ≠ 0 := ne_of_gt hn.1
    have hcont : Continuous (fun x : ℝ =>
        contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I) -
          contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)) := by
      have hnegne : -n ≠ 0 := neg_ne_zero.mpr hnne
      have h1 : Continuous (fun x : ℝ =>
          contourFun A c z ((x : ℂ) + ((-n : ℝ) : ℂ) * Complex.I)) :=
        continuous_contourFun_horizontal (A := A) (c := c) (z := z) (n := -n) hnegne
      have h2 : Continuous (fun x : ℝ =>
          contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)) :=
        continuous_contourFun_horizontal (A := A) (c := c) (z := z) (n := n) hnne
      convert h1.sub h2 using 1
      funext x
      simp [Complex.ofReal_neg, sub_eq_add_neg]
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᶠ n : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ∈ Set.uIoc p q → ‖F n x‖ ≤ bound x := by
    filter_upwards [eventually_n_in_zero_one] with n hn
    filter_upwards [ae_mem_Ioo_of_mem_uIoc hpq] with x hxmem hxu
    exact hbound x (hxmem hxu) n hn
  have h_lim : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ∈ Set.uIoc p q →
      Tendsto (fun n => F n x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc hpq] with x hxmem hxu
    have hxIoo : x ∈ Set.Ioo p q := hxmem hxu
    have hplate := hpl x hxIoo
    have hup := tendsto_Fcomp_upper (A := A) (c := c) (x := x) hAc hc1 hplate
    have hlo := tendsto_Fcomp_lower (A := A) (c := c) (x := x) hAc hc1 hplate
    have hdplus := tendsto_denom_plus x z
    have hdminus := tendsto_denom_minus x z
    have hxz : ((x : ℂ) - (z : ℂ)) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      rcases hzout with hlt | hgt
      · linarith [hxIoo.1]
      · linarith [hxIoo.2]
    have hup_div : Tendsto (fun n : ℝ =>
        Fcomp A c ((x : ℂ) + (n : ℂ) * Complex.I) /
          (((x : ℂ) + (n : ℂ) * Complex.I) - (z : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Fupper A c x / ((x : ℂ) - (z : ℂ)))) :=
      hup.div hdplus hxz
    have hlo_div : Tendsto (fun n : ℝ =>
        Fcomp A c ((x : ℂ) - (n : ℂ) * Complex.I) /
          (((x : ℂ) - (n : ℂ) * Complex.I) - (z : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Flower A c x / ((x : ℂ) - (z : ℂ)))) :=
      hlo.div hdminus hxz
    have hsub := hlo_div.sub hup_div
    have hjump := boundary_jump_eq A c x hAc hc1 hplate
    have hlim' : Tendsto (fun n => F n x) (𝓝[>] (0 : ℝ))
        (𝓝 (Flower A c x / ((x : ℂ) - (z : ℂ)) -
          Fupper A c x / ((x : ℂ) - (z : ℂ)))) := by
      simpa [F, contourFun] using hsub
    have htarget : Flower A c x / ((x : ℂ) - (z : ℂ)) -
        Fupper A c x / ((x : ℂ) - (z : ℂ)) = f x := by
      dsimp [f]
      rw [← sub_div, hjump]
    rw [← htarget]
    exact hlim'
  have hmain := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := p) (b := q) (μ := volume) (l := 𝓝[>] (0 : ℝ))
    (F := F) (f := f) (bound := bound) hF_meas h_bound hbound_int h_lim
  simpa [F, f] using hmain

end CD005Cauchy
