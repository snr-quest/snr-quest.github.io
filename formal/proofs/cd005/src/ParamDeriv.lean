import ScalarArith
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology

namespace CD005Scalar

/-- Differentiation under the interval integral over a fixed interval, proved
from the domination theorem for the filter of the parameter.  All hypotheses
are on a closed parameter interval `[c - δ, c + δ]`. -/
lemma hasDerivAt_intervalIntegral
    {a b c δ M : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {F F' : ℝ → ℝ → ℝ}
    (hFcont : ∀ x ∈ Icc (c - δ) (c + δ), ContinuousOn (fun y => F x y) (Icc a b))
    (hderiv : ∀ x ∈ Icc (c - δ) (c + δ), ∀ y ∈ Icc a b,
      HasDerivAt (fun z => F z y) (F' x y) x)
    (hbound : ∀ x ∈ Icc (c - δ) (c + δ), ∀ y ∈ Icc a b, |F' x y| ≤ M) :
    HasDerivAt (fun x => ∫ y in a..b, F x y) (∫ y in a..b, F' c y) c := by
  set G : ℝ → ℝ → ℝ := fun x y => (F x y - F c y) / (x - c) with hGdef
  have hc_mem : c ∈ Icc (c - δ) (c + δ) := ⟨by linarith, by linarith⟩
  have hGslope : ∀ x y, x ≠ c → G x y = slope (fun z => F z y) c x := by
    intro x y hx
    rw [hGdef, slope_def_field]
  -- neighborhood events
  have hIoo_mem : Ioo (c - δ) (c + δ) ∈ 𝓝[≠] c :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have hne_event : ({c}ᶜ : Set ℝ) ∈ 𝓝[≠] c := self_mem_nhdsWithin
  have hclose : ∀ᶠ x in 𝓝[≠] c, x ∈ Ioo (c - δ) (c + δ) ∧ x ≠ c := by
    filter_upwards [hIoo_mem, hne_event] with x hx hxne
    exact ⟨hx, by simpa using hxne⟩
  -- slope of the parameter integral equals the integral of `G`
  have hslope_event : ∀ᶠ x in 𝓝[≠] c,
      slope (fun z => ∫ y in a..b, F z y) c x = ∫ y in a..b, G x y := by
    filter_upwards [hclose] with x hx
    obtain ⟨hxIoo, hxc⟩ := hx
    have hxmem : x ∈ Icc (c - δ) (c + δ) := ⟨hxIoo.1.le, hxIoo.2.le⟩
    have hxint : IntervalIntegrable (fun y => F x y) volume a b :=
      (hFcont x hxmem).intervalIntegrable_of_Icc hab
    have hcint : IntervalIntegrable (fun y => F c y) volume a b :=
      (hFcont c hc_mem).intervalIntegrable_of_Icc hab
    rw [slope_def_field, hGdef]
    rw [← intervalIntegral.integral_sub hxint hcint]
    rw [← intervalIntegral.integral_div (x - c) (fun y => F x y - F c y)]
  -- measurability and domination of the slope integrands
  have hmeas : ∀ᶠ x in 𝓝[≠] c,
      AEStronglyMeasurable (fun y => G x y) (volume.restrict (uIoc a b)) := by
    filter_upwards [hclose] with x hx
    obtain ⟨hxIoo, hxc⟩ := hx
    have hxmem : x ∈ Icc (c - δ) (c + δ) := ⟨hxIoo.1.le, hxIoo.2.le⟩
    have hsub : uIoc a b ⊆ Icc a b := by
      rw [Set.uIoc_of_le hab]; exact Ioc_subset_Icc_self
    have h1 : ContinuousOn (fun y => F x y - F c y) (uIoc a b) :=
      ((hFcont x hxmem).mono hsub).sub ((hFcont c hc_mem).mono hsub)
    have hcontG : ContinuousOn (fun y => (F x y - F c y) / (x - c)) (uIoc a b) := by
      have hconst : ContinuousOn (fun _ : ℝ => (x - c)⁻¹) (uIoc a b) := continuousOn_const
      have hmul : ContinuousOn (fun y => (F x y - F c y) * (x - c)⁻¹) (uIoc a b) := h1.mul hconst
      convert hmul using 1
      funext y; rw [div_eq_mul_inv]
    exact hcontG.aestronglyMeasurable measurableSet_uIoc
  have hdom : ∀ᶠ x in 𝓝[≠] c, ∀ᵐ y ∂volume, y ∈ uIoc a b → ‖G x y‖ ≤ M := by
    filter_upwards [hclose] with x hx
    obtain ⟨hxIoo, hxc⟩ := hx
    have hxmem : x ∈ Icc (c - δ) (c + δ) := ⟨hxIoo.1.le, hxIoo.2.le⟩
    refine Filter.Eventually.of_forall ?_
    intro y hy
    rw [Set.uIoc_of_le hab] at hy
    have hycc : y ∈ Icc a b := ⟨hy.1.le, hy.2⟩
    -- mean value theorem in the parameter
    have hcont_param : ContinuousOn (fun z => F z y) (Icc (min c x) (max c x)) := by
      intro z hz
      have hzmem : z ∈ Icc (c - δ) (c + δ) := by
        rcases le_total c x with hcx | hxc'
        · rw [min_eq_left hcx, max_eq_right hcx] at hz
          exact ⟨by linarith [hδ, hz.1], by linarith [hz.2, hxIoo.2]⟩
        · rw [min_eq_right hxc', max_eq_left hxc'] at hz
          exact ⟨by linarith [hz.1, hxIoo.1], by linarith [hδ, hz.2]⟩
      exact (hderiv z hzmem y hycc).continuousAt.continuousWithinAt
    have hslope_bound : |G x y| ≤ M := by
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · have hcont_lt : ContinuousOn (fun z => F z y) (Icc x c) := by
          simpa [min_eq_right hlt.le, max_eq_left hlt.le] using hcont_param
        have h := exists_hasDerivAt_eq_slope (fun z => F z y) (fun z => F' z y)
            hlt hcont_lt
            (by
              intro z hz
              have hzmem : z ∈ Icc (c - δ) (c + δ) := by
                exact ⟨by linarith [hxIoo.1, hz.1], by linarith [hδ, hz.2]⟩
              exact hderiv z hzmem y hycc)
        obtain ⟨ξ, hξ, hξeq⟩ := h
        have hξmem : ξ ∈ Icc (c - δ) (c + δ) :=
          ⟨by linarith [hxIoo.1, hξ.1], by linarith [hδ, hξ.2]⟩
        have hGeq : G x y = F' ξ y := by
          rw [hGdef, hξeq]; field_simp; ring
        simpa [hGeq] using hbound ξ hξmem y hycc
      · have hcont_gt : ContinuousOn (fun z => F z y) (Icc c x) := by
          simpa [min_eq_left hgt.le, max_eq_right hgt.le] using hcont_param
        have h := exists_hasDerivAt_eq_slope (fun z => F z y) (fun z => F' z y)
            hgt hcont_gt
            (by
              intro z hz
              have hzmem : z ∈ Icc (c - δ) (c + δ) := by
                exact ⟨by linarith [hδ, hz.1], by linarith [hxIoo.2, hz.2]⟩
              exact hderiv z hzmem y hycc)
        obtain ⟨ξ, hξ, hξeq⟩ := h
        have hξmem : ξ ∈ Icc (c - δ) (c + δ) :=
          ⟨by linarith [hδ, hξ.1], by linarith [hxIoo.2, hξ.2]⟩
        have hGeq : G x y = F' ξ y := by
          rw [hGdef, hξeq]
        simpa [hGeq] using hbound ξ hξmem y hycc
    exact hslope_bound
  -- pointwise convergence of the slopes
  have hpt : ∀ᵐ y ∂volume, y ∈ uIoc a b →
      Tendsto (fun x => G x y) (𝓝[≠] c) (𝓝 (F' c y)) := by
    refine Filter.Eventually.of_forall ?_
    intro y hy
    rw [Set.uIoc_of_le hab] at hy
    have hycc : y ∈ Icc a b := ⟨hy.1.le, hy.2⟩
    have hd := (hderiv c hc_mem y hycc).tendsto_slope
    refine hd.congr' ?_
    filter_upwards [hne_event] with x hx
    have hxne : x ≠ c := by simpa using hx
    exact (hGslope x y hxne).symm
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := a) (b := b) (l := 𝓝[≠] c)
    (bound := fun _ => M) (F := fun x y => G x y) (f := fun y => F' c y)
    hmeas hdom intervalIntegrable_const hpt
  rw [hasDerivAt_iff_tendsto_slope]
  exact hlim.congr' (Filter.EventuallyEq.symm hslope_event)

end CD005Scalar
