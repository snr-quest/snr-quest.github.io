import Probe3i
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

lemma phiD_tendsto_two : Tendsto phiD (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  set w : ℝ → ℝ := fun y => Real.arccos (1 - y) with hwdef
  have hw_cont : ContinuousAt w 0 := by
    have hlin : ContinuousAt (fun y : ℝ => 1 - y) 0 := by fun_prop
    exact Real.continuous_arccos.continuousAt.comp hlin
  have hw0 : Tendsto w (𝓝 (0:ℝ)) (𝓝 0) := by
    have h := hw_cont.tendsto
    simpa [w] using h
  have hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) := hw0.mono_left nhdsWithin_le_nhds
  have hpos_y : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0 < y := by
    rw [eventually_nhdsWithin_iff]
    exact Eventually.of_forall (fun y hy => hy)
  have hwpos : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0 < w y := by
    filter_upwards [hpos_y] with y hy
    exact Real.arccos_pos.mpr (by linarith)
  have hwin : Tendsto w (𝓝[>] (0:ℝ)) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hw, hwpos.mono (fun y hy => ne_of_gt hy)⟩
  have hsin : Tendsto (fun y : ℝ => Real.sin (w y) / w y) (𝓝[>] (0:ℝ)) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hwin
  have hy_lt : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), y < 1 := by
    exact eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  have heqE : (fun y : ℝ => 2 / (Real.sin (w y) / w y)) =ᶠ[𝓝[>] (0:ℝ)] phiD := by
    filter_upwards [hpos_y, hwpos, hy_lt] with y hy hyw hy1
    have hsin_eq : Real.sin (w y) = Real.sqrt (y * (2 - y)) := by
      simp only [w]
      rw [Real.sin_arccos]
      congr 1
      ring
    have hrpos : 0 < Real.sqrt (y * (2 - y)) := by
      apply Real.sqrt_pos.mpr; nlinarith
    unfold phiD
    rw [hsin_eq]
    simp only [w]
    field_simp [hyw.ne', hrpos.ne']
  have hlim : Tendsto (fun y : ℝ => 2 / (Real.sin (w y) / w y)) (𝓝[>] (0:ℝ)) (𝓝 2) := by
    have hconst : Tendsto (fun y : ℝ => (2:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 2) := tendsto_const_nhds
    have h := hconst.div hsin (by norm_num : (1:ℝ) ≠ 0)
    have hfun : ((fun y : ℝ => (2:ℝ)) / fun y : ℝ => Real.sin (w y) / w y) =
        fun y : ℝ => 2 / (Real.sin (w y) / w y) := by
      ext y; rfl
    rw [hfun] at h
    simpa using h
  exact hlim.congr' heqE

end CD005Envelope
