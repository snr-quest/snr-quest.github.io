import Probe3k
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

lemma gReal_sub_phi_hasDerivAt_zero {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    HasDerivAt (fun z : ℝ => gReal z - phi z) 0 y := by
  have h := (gReal_hasDerivAt hy0 hy2).sub (phi_hasDerivAt hy0 hy2)
  have hval : (∑' n : ℕ, (n : ℝ) * gCoef n * y ^ (n - 1)) - phiD y = 0 := by
    have hd := gRealD_eq_phiD hy0 hy2
    unfold gRealD at hd
    linarith
  have hfun : ((gReal - phi : ℝ → ℝ)) = fun z : ℝ => gReal z - phi z := by
    ext z; rfl
  rw [hfun] at h
  simpa [hval] using h

lemma gReal_sub_phi_const {y z : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2)
    (hz0 : 0 < z) (hz2 : z < 1 / 2) :
    gReal y - phi y = gReal z - phi z := by
  have hdiff : DifferentiableOn ℝ (fun t : ℝ => gReal t - phi t) (Set.Ioo 0 (1 / 2)) := by
    intro t ht
    exact (gReal_sub_phi_hasDerivAt_zero ht.1 ht.2).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv (fun t : ℝ => gReal t - phi t)) 0 (Set.Ioo 0 (1 / 2)) := by
    intro t ht
    exact (gReal_sub_phi_hasDerivAt_zero ht.1 ht.2).deriv
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hzero ⟨hy0, hy2⟩ ⟨hz0, hz2⟩

lemma gReal_eq_phi {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) : gReal y = phi y := by
  have hlim_sub : Tendsto (fun z : ℝ => gReal z - phi z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := gReal_tendsto_zero.sub phi_tendsto_zero
    simpa using h
  have hpos_z : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 0 < z := by
    rw [eventually_nhdsWithin_iff]
    exact Eventually.of_forall (fun z hz => hz)
  have hbig' : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), z < 1 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
  have hconstlim : Tendsto (fun z : ℝ => gReal z - phi z) (𝓝[>] (0:ℝ))
      (𝓝 (gReal (1/4) - phi (1/4))) := by
    have heq : (fun _ : ℝ => gReal (1/4) - phi (1/4)) =ᶠ[𝓝[>] (0:ℝ)]
        (fun z : ℝ => gReal z - phi z) := by
      filter_upwards [hpos_z, hbig'] with z hzpos hz
      exact (gReal_sub_phi_const hzpos hz (show (0:ℝ) < 1/4 by norm_num)
        (show (1/4:ℝ) < 1/2 by norm_num)).symm
    exact tendsto_const_nhds.congr' heq
  have h14 : gReal (1/4) - phi (1/4) = 0 := tendsto_nhds_unique hconstlim hlim_sub
  have hy := gReal_sub_phi_const hy0 hy2 (show (0:ℝ) < 1/4 by norm_num)
    (show (1/4:ℝ) < 1/2 by norm_num)
  linarith

end CD005Envelope
