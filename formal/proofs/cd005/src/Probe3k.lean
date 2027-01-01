import Probe3j
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

lemma phi_tendsto_zero : Tendsto phi (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hw_cont : ContinuousAt (fun y : ℝ => Real.arccos (1 - y)) 0 := by
    have hlin : ContinuousAt (fun y : ℝ => 1 - y) 0 := by fun_prop
    exact Real.continuous_arccos.continuousAt.comp hlin
  have hw0 : Tendsto (fun y : ℝ => Real.arccos (1 - y)) (𝓝 (0:ℝ)) (𝓝 0) := by
    have h := hw_cont.tendsto
    simpa using h
  have hw : Tendsto (fun y : ℝ => Real.arccos (1 - y)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    hw0.mono_left nhdsWithin_le_nhds
  have h := hw.pow 2
  change Tendsto (fun x : ℝ => Real.arccos (1 - x) ^ 2) (𝓝[>] (0:ℝ)) (𝓝 0)
  simpa using h

lemma gReal_bound {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) : |gReal y| ≤ 4 * y := by
  have hyabs : |y| = y := abs_of_pos hy0
  have hsum : Summable (fun n : ℕ => gCoef n * y ^ n) :=
    summable_gTerm_pos hy0.le (by linarith)
  have hsplit := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
  have hsum1 : ∑ i ∈ Finset.range 1, gCoef i * y ^ i = 0 := by simp [gCoef]
  rw [hsum1, sub_zero] at hsplit
  have hgd : gReal y = ∑' k : ℕ, gCoef (k + 1) * y ^ (k + 1) :=
    hsplit.tsum_eq.symm
  rw [hgd]
  have hterm : ∀ k : ℕ, |gCoef (k + 1) * y ^ (k + 1)| ≤ y * (3 * (1 / 4 : ℝ) ^ k) := by
    intro k
    have h1 := le_of_abs_le (gCoef_le (n := k + 1))
    have hcnonneg := gCoef_nonneg (k + 1)
    have hpowpos : 0 ≤ y ^ (k + 1) := pow_nonneg hy0.le _
    rw [abs_of_nonneg (mul_nonneg hcnonneg hpowpos)]
    have hpowle : y ^ (k + 1) = y * y ^ k := by rw [pow_succ']
    have hyk : y ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hy0.le hy2.le k
    have hpc : y * y ^ k ≤ y * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hyk hy0.le
    calc gCoef (k + 1) * y ^ (k + 1)
        = gCoef (k + 1) * (y * y ^ k) := by rw [hpowle]
      _ ≤ (6 * (1 / 2 : ℝ) ^ (k + 1)) * (y * y ^ k) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hy0.le (pow_nonneg hy0.le k))
      _ ≤ (6 * (1 / 2 : ℝ) ^ (k + 1)) * (y * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hpc (by positivity)
      _ = y * (3 * (1 / 4 : ℝ) ^ k) := by
          calc (6 * (1 / 2 : ℝ) ^ (k + 1)) * (y * (1 / 2 : ℝ) ^ k)
              = y * (3 * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k)) := by
                rw [show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) by rw [pow_succ]]
                ring
            _ = y * (3 * (1 / 4 : ℝ) ^ k) := by
                rw [show (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (1 / 4 : ℝ) ^ k by
                  rw [← mul_pow]; norm_num]
  have hgeom : Summable (fun k : ℕ => 3 * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3
  have habs_sum : Summable (fun k : ℕ => |gCoef (k + 1) * y ^ (k + 1)|) :=
    Summable.of_nonneg_of_le (f := fun k : ℕ => y * (3 * (1 / 4 : ℝ) ^ k))
      (g := fun k : ℕ => |gCoef (k + 1) * y ^ (k + 1)|)
      (fun k => abs_nonneg _) (fun k => hterm k) (hgeom.mul_left y)
  have hnorm_sum : Summable (fun k : ℕ => ‖gCoef (k + 1) * y ^ (k + 1)‖) := by
    simpa [Real.norm_eq_abs] using habs_sum
  calc |∑' k : ℕ, gCoef (k + 1) * y ^ (k + 1)|
    = ‖∑' k : ℕ, gCoef (k + 1) * y ^ (k + 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖gCoef (k + 1) * y ^ (k + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' k : ℕ, |gCoef (k + 1) * y ^ (k + 1)| := by
        apply tsum_congr; intro k; rw [Real.norm_eq_abs]
    _ ≤ ∑' k : ℕ, y * (3 * (1 / 4 : ℝ) ^ k) :=
        habs_sum.tsum_le_tsum hterm (hgeom.mul_left y)
    _ = y * (∑' k : ℕ, 3 * (1 / 4 : ℝ) ^ k) := by rw [tsum_mul_left]
    _ = y * 4 := by
        congr 1
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
    _ = 4 * y := by ring

lemma gReal_tendsto_zero : Tendsto gReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hev : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0 < y ∧ y < 1 / 2 := by
    have hlt : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), y < 1 / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
    have hpos : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0 < y := by
      rw [eventually_nhdsWithin_iff]
      exact Eventually.of_forall (fun y hy => hy)
    exact hpos.and hlt
  have hlim4 : Tendsto (fun y : ℝ => 4 * y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun y : ℝ => y) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      (tendsto_id : Tendsto (fun y : ℝ => y) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul 4
  refine squeeze_zero_norm' (f := gReal) (a := fun y : ℝ => 4 * y) ?_ hlim4
  filter_upwards [hev] with y hy
  simpa [Real.norm_eq_abs, abs_of_pos hy.1] using gReal_bound hy.1 hy.2

lemma gRealD_eq_phiD {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) : gRealD y = phiD y := by
  have hu : 0 < y * (2 - y) := by nlinarith
  have hrpos : 0 < Real.sqrt (y * (2 - y)) := Real.sqrt_pos.mpr hu
  have hprod : gW y = 0 := by
    have hzero : Tendsto gW (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ => gRealD z - phiD z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have h := gRealD_tendsto_two.sub phiD_tendsto_two
        simpa using h
      have h2 : Tendsto (fun z : ℝ => Real.sqrt (z * (2 - z))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have hlinT : Tendsto (fun z : ℝ => z * (2 - z)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
          have hcont : Continuous (fun z : ℝ => z * (2 - z)) := by fun_prop
          have h := (hcont.tendsto (0:ℝ)).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := (0:ℝ)))
          simpa using h
        have hsqrtT : Tendsto Real.sqrt (𝓝 (0:ℝ)) (𝓝 0) := by
          have h := Real.continuous_sqrt.tendsto (0:ℝ)
          simpa using h
        have h := hsqrtT.comp hlinT
        change Tendsto (fun z : ℝ => Real.sqrt (z * (2 - z))) (𝓝[>] (0:ℝ)) (𝓝 0)
        simpa [Function.comp_def] using h
      have h := h1.mul h2
      change Tendsto (fun x : ℝ => (gRealD x - phiD x) * Real.sqrt (x * (2 - x)))
        (𝓝[>] (0:ℝ)) (𝓝 0)
      simpa using h
    have hpos_z : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 0 < z := by
      rw [eventually_nhdsWithin_iff]
      exact Eventually.of_forall (fun z hz => hz)
    have hbig' : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), z < 1 / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
    have hconstlim : Tendsto gW (𝓝[>] (0:ℝ)) (𝓝 (gW (1/4))) := by
      have heq : (fun _ : ℝ => gW (1/4)) =ᶠ[𝓝[>] (0:ℝ)] gW := by
        filter_upwards [hpos_z, hbig'] with z hzpos hz
        exact (gW_const hzpos hz (by norm_num) (by norm_num)).symm
      exact tendsto_const_nhds.congr' heq
    have h14 : gW (1/4) = 0 := tendsto_nhds_unique hconstlim hzero
    rw [gW_const hy0 hy2 (show (0:ℝ) < 1/4 by norm_num) (show (1/4:ℝ) < 1/2 by norm_num), h14]
  unfold gW at hprod
  have := mul_eq_zero.mp hprod
  rcases this with h | h
  · linarith
  · exact (hrpos.ne' h).elim

end CD005Envelope
