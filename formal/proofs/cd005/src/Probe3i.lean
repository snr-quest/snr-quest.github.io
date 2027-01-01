import Probe3h
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

lemma summable_four_pow_mul {c : ℝ} (_hc : 0 ≤ c) :
    Summable (fun k : ℕ => c * ((k : ℝ) + 2) * (1 / 4 : ℝ) ^ k) := by
  have hr : (0:ℝ) ≤ 1 / 4 := by norm_num
  have hr1 : (1 / 4 : ℝ) < 1 := by norm_num
  have h1 := summable_succ_mul_geom hr hr1
  have h2 : Summable (fun k : ℕ => (1 : ℝ) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one hr hr1).mul_left 1
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 2) * (1 / 4 : ℝ) ^ k) := by
    convert h1.add h2 using 1
    ext k
    ring
  simpa [mul_assoc] using hsum.mul_left c

lemma gRealD_tendsto_two : Tendsto gRealD (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have hc0 : ∀ k : ℕ, 0 ≤ ((k : ℝ) + 1) * gCoef (k + 1) := by
    intro k; exact mul_nonneg (by positivity) (gCoef_nonneg _)
  have hc : ∀ k : ℕ, ((k : ℝ) + 1) * gCoef (k + 1) ≤
      6 * ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
    intro k
    have h1 := le_of_abs_le (gCoef_le (n := k + 1))
    have hA : (0 : ℝ) ≤ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by positivity
    have hpowk : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) := by rw [pow_succ]
    calc ((k : ℝ) + 1) * gCoef (k + 1)
        ≤ ((k : ℝ) + 1) * (6 * (1 / 2 : ℝ) ^ (k + 1)) := by
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by rw [hpowk]; ring
      _ ≤ 6 * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by nlinarith [hA]
      _ = 6 * ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by ring
  set Knum : ℝ := ∑' k : ℕ, 3 * ((k : ℝ) + 2) * (1 / 4 : ℝ) ^ k with hKnum
  have hKsum : Summable (fun k : ℕ => 3 * ((k : ℝ) + 2) * (1 / 4 : ℝ) ^ k) :=
    summable_four_pow_mul (by norm_num)
  have hKnonneg : 0 ≤ Knum := by
    rw [hKnum]
    exact tsum_nonneg (fun k => by positivity)
  have hlim_lin : Tendsto (fun y : ℝ => Knum * ‖y‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hnorm : Tendsto (fun y : ℝ => ‖y‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun y : ℝ => ‖y‖) := continuous_norm
      have h0 : Tendsto (fun y : ℝ => ‖y‖) (𝓝 (0:ℝ)) (𝓝 0) := by
        simpa using hcont.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    simpa using hnorm.const_mul Knum
  have hsub : Tendsto (fun y : ℝ => gRealD y - 2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (f := fun y : ℝ => gRealD y - 2)
      (a := fun y : ℝ => Knum * ‖y‖) ?_ hlim_lin
    have hev : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0 < y ∧ y < 1 / 2 := by
      have hlt : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), y < 1 / 2 := by
        exact eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
      have hpos : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), 0 < y := by
        rw [eventually_nhdsWithin_iff]
        exact Eventually.of_forall (fun y hy => hy)
      exact hpos.and hlt
    filter_upwards [hev] with y hy
    obtain ⟨hy0, hy2⟩ := hy
    have hyabs : |y| = y := abs_of_pos hy0
    have hsumc : Summable (fun k : ℕ => (((k : ℝ) + 1) * gCoef (k + 1)) * y ^ k) := by
      exact summable_series_of_bound (C := 6) (by norm_num) hc0 hc hy0.le (by linarith)
    have hshift := gRealD_eq_shift hy0 (by linarith)
    have hhas : HasSum (fun k : ℕ => (((k : ℝ) + 1) * gCoef (k + 1)) * y ^ k) (gRealD y) := by
      rw [hshift]
      exact hsumc.hasSum
    have hsplit := (hasSum_nat_add_iff' 1).mpr hhas
    have hsum1 : ∑ i ∈ Finset.range 1, (((i : ℝ) + 1) * gCoef (i + 1)) * y ^ i = 2 := by
      norm_num [gCoef, Nat.choose]
    rw [hsum1] at hsplit
    have hgd : gRealD y - 2 =
        ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) * y ^ (k + 1) :=
      hsplit.tsum_eq.symm
    have hterm : ∀ k : ℕ, |(((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) * y ^ (k + 1)| ≤
        y * (3 * ((k : ℝ) + 2) * (1 / 4 : ℝ) ^ k) := by
      intro k
      have hcb := hc (k + 1)
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      have hc2 : (((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) ≤
          6 * ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ (k + 1) := by
        have hcb' := hc (k + 1)
        simpa only [hcast] using hcb'
      have hc2n : 0 ≤ (((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) :=
        hc0 (k + 1)
      have hpowpos : 0 ≤ y ^ (k + 1) := pow_nonneg hy0.le _
      rw [abs_of_nonneg (mul_nonneg hc2n hpowpos)]
      have hpowle : y ^ (k + 1) = y * y ^ k := by rw [pow_succ']
      have hyk : y ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hy0.le hy2.le k
      have hpc : y * y ^ k ≤ y * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hyk hy0.le
      calc (((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) * y ^ (k + 1)
          = (((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) * (y * y ^ k) := by rw [hpowle]
        _ ≤ (6 * ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ (k + 1)) * (y * y ^ k) :=
            mul_le_mul_of_nonneg_right hc2 (mul_nonneg hy0.le (pow_nonneg hy0.le k))
        _ ≤ (6 * ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ (k + 1)) * (y * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hpc (by positivity)
        _ = y * (3 * ((k : ℝ) + 2) * (1 / 4 : ℝ) ^ k) := by
            calc (6 * ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ (k + 1)) * (y * (1 / 2 : ℝ) ^ k)
                = y * (3 * ((k : ℝ) + 2) *
                    ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k)) := by
                  rw [pow_succ]; ring
              _ = y * (3 * ((k : ℝ) + 2) * (1 / 4 : ℝ) ^ k) := by
                  rw [show (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (1 / 4 : ℝ) ^ k by
                    rw [← mul_pow]; norm_num]
    have hKterm : Summable (fun k : ℕ => 3 * ((k : ℝ) + 2) * (1 / 4 : ℝ) ^ k) := hKsum
    have habs_sum : Summable (fun k : ℕ =>
        |(((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) * y ^ (k + 1)|) :=
      Summable.of_nonneg_of_le (f := fun k : ℕ => y * (3 * ((k : ℝ) + 2) * (1 / 4 : ℝ) ^ k))
        (g := fun k : ℕ => |(((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) * y ^ (k + 1)|)
        (fun k => abs_nonneg _) (fun k => hterm k) (hKsum.mul_left y)
    have hnorm_sum : Summable (fun k : ℕ =>
        ‖(((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) * y ^ (k + 1)‖) := by
      simpa [Real.norm_eq_abs] using habs_sum
    calc ‖gRealD y - 2‖ = ‖∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) * y ^ (k + 1)‖ := by
          rw [hgd]
      _ ≤ ∑' k : ℕ, ‖(((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) * y ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ = ∑' k : ℕ, |(((k + 1 : ℕ) : ℝ) + 1) * gCoef (k + 1 + 1) * y ^ (k + 1)| := by
          apply tsum_congr; intro k; rw [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, y * (3 * ((k : ℝ) + 2) * (1 / 4 : ℝ) ^ k) :=
          habs_sum.tsum_le_tsum hterm (hKsum.mul_left y)
      _ = y * Knum := by rw [tsum_mul_left, hKnum]
      _ = Knum * ‖y‖ := by rw [Real.norm_eq_abs, hyabs]; ring
  have h2 := hsub.add_const 2
  simpa using h2

end CD005Envelope
