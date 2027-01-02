import Probe3e
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

def gRealD2 (y : ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) * (((m : ℝ) + 1) * gCoef (m + 1)) * y ^ (m - 1)

lemma tendsto_poly_N2 : ∀ {y : ℝ}, |y| < 1 / 2 →
    Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * gCoef N * y ^ N) atTop (𝓝 0) := by
  intro y hy
  have hr0 : (0 : ℝ) ≤ |y| / 2 := by positivity
  have hr1 : |y| / 2 < 1 := by linarith [abs_nonneg y]
  have hpow := tendsto_pow_const_mul_const_pow_of_lt_one (k := 2) hr0 hr1
  have h6 := hpow.const_mul 6
  -- squeeze norm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun N : ℕ => 6 * ((N : ℝ) ^ 2 * (|y| / 2) ^ N)) ?_ ?_ (by simpa using h6)
  · intro N; exact norm_nonneg _
  · intro N
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg N),
      abs_of_nonneg (gCoef_nonneg N)]
    have h1 := le_of_abs_le (gCoef_le (n := N))
    have h1' : gCoef N ≤ 6 * (1 / 2 : ℝ) ^ N := h1
    have hN : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    calc (N : ℝ) ^ 2 * gCoef N * |y| ^ N
        ≤ (N : ℝ) ^ 2 * (6 * (1 / 2 : ℝ) ^ N) * |y| ^ N := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1' hN) (pow_nonneg (abs_nonneg y) N)
      _ = 6 * ((N : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ N * |y| ^ N)) := by ring
      _ = 6 * ((N : ℝ) ^ 2 * (|y| / 2) ^ N) := by
            rw [← mul_pow, show (1 / 2 : ℝ) * |y| = |y| / 2 by ring]

lemma gRealD2_summable {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    Summable (fun m : ℕ => (m : ℝ) * (((m : ℝ) + 1) * gCoef (m + 1)) * y ^ (m - 1)) := by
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
  exact summable_derivSeries_of_bound (C := 6) (by norm_num) hc0 hc hy0 (by linarith)

lemma gPolyD2_eventually_eq (y : ℝ) :
    ∀ᶠ N : ℕ in atTop, gPolyD2 N y =
      ∑ m ∈ Finset.range N, (m : ℝ) * (((m : ℝ) + 1) * gCoef (m + 1)) * y ^ (m - 1) := by
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  unfold gPolyD2
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_sub, mul_neg, neg_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rcases k with _ | j
  · simp
  · have hpow1 : j + 1 + 1 - 2 = j := by omega
    have hpow2 : j + 1 - 1 = j := by omega
    rw [hpow1, hpow2]
    push_cast
    ring

lemma gReal_ODE {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    y * (2 - y) * gRealD2 y + (1 - y) * gRealD y = 2 := by
  have hyabs : |y| < 1 / 2 := by rw [abs_of_pos hy0]; exact hy2
  have hsum_g : Summable (fun n : ℕ => gCoef n * y ^ n) :=
    summable_gTerm_pos hy0.le (by linarith)
  have hsum_d : Summable (fun n : ℕ => (n : ℝ) * gCoef n * y ^ (n - 1)) :=
    summable_gD_pos hy0 (by linarith)
  have hsum_d2 := gRealD2_summable hy0 hy2
  have htend_poly : Tendsto (fun N : ℕ => gPoly N y) atTop (𝓝 (gReal y)) := by
    have h := (hsum_g.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    simpa [gPoly, gReal, Function.comp_def] using h
  have htend_D : Tendsto (fun N : ℕ => gPolyD N y) atTop
      (𝓝 (∑' n : ℕ, (n : ℝ) * gCoef n * y ^ (n - 1))) := by
    have h := (hsum_d.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    simpa [gPolyD, Function.comp_def] using h
  have htend_D2 : Tendsto (fun N : ℕ => gPolyD2 N y) atTop (𝓝 (gRealD2 y)) := by
    have h := hsum_d2.hasSum.tendsto_sum_nat
    exact h.congr' (Filter.EventuallyEq.symm (gPolyD2_eventually_eq y))
  have htend_N2 := tendsto_poly_N2 hyabs
  have hlin : Tendsto (fun N : ℕ =>
      y * (2 - y) * gPolyD2 N y + (1 - y) * gPolyD N y) atTop
      (𝓝 (y * (2 - y) * gRealD2 y + (1 - y) * gRealD y)) := by
    exact ((htend_D2.const_mul (y * (2 - y))).add (htend_D.const_mul (1 - y)))
  have hrhs : Tendsto (fun N : ℕ => 2 - (N : ℝ) ^ 2 * gCoef N * y ^ N) atTop (𝓝 (2 - 0)) := by
    exact tendsto_const_nhds.sub htend_N2
  have heq : (fun N : ℕ => y * (2 - y) * gPolyD2 N y + (1 - y) * gPolyD N y) =ᶠ[atTop]
      (fun N : ℕ => 2 - (N : ℝ) ^ 2 * gCoef N * y ^ N) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact gPoly_ode N hN y
  have hlim : Tendsto (fun N : ℕ =>
      y * (2 - y) * gPolyD2 N y + (1 - y) * gPolyD N y) atTop (𝓝 (2 - 0)) :=
    hrhs.congr' heq.symm
  have := tendsto_nhds_unique hlin hlim
  simpa using this

end CD005Envelope
