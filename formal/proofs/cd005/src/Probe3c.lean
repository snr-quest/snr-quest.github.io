import Probe3b
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

lemma summable_succ_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := by
  have h1 := summable_n_mul_geom hr0 hr1
  have h2 : Summable (fun n : ℕ => (1 : ℝ) * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left 1
  convert h1.add h2 using 1
  ext n
  ring

lemma summable_series_of_bound {c : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hc0 : ∀ n, 0 ≤ c n)
    (hc : ∀ n, c n ≤ C * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n)
    {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z < 2) :
    Summable (fun n : ℕ => c n * z ^ n) := by
  have hr : (0:ℝ) ≤ z / 2 := by positivity
  have hr1 : z / 2 < 1 := by linarith
  have h0 : Summable (fun n : ℕ => C * (((n : ℝ) + 1) * (z / 2) ^ n)) :=
    (summable_succ_mul_geom hr hr1).mul_left C
  apply Summable.of_norm_bounded h0
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc0 n) (pow_nonneg hz0 n))]
  calc c n * z ^ n ≤ (C * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) * z ^ n :=
        mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hz0 n)
    _ = C * (((n : ℝ) + 1) * (z / 2) ^ n) := by
        rw [mul_assoc, mul_assoc, ← mul_pow]; ring_nf

lemma summable_derivSeries_of_bound {c : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hc0 : ∀ n, 0 ≤ c n)
    (hc : ∀ n, c n ≤ C * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n)
    {z : ℝ} (hz0 : 0 < z) (hz2 : z < 2) :
    Summable (fun n : ℕ => (n : ℝ) * c n * z ^ (n - 1)) := by
  have hr : (0:ℝ) ≤ z / 2 := by positivity
  have hr1 : z / 2 < 1 := by linarith
  have h1 := summable_n_sq_mul_geom hr hr1
  have h2 := summable_n_mul_geom hr hr1
  have hsum : Summable (fun n : ℕ => ((n : ℝ) * ((n : ℝ) + 1)) * (z / 2) ^ n) := by
    convert h1.add h2 using 1
    ext n
    ring
  have h0 : Summable (fun n : ℕ => (C / z) * (((n : ℝ) * ((n : ℝ) + 1)) * (z / 2) ^ n)) :=
    hsum.mul_left _
  apply Summable.of_norm_bounded h0
  intro n
  rcases n with _ | m
  · simp
  · have hpow : z ^ (m + 1 - 1) = z ^ m := by simp
    rw [hpow, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc0 _)) (pow_nonneg hz0.le _))]
    have hcm := hc (m + 1)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    have hstep : ((m + 1 : ℕ) : ℝ) * c (m + 1) * z ^ m ≤
        ((m + 1 : ℕ) : ℝ) * (C * (((m + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + 1)) * z ^ m := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcm (by positivity)) (pow_nonneg hz0.le m)
    refine hstep.trans_eq ?_
    rw [hcast2, hcast]
    have hz1 : (1 / 2 : ℝ) ^ (m + 1) = 1 / 2 ^ (m + 1) := by rw [one_div_pow]
    have hz2' : (z / 2) ^ (m + 1) = z ^ (m + 1) / 2 ^ (m + 1) := by rw [div_pow]
    have hz3 : z ^ (m + 1) = z ^ m * z := by rw [pow_add, pow_one]
    rw [hz1, hz2', hz3]
    have hz' : z ≠ 0 := hz0.ne'
    field_simp [hz']

lemma series_hasDerivAt_pos (c : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hc0 : ∀ n, 0 ≤ c n)
    (hc : ∀ n, c n ≤ C * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n)
    {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    HasDerivAt (fun z => ∑' n : ℕ, c n * z ^ n)
      (∑' n : ℕ, (n : ℝ) * c n * y ^ (n - 1)) y := by
  set D : ℝ := ∑' n : ℕ, (n : ℝ) * c n * y ^ (n - 1) with hD
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hsum_y : Summable (fun n : ℕ => c n * y ^ n) :=
    summable_series_of_bound hC hc0 hc hy0.le (by linarith)
  have hsum_D : Summable (fun n : ℕ => (n : ℝ) * c n * y ^ (n - 1)) :=
    summable_derivSeries_of_bound hC hc0 hc hy0 (by linarith)
  have hsum_err : ∀ h : ℝ, |h| ≤ y / 2 →
      Summable (fun n : ℕ => c n * ((y + h) ^ n - y ^ n - h * ((n : ℝ) * y ^ (n - 1)))) := by
    intro h hh
    have hyh0 : 0 < y + h := by
      have := (abs_le.mp hh).1; linarith
    have hyh4 : y + h < 3 / 4 := by
      have := (abs_le.mp hh).2; linarith
    have hr : (0:ℝ) ≤ 3 * y / 4 := by positivity
    have hr1 : 3 * y / 4 < 1 := by linarith
    have hmaj : Summable (fun n : ℕ => |h| ^ 2 * ((4 * C / y ^ 2) *
        (((n : ℝ) + 1) * (3 * y / 4) ^ n))) :=
      (summable_succ_mul_geom hr hr1).mul_left _ |>.mul_left _
    apply Summable.of_norm_bounded hmaj
    intro n
    have hpow := pow_diff_bound hy0 hh n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 n)]
    calc c n * |(y + h) ^ n - y ^ n - h * ((n : ℝ) * y ^ (n - 1))|
        ≤ c n * (|h| ^ 2 * (4 / y ^ 2) * (3 * y / 2) ^ n) :=
            mul_le_mul_of_nonneg_left hpow (hc0 n)
      _ ≤ (C * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) *
            (|h| ^ 2 * (4 / y ^ 2) * (3 * y / 2) ^ n) := by
            exact mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ = |h| ^ 2 * ((4 * C / y ^ 2) * (((n : ℝ) + 1) * (3 * y / 4) ^ n)) := by
            calc (C * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) *
                (|h| ^ 2 * (4 / y ^ 2) * (3 * y / 2) ^ n)
                = |h| ^ 2 * (4 * C / y ^ 2 * ((n : ℝ) + 1) *
                    ((1 / 2 : ℝ) ^ n * (3 * y / 2) ^ n)) := by ring
              _ = |h| ^ 2 * ((4 * C / y ^ 2) * (((n : ℝ) + 1) * (3 * y / 4) ^ n)) := by
                    rw [show (1 / 2 : ℝ) ^ n * (3 * y / 2) ^ n = (3 * y / 4) ^ n by
                      rw [← mul_pow, show (1 / 2 : ℝ) * (3 * y / 2) = 3 * y / 4 by ring]]
                    ring
  have hdiff : ∀ h : ℝ, |h| ≤ y / 2 →
      (∑' n : ℕ, c n * (y + h) ^ n) - (∑' n : ℕ, c n * y ^ n) - h * D =
        ∑' n : ℕ, c n * ((y + h) ^ n - y ^ n - h * ((n : ℝ) * y ^ (n - 1))) := by
    intro h hh
    have hyh0 : 0 < y + h := by
      have := (abs_le.mp hh).1; linarith
    have hyh4 : y + h < 3 / 4 := by
      have := (abs_le.mp hh).2; linarith
    have hsum_yh : Summable (fun n : ℕ => c n * (y + h) ^ n) :=
      summable_series_of_bound hC hc0 hc hyh0.le (by linarith)
    have hA : HasSum (fun n : ℕ => c n * (y + h) ^ n) (∑' n : ℕ, c n * (y + h) ^ n) :=
      hsum_yh.hasSum
    have hB : HasSum (fun n : ℕ => c n * y ^ n) (∑' n : ℕ, c n * y ^ n) := hsum_y.hasSum
    have hE : HasSum (fun n : ℕ => (n : ℝ) * c n * y ^ (n - 1)) D := hsum_D.hasSum
    have hcomb := (hA.sub hB).sub (hE.mul_left h)
    have hterm : (fun n : ℕ => c n * (y + h) ^ n - c n * y ^ n -
        h * ((n : ℝ) * c n * y ^ (n - 1))) =
        (fun n : ℕ => c n * ((y + h) ^ n - y ^ n - h * ((n : ℝ) * y ^ (n - 1)))) := by
      ext n; ring
    rw [hterm] at hcomb
    exact hcomb.tsum_eq.symm
  -- error bound constant
  have hgeom : Summable (fun n : ℕ => ((n : ℝ) + 1) * (3 * y / 4) ^ n) :=
    summable_succ_mul_geom (by positivity : (0:ℝ) ≤ 3 * y / 4) (by linarith)
  set K : ℝ := |y| ^ 0 * ((4 * C / y ^ 2) * ∑' n : ℕ, ((n : ℝ) + 1) * (3 * y / 4) ^ n) with hK
  have hK_nonneg : 0 ≤ K := by
    rw [hK]
    apply mul_nonneg
    · positivity
    · apply mul_nonneg (by positivity)
      exact tsum_nonneg (fun n => mul_nonneg (by positivity) (pow_nonneg (by positivity) n))
  have hev : ∀ᶠ h : ℝ in 𝓝 (0:ℝ), |h| ≤ min (y / 2) (ε / (K + 1)) := by
    have hpos1 : 0 < y / 2 := by linarith
    have hpos2 : 0 < ε / (K + 1) := div_pos hε (by linarith)
    have hball := Metric.ball_mem_nhds (0:ℝ) (lt_min hpos1 hpos2)
    filter_upwards [hball] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    exact le_of_lt (lt_of_lt_of_le hh (le_of_eq rfl))
  filter_upwards [hev] with h hh
  have hh1 : |h| ≤ y / 2 := le_trans hh (min_le_left _ _)
  have hh2 : |h| ≤ ε / (K + 1) := le_trans hh (min_le_right _ _)
  simp only [smul_eq_mul]
  rw [hdiff h hh1]
  have herr_sum := hsum_err h hh1
  have hmaj : Summable (fun n : ℕ => |h| ^ 2 * ((4 * C / y ^ 2) *
      (((n : ℝ) + 1) * (3 * y / 4) ^ n))) :=
    ((summable_succ_mul_geom (by positivity : (0:ℝ) ≤ 3 * y / 4) (by linarith)).mul_left _).mul_left _
  have hterm_bound : ∀ n : ℕ, ‖c n * ((y + h) ^ n - y ^ n - h * ((n : ℝ) * y ^ (n - 1)))‖ ≤
      |h| ^ 2 * ((4 * C / y ^ 2) * (((n : ℝ) + 1) * (3 * y / 4) ^ n)) := by
    intro n
    have hpow := pow_diff_bound hy0 hh1 n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 n)]
    calc c n * |(y + h) ^ n - y ^ n - h * ((n : ℝ) * y ^ (n - 1))|
        ≤ c n * (|h| ^ 2 * (4 / y ^ 2) * (3 * y / 2) ^ n) :=
            mul_le_mul_of_nonneg_left hpow (hc0 n)
      _ ≤ (C * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) *
            (|h| ^ 2 * (4 / y ^ 2) * (3 * y / 2) ^ n) := by
            exact mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ = |h| ^ 2 * ((4 * C / y ^ 2) * (((n : ℝ) + 1) * (3 * y / 4) ^ n)) := by
            calc (C * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) *
                (|h| ^ 2 * (4 / y ^ 2) * (3 * y / 2) ^ n)
                = |h| ^ 2 * (4 * C / y ^ 2 * ((n : ℝ) + 1) *
                    ((1 / 2 : ℝ) ^ n * (3 * y / 2) ^ n)) := by ring
              _ = |h| ^ 2 * ((4 * C / y ^ 2) * (((n : ℝ) + 1) * (3 * y / 4) ^ n)) := by
                    rw [show (1 / 2 : ℝ) ^ n * (3 * y / 2) ^ n = (3 * y / 4) ^ n by
                      rw [← mul_pow, show (1 / 2 : ℝ) * (3 * y / 2) = 3 * y / 4 by ring]]
                    ring
  have hbound : ‖∑' n : ℕ, c n * ((y + h) ^ n - y ^ n - h * ((n : ℝ) * y ^ (n - 1)))‖ ≤
      |h| ^ 2 * K := by
    have hnormsum : Summable (fun n : ℕ =>
        ‖c n * ((y + h) ^ n - y ^ n - h * ((n : ℝ) * y ^ (n - 1)))‖) :=
      by
        refine Summable.of_norm_bounded hmaj (fun n => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hterm_bound n
    have h1 := norm_tsum_le_tsum_norm hnormsum
    have h2 := hnormsum.tsum_le_tsum hterm_bound hmaj
    have h3 : ∑' n : ℕ, |h| ^ 2 * ((4 * C / y ^ 2) * (((n : ℝ) + 1) * (3 * y / 4) ^ n)) =
        |h| ^ 2 * K := by
      rw [hK]
      simp only [pow_zero]
      rw [tsum_mul_left, tsum_mul_left, ← mul_assoc]
      ring_nf
    exact h1.trans (h2.trans (le_of_eq h3))
  have hCfin : |h| * K ≤ ε := by
    have : |h| ≤ ε / (K + 1) := hh2
    have hKp : 0 < K + 1 := by linarith
    calc |h| * K ≤ (ε / (K + 1)) * K := by
          exact mul_le_mul_of_nonneg_right this hK_nonneg
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hKp]
          nlinarith [abs_nonneg h, hε]
  calc ‖∑' n : ℕ, c n * ((y + h) ^ n - y ^ n - h * ((n : ℝ) * y ^ (n - 1)))‖
      ≤ |h| ^ 2 * K := hbound
    _ = |h| * (|h| * K) := by ring
    _ ≤ |h| * ε := by exact mul_le_mul_of_nonneg_left hCfin (abs_nonneg h)
    _ = ε * ‖h‖ := by rw [Real.norm_eq_abs, mul_comm]

end CD005Envelope
