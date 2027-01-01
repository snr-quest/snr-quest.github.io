import Probe8
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

/-!
# Sharper coefficient decay and the radius-2 disk bound

The central binomial coefficient satisfies
`choose (2 n) n >= 4^n / (2 sqrt n)`, hence
`gCoef n <= 4 / (n * sqrt n * 2^n)`.
Together with the telescoping bound `sum 1/(n sqrt n) <= 3`, this gives
`‖gfun z‖ <= 12` on the whole open disk `‖z‖ < 2` (not only `‖z‖ ≤ 7/5`).
-/

lemma step_sqrt {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤
      (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hl : 0 ≤ 2 * (n : ℝ) * Real.sqrt ((n : ℝ) + 1) := by positivity
  have hr : 0 ≤ (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ) := by positivity
  rw [← Real.sqrt_sq hl, ← Real.sqrt_sq hr]
  apply Real.sqrt_le_sqrt
  have hL : (2 * (n : ℝ) * Real.sqrt ((n : ℝ) + 1)) ^ 2 =
      4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hR : ((2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ)) ^ 2 =
      (2 * (n : ℝ) + 1) ^ 2 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hn0]
  rw [hL, hR]
  have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

lemma gCoef_step_algebra {K s t : ℝ} {k : ℕ} (hK : 0 < K)
    (hs : s ^ 2 = K) (ht : t ^ 2 = K + 1)
    (hsn : 0 ≤ s) (htn : 0 ≤ t)
    (hst : 2 * K * t ≤ (2 * K + 1) * s) :
    K ^ 2 / ((K + 1) * (2 * K + 1)) *
        (4 / (K * s * (2 : ℝ) ^ k)) ≤
      4 / ((K + 1) * t * (2 : ℝ) ^ (k + 1)) := by
  have hK0 : K ≠ 0 := hK.ne'
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; nlinarith
  have ht0 : t ≠ 0 := by
    intro h; rw [h] at ht; nlinarith
  have hspos : 0 < s := lt_of_le_of_ne hsn (Ne.symm hs0)
  have htpos : 0 < t := lt_of_le_of_ne htn (Ne.symm ht0)
  have hK1 : K + 1 ≠ 0 := (by positivity : (0 : ℝ) < K + 1).ne'
  have h2K1 : 2 * K + 1 ≠ 0 := (by positivity : (0 : ℝ) < 2 * K + 1).ne'
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
  rw [hpow]
  have hL : K ^ 2 / ((K + 1) * (2 * K + 1)) *
      (4 / (K * s * (2 : ℝ) ^ k)) =
      4 * K / ((K + 1) * (2 * K + 1) * s * (2 : ℝ) ^ k) := by
    field_simp [hK0, hs0, hK1, h2K1, h2k]
  have hR : 4 / ((K + 1) * t * (2 * (2 : ℝ) ^ k)) =
      2 / ((K + 1) * t * (2 : ℝ) ^ k) := by
    field_simp [hK1, ht0, h2k]
    ring
  rw [hL, hR]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 2 * K * t * ((K + 1) * (2 : ℝ) ^ k) ≤
      (2 * K + 1) * s * ((K + 1) * (2 : ℝ) ^ k) :=
    mul_le_mul_of_nonneg_right hst (by positivity)
  nlinarith [h2]

lemma gCoef_le_sqrt {n : ℕ} (hn : 1 ≤ n) :
    gCoef n ≤ 4 / ((n : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ) ^ n) := by
  match n with
  | 0 => omega
  | 1 =>
      unfold gCoef
      norm_num [Nat.choose]
  | m + 2 =>
      have hk : 1 ≤ m + 1 := by omega
      have ih := gCoef_le_sqrt (n := m + 1) hk
      set k : ℕ := m + 1 with hkdef
      have hk1 : 1 ≤ k := hk
      have hrecur := gCoef_recur (n := k) hk1
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hdenpos : (0 : ℝ) < (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by positivity
      have hcast1 : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hcast2 : (((2 * k + 1 : ℕ)) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      have hgk : gCoef (k + 1) =
          (k : ℝ) ^ 2 * gCoef k / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
        rw [← hcast1, ← hcast2]
        field_simp [hdenpos.ne']
        linarith [hrecur]
      have hgk' : gCoef (k + 1) ≤
          (k : ℝ) ^ 2 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) *
            (4 / ((k : ℝ) * Real.sqrt (k : ℝ) * (2 : ℝ) ^ k)) := by
        rw [hgk, div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hdenpos.le
        exact mul_le_mul_of_nonneg_left ih (by positivity)
      have hsq := step_sqrt hk1
      have hstep := gCoef_step_algebra (k := k) hkpos
        (Real.sq_sqrt hkpos.le) (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hsq
      have hcast3 : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast3]
      exact hgk'.trans hstep

lemma inv_n_sqrt_le_telescope {m : ℕ} :
    (1 : ℝ) / (((m + 2 : ℕ)) * Real.sqrt (((m + 2 : ℕ)) : ℝ)) ≤
      2 * ((Real.sqrt (((m + 1 : ℕ)) : ℝ))⁻¹ - (Real.sqrt (((m + 2 : ℕ)) : ℝ))⁻¹) := by
  set a : ℝ := Real.sqrt (((m + 1 : ℕ)) : ℝ) with ha
  set b : ℝ := Real.sqrt (((m + 2 : ℕ)) : ℝ) with hb
  have ha2 : a ^ 2 = (m : ℝ) + 1 := by
    rw [ha, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hb2 : b ^ 2 = (m : ℝ) + 2 := by
    rw [hb, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hapos : 0 < a := by
    rw [ha]; apply Real.sqrt_pos.mpr; positivity
  have hbpos : 0 < b := by
    rw [hb]; apply Real.sqrt_pos.mpr; positivity
  have hba : b - a = 1 / (b + a) := by
    have hprod : (b - a) * (b + a) = 1 := by nlinarith [ha2, hb2]
    have hsum : 0 < b + a := by positivity
    field_simp [hsum.ne']
    linarith [hprod]
  have hab_le : a * b ≤ (m : ℝ) + 2 := by
    have hsq : (a * b) ^ 2 ≤ ((m : ℝ) + 2) ^ 2 := by
      rw [mul_pow, ha2, hb2]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hab0 : 0 ≤ a * b := by positivity
    nlinarith
  have hkey : a * (b + a) ≤ 2 * ((m : ℝ) + 2) := by
    have : a * (b + a) = a * b + a ^ 2 := by ring
    rw [this, ha2]
    linarith [hab_le]
  have hcast1 : (((m + 2 : ℕ)) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  rw [hcast1]
  have hbne : b ≠ 0 := hbpos.ne'
  have hane : a ≠ 0 := hapos.ne'
  have hdiff : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp [hane, hbne]
  rw [hdiff, hba]
  have hsum : 0 < b + a := by positivity
  have hamb : 0 < a * b := mul_pos hapos hbpos
  have hsimp : 2 * (1 / (b + a) / (a * b)) = 2 / ((b + a) * a * b) := by
    field_simp [hane, hbne, hsum.ne']
  rw [hsimp]
  change (1 : ℝ) / (((m : ℝ) + 2) * b) ≤ 2 / ((b + a) * a * b)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul : a * (b + a) * b ≤ 2 * ((m : ℝ) + 2) * b :=
    mul_le_mul_of_nonneg_right hkey hbpos.le
  have hfin : (1 : ℝ) * ((b + a) * a * b) ≤ 2 * (((m : ℝ) + 2) * b) := by
    calc (1 : ℝ) * ((b + a) * a * b) = a * (b + a) * b := by ring
      _ ≤ 2 * ((m : ℝ) + 2) * b := hmul
      _ = 2 * (((m : ℝ) + 2) * b) := by ring
  exact hfin

lemma sum_range_inv_n_sqrt_le_two_add (M : ℕ) :
    ∑ i ∈ Finset.range (M + 2), (1 : ℝ) / ((i : ℝ) * Real.sqrt (i : ℝ)) ≤
      3 - 2 / Real.sqrt (((M + 1 : ℕ)) : ℝ) := by
  induction M with
  | zero =>
      rw [show (0 : ℕ) + 2 = 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
  | succ M ih =>
      rw [show M + 1 + 2 = (M + 2) + 1 by omega, Finset.sum_range_succ]
      have hterm := inv_n_sqrt_le_telescope (m := M)
      have hcast : (((M + 1 + 1 : ℕ)) : ℝ) = (((M + 2 : ℕ)) : ℝ) := by push_cast; ring
      have hM1 : (0 : ℝ) < Real.sqrt (((M + 1 : ℕ)) : ℝ) := by positivity
      have hM2 : (0 : ℝ) < Real.sqrt (((M + 1 + 1 : ℕ)) : ℝ) := by positivity
      have hterm'' : (1 : ℝ) / (((M + 1 + 1 : ℕ)) * Real.sqrt (((M + 1 + 1 : ℕ)) : ℝ)) ≤
          2 * ((Real.sqrt (((M + 1 : ℕ)) : ℝ))⁻¹ -
            (Real.sqrt (((M + 1 + 1 : ℕ)) : ℝ))⁻¹) := by
        rw [hcast]
        exact hterm
      calc ∑ i ∈ Finset.range (M + 2),
              (1 : ℝ) / ((i : ℝ) * Real.sqrt (i : ℝ)) +
              (1 : ℝ) / (((M + 1 + 1 : ℕ)) * Real.sqrt (((M + 1 + 1 : ℕ)) : ℝ))
          ≤ (3 - 2 / Real.sqrt (((M + 1 : ℕ)) : ℝ)) +
              2 * ((Real.sqrt (((M + 1 : ℕ)) : ℝ))⁻¹ -
                (Real.sqrt (((M + 1 + 1 : ℕ)) : ℝ))⁻¹) := by
            apply add_le_add ih ?_
            exact hterm''
        _ = 3 - 2 / Real.sqrt (((M + 1 + 1 : ℕ)) : ℝ) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            have h1 : Real.sqrt (((M + 1 : ℕ)) : ℝ) ≠ 0 := hM1.ne'
            have h2 : Real.sqrt (((M + 1 + 1 : ℕ)) : ℝ) ≠ 0 := hM2.ne'
            field_simp [h1, h2]
            ring

lemma sum_range_inv_n_sqrt_le (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) * Real.sqrt (i : ℝ)) ≤ 3 := by
  match N with
  | 0 => norm_num
  | 1 => norm_num
  | M + 2 =>
      have hM := sum_range_inv_n_sqrt_le_two_add M
      have hb : 0 ≤ 2 / Real.sqrt (((M + 1 : ℕ)) : ℝ) := by positivity
      linarith

lemma summable_inv_n_sqrt :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
  apply summable_of_sum_range_le (c := 3)
  · intro n
    by_cases h : n = 0
    · simp [h]
    · have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      positivity
  · intro n
    exact sum_range_inv_n_sqrt_le n

lemma tsum_inv_n_sqrt_le :
    (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) ≤ 3 := by
  apply Real.tsum_le_of_sum_range_le (c := 3)
  · intro n
    by_cases h : n = 0
    · simp [h]
    · have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      positivity
  · intro n
    exact sum_range_inv_n_sqrt_le n

lemma gfun_norm_le_lt_two {z : ℂ} (hz : ‖z‖ < 2) : ‖gfun z‖ ≤ 12 := by
  rw [gfun_apply hz]
  have hq0 : (0 : ℝ) ≤ ‖z‖ / 2 := by positivity
  have hq1 : ‖z‖ / 2 < 1 := by linarith [norm_nonneg z]
  have hfN : ∀ n : ℕ, 0 ≤ (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    intro n
    by_cases h : n = 0
    · simp [h]
    · have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      positivity
  have hbound : ∀ n : ℕ, ‖gC n * z ^ n‖ ≤
      4 * ((1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) * (‖z‖ / 2) ^ n) := by
    intro n
    rw [norm_mul, norm_pow]
    have hnorm : ‖gC n‖ = |gCoef n| := by simp [gC, Complex.norm_real]
    rw [hnorm]
    by_cases h0 : n = 0
    · subst n
      simp [gCoef]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
      have hge := gCoef_le_sqrt hn
      have hg0 : 0 ≤ gCoef n := gCoef_nonneg n
      have habs : |gCoef n| = gCoef n := abs_of_nonneg hg0
      rw [habs]
      calc gCoef n * ‖z‖ ^ n
          ≤ (4 / ((n : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ) ^ n)) * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right hge (pow_nonneg (norm_nonneg _) n)
        _ = 4 * ((1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) * (‖z‖ / 2) ^ n) := by
            have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast h0
            have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
            have hpow : (2 : ℝ) ^ n * (‖z‖ / 2) ^ n = ‖z‖ ^ n := by
              rw [← mul_pow]; ring_nf
            field_simp [h2n, hn0, hsn]
            rw [hpow]
  have hqsum : Summable (fun n : ℕ =>
      (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) * (‖z‖ / 2) ^ n) := by
    apply Summable.of_nonneg_of_le
    · intro n
      have hf := hfN n
      positivity
    · intro n
      have hf := hfN n
      have hpow : (‖z‖ / 2) ^ n ≤ 1 := pow_le_one₀ hq0 hq1.le
      calc (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) * (‖z‖ / 2) ^ n
          ≤ (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hpow hf
        _ = (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := mul_one _
    · exact summable_inv_n_sqrt
  have hMsum : Summable (fun n : ℕ =>
      4 * ((1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) * (‖z‖ / 2) ^ n)) :=
    hqsum.mul_left 4
  have hterm_sum : Summable (fun n : ℕ => ‖gC n * z ^ n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hMsum
  calc ‖∑' n : ℕ, gC n * z ^ n‖
      ≤ ∑' n : ℕ, ‖gC n * z ^ n‖ := norm_tsum_le_tsum_norm hterm_sum
    _ ≤ ∑' n : ℕ, 4 * ((1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) * (‖z‖ / 2) ^ n) :=
        hterm_sum.tsum_le_tsum hbound hMsum
    _ = 4 * ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) * (‖z‖ / 2) ^ n) := by
        rw [tsum_mul_left]
    _ ≤ 4 * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply hqsum.tsum_le_tsum _ summable_inv_n_sqrt
        intro n
        have hf := hfN n
        have hpow : (‖z‖ / 2) ^ n ≤ 1 := pow_le_one₀ hq0 hq1.le
        calc (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) * (‖z‖ / 2) ^ n
            ≤ (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hpow hf
          _ = (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := mul_one _
    _ ≤ 4 * 3 := by
        apply mul_le_mul_of_nonneg_left tsum_inv_n_sqrt_le (by norm_num)
    _ = 12 := by norm_num

lemma HfunC_analyticAt_two {y : ℂ} (hy : ‖y‖ < 2) : AnalyticAt ℂ HfunC y := by
  have hgan : AnalyticAt ℂ gfun y := gfun_analyticAt_of_lt hy
  have hle : ‖gfun y‖ ≤ 20 := le_trans (gfun_norm_le_lt_two hy) (by norm_num)
  have hF : AnalyticAt ℂ Ffun (gfun y) := Ffun_analyticAt hle
  exact hF.comp hgan

lemma HfunC_norm_le_two {y : ℂ} (hy : ‖y‖ < 2) : ‖HfunC y‖ ≤ 77000 := by
  unfold HfunC
  exact Ffun_norm_le (le_trans (gfun_norm_le_lt_two hy) (by norm_num))

lemma HfunC_diffContOnCl_ball (r : ℝ) (hr2 : r < 2) :
    DiffContOnCl ℂ HfunC (Metric.ball (0 : ℂ) r) := by
  constructor
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (HfunC_analyticAt_two (lt_of_lt_of_le hz hr2.le)).differentiableAt.differentiableWithinAt
  · intro z hz
    have hsub : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.closedBall (0 : ℂ) r :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have hz' := hsub hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz'
    exact (HfunC_analyticAt_two (lt_of_le_of_lt hz' hr2)).continuousAt.continuousWithinAt

lemma cauchy_iteratedDeriv_bound_at (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2) (n : ℕ) :
    ‖iteratedDeriv n HfunC 0‖ ≤ (n.factorial : ℝ) * 77000 / r ^ n := by
  have hRne : r ≠ 0 := hr0.ne'
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖HfunC z‖ ≤ 77000 := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact HfunC_norm_le_two (lt_of_eq_of_lt hz hr2)
  have hp2 : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖(1 / (z - 0) ^ (n + 1)) • HfunC z‖ ≤ 77000 / r ^ (n + 1) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hCz := hC z (by rw [Metric.mem_sphere, dist_zero_right]; exact hz)
    rw [sub_zero, norm_smul, norm_div, norm_one, norm_pow, hz]
    calc 1 / r ^ (n + 1) * ‖HfunC z‖
        ≤ 1 / r ^ (n + 1) * 77000 := by
            apply mul_le_mul_of_nonneg_left hCz (by positivity)
      _ = 77000 / r ^ (n + 1) := by ring
  have hci := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul
    hr0 n (HfunC_diffContOnCl_ball r hr2)
  have hnz : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hpiz : (2 * π * I : ℂ) ≠ 0 := by
    have h1 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [Complex.ext_iff, h1]
  have hscalar : (n.factorial : ℂ) * (2 * π * I)⁻¹ *
      ((2 * π * I) / (n.factorial : ℂ)) = 1 := by
    field_simp [hnz, hpiz]
  have hq : iteratedDeriv n HfunC 0 =
      (n.factorial : ℂ) • (2 * π * I)⁻¹ •
        ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • HfunC z := by
    rw [hci, smul_smul, smul_smul, hscalar, one_smul]
  have hbound := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z : ℂ => (1 / (z - 0) ^ (n + 1)) • HfunC z)
    (c := 0) (R := r) (C := 77000 / r ^ (n + 1)) hr0.le hp2
  have hstep : ‖iteratedDeriv n HfunC 0‖ ≤
      (n.factorial : ℝ) * (r * (77000 / r ^ (n + 1))) := by
    rw [hq]
    calc ‖(n.factorial : ℂ) • ((2 * π * I)⁻¹ •
          ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • HfunC z)‖
        = ‖(n.factorial : ℂ)‖ * ‖(2 * π * I)⁻¹ •
            ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • HfunC z‖ :=
            norm_smul _ _
      _ = (n.factorial : ℝ) * ‖(2 * π * I)⁻¹ •
            ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • HfunC z‖ := by
            have hfacnorm : ‖(n.factorial : ℂ)‖ = (n.factorial : ℝ) := by simp
            rw [hfacnorm]
      _ ≤ (n.factorial : ℝ) * (r * (77000 / r ^ (n + 1))) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
  refine hstep.trans_eq ?_
  field_simp [hRne]
  ring

lemma cauchy_iteratedDeriv_bound_two (n : ℕ) :
    ‖iteratedDeriv n HfunC 0‖ ≤ (n.factorial : ℝ) * 77000 / 2 ^ n := by
  have hcont : ContinuousAt (fun r : ℝ => (n.factorial : ℝ) * 77000 / r ^ n) 2 := by
    apply ContinuousAt.div continuousAt_const (continuousAt_id.pow n)
    show ((fun r : ℝ => r ^ n) 2) ≠ 0
    exact pow_ne_zero n (by norm_num)
  have ht : Tendsto (fun r : ℝ => (n.factorial : ℝ) * 77000 / r ^ n)
      (𝓝[<] (2 : ℝ)) (𝓝 ((n.factorial : ℝ) * 77000 / 2 ^ n)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[<] (2 : ℝ),
      ‖iteratedDeriv n HfunC 0‖ ≤ (n.factorial : ℝ) * 77000 / r ^ n := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 2)] with r hr
    exact cauchy_iteratedDeriv_bound_at r hr.1 hr.2 n
  exact ge_of_tendsto ht hev

lemma hTaylor_norm_le_two (k : ℕ) : ‖hTaylor k‖ ≤ 77000 / (2 : ℝ) ^ k := by
  unfold hTaylor
  rw [norm_mul, norm_inv]
  have hfac : ‖(Nat.factorial k : ℂ)‖ = (Nat.factorial k : ℝ) := by simp
  rw [hfac]
  have hlc := cauchy_iteratedDeriv_bound_two k
  calc (Nat.factorial k : ℝ)⁻¹ * ‖iteratedDeriv k HfunC 0‖
      ≤ (Nat.factorial k : ℝ)⁻¹ * ((Nat.factorial k : ℝ) * 77000 / 2 ^ k) := by
        apply mul_le_mul_of_nonneg_left hlc (by positivity)
    _ = 77000 / (2 : ℝ) ^ k := by
        have hpos : (Nat.factorial k : ℝ) ≠ 0 := by positivity
        field_simp [hpos]

end CD005Envelope
