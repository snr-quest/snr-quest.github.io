import CoverSeries
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

def gCoef (n : ℕ) : ℝ :=
  if n = 0 then 0 else 2 ^ (n + 1) / ((n : ℝ) ^ 2 * (Nat.choose (2 * n) n : ℝ))

lemma gCoef_le {n : ℕ} : |gCoef n| ≤ 6 * (1 / 2 : ℝ) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [gCoef]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    unfold gCoef
    rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
    have hch : 0 < (Nat.choose (2 * n) n : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
    have hden : 0 < (n : ℝ) ^ 2 * (Nat.choose (2 * n) n : ℝ) := by positivity
    rw [abs_of_pos (div_pos (by positivity) hden)]
    have hfour : (4 : ℝ) ^ n ≤ (2 * n + 1 : ℝ) * (Nat.choose (2 * n) n : ℝ) := by
      have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
      have h2 : ((2 * n + 1) * Nat.centralBinom n : ℕ) = (2 * n + 1) * Nat.choose (2 * n) n := by
        rw [Nat.centralBinom_eq_two_mul_choose]
      have h3 : (4 : ℝ) ^ n ≤ ((2 * n + 1) * Nat.choose (2 * n) n : ℕ) := by
        exact_mod_cast (by rw [h2] at h; exact h : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n)
      push_cast at h3
      exact h3
    have hchle : (1 : ℝ) * (4 : ℝ) ^ n / (2 * n + 1 : ℝ) ≤ (Nat.choose (2 * n) n : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (2 * n + 1 : ℝ))]
      nlinarith [hfour]
    have hchpos' : (4 : ℝ) ^ n / (2 * n + 1 : ℝ) ≤ (Nat.choose (2 * n) n : ℝ) := by
      simpa using hchle
    -- g = 2^(n+1)/(n^2 * C) <= 2^(n+1)/(n^2 * (4^n/(2n+1))) = 2^(1-n)*(2n+1)/n^2
    have hstep1 : 2 ^ (n + 1) / ((n : ℝ) ^ 2 * (Nat.choose (2 * n) n : ℝ)) ≤
        2 ^ (n + 1) / ((n : ℝ) ^ 2 * ((4 : ℝ) ^ n / (2 * n + 1 : ℝ))) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hchpos' (by positivity)
    have hstep2 : 2 ^ (n + 1) / ((n : ℝ) ^ 2 * ((4 : ℝ) ^ n / (2 * n + 1 : ℝ))) =
        2 * (1 / 2 : ℝ) ^ n * (2 * n + 1) / (n : ℝ) ^ 2 := by
      have h4n : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf
      have h2n : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      rw [h4n, h2n]
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      have h2np : (2:ℝ)^n ≠ 0 := by positivity
      have hden : (2 * (n:ℝ) + 1) ≠ 0 := by positivity
      have hhalf : ((1 / 2 : ℝ) ^ n) * (2:ℝ)^n = 1 := by
        rw [← mul_pow]; norm_num
      field_simp [hn', h2np, hden]
      rw [mul_comm, hhalf]
    refine hstep1.trans ?_
    rw [hstep2]
    -- need 2*(1/2)^n*(2n+1)/n^2 <= 6*(1/2)^n  <=> 2*(2n+1) <= 6*n^2
    have hhalf : 0 < (1 / 2 : ℝ) ^ n := by positivity
    have hkey : 2 * (2 * (n : ℝ) + 1) ≤ 6 * (n : ℝ) ^ 2 := by
      nlinarith [hnpos, (show (1:ℝ) ≤ n by exact_mod_cast hnpos)]
    have := mul_le_mul_of_nonneg_right hkey hhalf.le
    field_simp at this ⊢
    nlinarith

def gC (n : ℕ) : ℂ := (gCoef n : ℂ)

def gSer : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ gC

lemma gSer_radius_ge : (2 : ℝ≥0) ≤ gSer.radius := by
  apply gSer.le_radius_of_bound 6
  intro n
  rw [show gSer n = (FormalMultilinearSeries.ofScalars ℂ gC) n from rfl]
  rw [FormalMultilinearSeries.ofScalars_norm]
  change ‖gC n‖ * ((2 : ℝ≥0) : ℝ) ^ n ≤ 6
  have hnorm : ‖gC n‖ = |gCoef n| := by
    simp [gC, Complex.norm_real]
  rw [hnorm, NNReal.coe_ofNat]
  have h1 := gCoef_le (n := n)
  calc |gCoef n| * (2 : ℝ) ^ n
      ≤ (6 * (1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 6 := by
        rw [mul_assoc, ← mul_pow]
        norm_num

def gfun (z : ℂ) : ℂ := gSer.sum z

lemma gfun_hasFPS : HasFPowerSeriesOnBall gfun gSer 0 ((2 : ℝ≥0) : ℝ≥0∞) := by
  have hge : ((2 : ℝ≥0) : ℝ≥0∞) ≤ gSer.radius := gSer_radius_ge
  have hpos : (0 : ℝ≥0∞) < gSer.radius := lt_of_lt_of_le (by norm_num) hge
  have h := FormalMultilinearSeries.hasFPowerSeriesOnBall gSer hpos
  refine h.mono (r' := ((2 : ℝ≥0) : ℝ≥0∞)) (by norm_num) hge

lemma gfun_analyticOn : AnalyticOnNhd ℂ gfun (Metric.eball 0 ((2 : ℝ≥0) : ℝ≥0∞)) :=
  gfun_hasFPS.analyticOnNhd

lemma gfun_apply {z : ℂ} (hz : ‖z‖ < 2) :
    gfun z = ∑' n : ℕ, gC n * z ^ n := by
  have hmem : z ∈ Metric.eball (0 : ℂ) ((2 : ℝ≥0) : ℝ≥0∞) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    exact_mod_cast hz
  have hs := gfun_hasFPS.hasSum hmem
  have hfun : (fun n : ℕ => gSer n (fun _ : Fin n => z)) =
      (fun n : ℕ => gC n * z ^ n) := by
    ext n
    rw [show gSer n = (FormalMultilinearSeries.ofScalars ℂ gC) n from rfl]
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp [smul_eq_mul]
  have hsum : HasSum (fun n : ℕ => gC n * z ^ n) (gfun z) := by
    rw [zero_add, hfun] at hs
    exact hs
  exact hsum.tsum_eq.symm

lemma gfun_norm_le {z : ℂ} (hz : ‖z‖ ≤ 7 / 5) : ‖gfun z‖ ≤ 20 := by
  have hz3 : ‖z‖ < 2 := by linarith
  rw [gfun_apply hz3]
  have hr : ‖z‖ / 2 < 1 := by nlinarith [norm_nonneg z]
  have hgeom : Summable (fun n : ℕ => 6 * (‖z‖ / 2) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left 6
  have hbound : ∀ n : ℕ, ‖gC n * z ^ n‖ ≤ 6 * (‖z‖ / 2) ^ n := by
    intro n
    rw [norm_mul, norm_pow]
    have hnorm : ‖gC n‖ = |gCoef n| := by simp [gC, Complex.norm_real]
    rw [hnorm]
    calc |gCoef n| * ‖z‖ ^ n ≤ 6 * (1 / 2 : ℝ) ^ n * ‖z‖ ^ n := by
          exact mul_le_mul_of_nonneg_right gCoef_le (pow_nonneg (norm_nonneg _) n)
      _ = 6 * (‖z‖ / 2) ^ n := by rw [mul_assoc, ← mul_pow]; ring_nf
  have hs : Summable (fun n : ℕ => ‖gC n * z ^ n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hgeom
  calc ‖∑' n, gC n * z ^ n‖ ≤ ∑' n, ‖gC n * z ^ n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, 6 * (‖z‖ / 2) ^ n := hs.tsum_le_tsum hbound hgeom
    _ = 6 * (1 / (1 - ‖z‖ / 2)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
        ring
    _ ≤ 20 := by
        have hden : (3 / 10 : ℝ) ≤ 1 - ‖z‖ / 2 := by linarith
        have hinv : 1 / (1 - ‖z‖ / 2) ≤ 1 / (3 / 10 : ℝ) := by
          apply one_div_le_one_div_of_le (by norm_num) hden
        nlinarith [hinv]

end CD005Envelope

#print axioms CD005Envelope.gCoef_le
#print axioms CD005Envelope.gfun_analyticOn
#print axioms CD005Envelope.gfun_norm_le
