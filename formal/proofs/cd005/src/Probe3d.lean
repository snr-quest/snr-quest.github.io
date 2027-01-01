import Probe3c
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

lemma gCoef_recur {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ)) : ℝ) * gCoef (n + 1) = (n : ℝ) ^ 2 * gCoef n := by
  unfold gCoef
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  have hcb : ((n + 1 : ℕ) : ℝ) * ((Nat.choose (2 * (n + 1)) (n + 1)) : ℝ) =
      2 * (((2 * n + 1 : ℕ)) : ℝ) * ((Nat.choose (2 * n) n) : ℝ) := by
    have h := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have h' : (n + 1) * (2 * (n + 1)).choose (n + 1) =
        2 * (2 * n + 1) * (2 * n).choose n := by
      simpa [Nat.succ_eq_add_one, two_mul] using h
    exact_mod_cast h'
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h2pos : (0 : ℝ) < (((2 * n + 1 : ℕ)) : ℝ) := by positivity
  have hch2 : (0 : ℝ) < ((Nat.choose (2 * n) n) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
  have hcb' : ((Nat.choose (2 * (n + 1)) (n + 1)) : ℝ) =
      2 * (((2 * n + 1 : ℕ)) : ℝ) * ((Nat.choose (2 * n) n) : ℝ) /
        ((n + 1 : ℕ) : ℝ) := by
    field_simp [h1pos.ne']
    linarith [hcb]
  rw [hcb']
  have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hcast2 : (((2 * n + 1 : ℕ)) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2]
  field_simp [hnpos.ne', hch2.ne']
  ring

lemma gReal_hasDerivAt {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    HasDerivAt gReal (∑' n : ℕ, (n : ℝ) * gCoef n * y ^ (n - 1)) y := by
  have h := series_hasDerivAt_pos gCoef 6 (by norm_num) gCoef_nonneg
    (fun n => by
      have h1 := le_of_abs_le (gCoef_le (n := n))
      calc gCoef n ≤ 6 * (1 / 2 : ℝ) ^ n := h1
        _ ≤ 6 * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
            have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
            nlinarith [Nat.cast_nonneg (α := ℝ) n, hp]
    ) hy0 hy2
  change HasDerivAt (fun z => ∑' n : ℕ, gCoef n * z ^ n) _ y
  exact h

def gRealD (y : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) * gCoef n * y ^ (n - 1)

lemma gRealD_eq_shift {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) :
    gRealD y = ∑' k : ℕ, (((k : ℝ) + 1) * gCoef (k + 1)) * y ^ k := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) * gCoef n * y ^ (n - 1)) :=
    summable_gD_pos hy0 hy2
  have hshift : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * gCoef (k + 1) * y ^ (k + 1 - 1))
      (gRealD y - ∑ i ∈ Finset.range 1, (i : ℝ) * gCoef i * y ^ (i - 1)) := by
    unfold gRealD
    exact (hasSum_nat_add_iff' 1).mpr hsum.hasSum
  have hsum1 : ∑ i ∈ Finset.range 1, (i : ℝ) * gCoef i * y ^ (i - 1) = 0 := by simp
  rw [hsum1, sub_zero] at hshift
  rw [← hshift.tsum_eq]
  apply tsum_congr
  intro k
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

lemma gRealD_hasDerivAt {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    HasDerivAt gRealD
      (∑' k : ℕ, (k : ℝ) * (((k : ℝ) + 1) * gCoef (k + 1)) * y ^ (k - 1)) y := by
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
  have h := series_hasDerivAt_pos (fun k => ((k : ℝ) + 1) * gCoef (k + 1)) 6 (by norm_num) hc0 hc hy0 hy2
  have heq : gRealD =ᶠ[𝓝 y] fun z => ∑' k : ℕ, (((k : ℝ) + 1) * gCoef (k + 1)) * z ^ k := by
    filter_upwards [Ioo_mem_nhds hy0 hy2] with z hz
    exact gRealD_eq_shift hz.1 (by linarith [hz.2])
  exact h.congr_of_eventuallyEq heq

end CD005Envelope
