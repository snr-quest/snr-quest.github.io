import Probe3
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

lemma pow_diff_bound {y h : ℝ} (hy0 : 0 < y) (hh : |h| ≤ y / 2) (N : ℕ) :
    |(y + h) ^ N - y ^ N - h * ((N : ℝ) * y ^ (N - 1))| ≤
      |h| ^ 2 * (4 / y ^ 2) * (3 * y / 2) ^ N := by
  rcases N with _ | _ | n
  · simp
    positivity
  · simp
    positivity
  · -- N = n + 2
    have hbin' : (y + h) ^ (n + 2) =
        ∑ m ∈ Finset.range (n + 3), h ^ m * y ^ (n + 2 - m) *
          (Nat.choose (n + 2) m : ℝ) := by
      rw [add_comm y h, add_pow]
    have hsplit : ∑ m ∈ Finset.range (n + 3), h ^ m * y ^ (n + 2 - m) *
          (Nat.choose (n + 2) m : ℝ) =
        (∑ k ∈ Finset.range (n + 1), h ^ (k + 2) * y ^ (n + 2 - (k + 2)) *
            (Nat.choose (n + 2) (k + 2) : ℝ)) +
          y ^ (n + 2) + h * ((n + 2 : ℕ) : ℝ) * y ^ (n + 1) := by
      have hsum := Finset.sum_range_add (fun m : ℕ => h ^ m * y ^ (n + 2 - m) *
        (Nat.choose (n + 2) m : ℝ)) 2 (n + 1)
      -- range(2+(n+1)) = range(n+3)
      have h2 : (2 + (n + 1)) = n + 3 := by omega
      rw [h2] at hsum
      rw [hsum]
      have hfirst : ∑ m ∈ Finset.range 2, h ^ m * y ^ (n + 2 - m) *
          (Nat.choose (n + 2) m : ℝ) = y ^ (n + 2) + h * ((n + 2 : ℕ) : ℝ) * y ^ (n + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp [Nat.choose]
        ring
      rw [hfirst]
      ring
    have hrem : (y + h) ^ (n + 2) - y ^ (n + 2) - h * (((n + 2 : ℕ) : ℝ) * y ^ (n + 2 - 1)) =
        ∑ k ∈ Finset.range (n + 1), h ^ (k + 2) * y ^ (n + 2 - (k + 2)) *
          (Nat.choose (n + 2) (k + 2) : ℝ) := by
      rw [hbin', hsplit]
      have hpow : y ^ (n + 2 - 1) = y ^ (n + 1) := by rw [show n + 2 - 1 = n + 1 by omega]
      rw [hpow]
      ring
    rw [hrem]
    have hy2 : 0 < y ^ 2 := by positivity
    have hterm : ∀ k : ℕ,
        |h ^ (k + 2) * y ^ (n + 2 - (k + 2)) * (Nat.choose (n + 2) (k + 2) : ℝ)| ≤
          |h| ^ 2 * ((4 / y ^ 2) * (y ^ (n + 2 - (k + 2)) * (y / 2) ^ (k + 2) *
            (Nat.choose (n + 2) (k + 2) : ℝ))) := by
      intro k
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      rw [show |y| = y from abs_of_nonneg hy0.le]
      rw [show |((Nat.choose (n + 2) (k + 2) : ℕ) : ℝ)| =
        ((Nat.choose (n + 2) (k + 2) : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
      have hk : |h| ^ (k + 2) = |h| ^ 2 * |h| ^ k := by rw [pow_add]; ring
      rw [hk]
      have hhk : |h| ^ k ≤ (y / 2) ^ k := pow_le_pow_left₀ (abs_nonneg h) hh k
      have hfac : 0 ≤ |h| ^ 2 * y ^ (n + 2 - (k + 2)) * (Nat.choose (n + 2) (k + 2) : ℝ) := by
        positivity
      calc |h| ^ 2 * |h| ^ k * y ^ (n + 2 - (k + 2)) * (Nat.choose (n + 2) (k + 2) : ℝ)
          ≤ |h| ^ 2 * (y / 2) ^ k * y ^ (n + 2 - (k + 2)) * (Nat.choose (n + 2) (k + 2) : ℝ) := by
            gcongr
        _ = |h| ^ 2 * ((4 / y ^ 2) * (y ^ (n + 2 - (k + 2)) * (y / 2) ^ (k + 2) *
              (Nat.choose (n + 2) (k + 2) : ℝ))) := by
            have hy' : y ≠ 0 := hy0.ne'
            have hpow2 : (y / 2) ^ (k + 2) = (y / 2) ^ k * (y ^ 2 / 4) := by
              rw [pow_add]; ring
            rw [hpow2]
            field_simp [hy']
    have hsum_le : |∑ k ∈ Finset.range (n + 1),
        h ^ (k + 2) * y ^ (n + 2 - (k + 2)) * (Nat.choose (n + 2) (k + 2) : ℝ)| ≤
        ∑ k ∈ Finset.range (n + 1),
          |h ^ (k + 2) * y ^ (n + 2 - (k + 2)) * (Nat.choose (n + 2) (k + 2) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    refine hsum_le.trans ?_
    have hsum_le2 : ∑ k ∈ Finset.range (n + 1),
          |h ^ (k + 2) * y ^ (n + 2 - (k + 2)) * (Nat.choose (n + 2) (k + 2) : ℝ)| ≤
        |h| ^ 2 * ((4 / y ^ 2) * ∑ k ∈ Finset.range (n + 1),
          y ^ (n + 2 - (k + 2)) * (y / 2) ^ (k + 2) * (Nat.choose (n + 2) (k + 2) : ℝ)) := by
      calc ∑ k ∈ Finset.range (n + 1),
            |h ^ (k + 2) * y ^ (n + 2 - (k + 2)) * (Nat.choose (n + 2) (k + 2) : ℝ)|
          ≤ ∑ k ∈ Finset.range (n + 1),
            |h| ^ 2 * ((4 / y ^ 2) * (y ^ (n + 2 - (k + 2)) * (y / 2) ^ (k + 2) *
              (Nat.choose (n + 2) (k + 2) : ℝ))) := Finset.sum_le_sum (fun k _ => hterm k)
        _ = |h| ^ 2 * ((4 / y ^ 2) * ∑ k ∈ Finset.range (n + 1),
            y ^ (n + 2 - (k + 2)) * (y / 2) ^ (k + 2) * (Nat.choose (n + 2) (k + 2) : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
    refine hsum_le2.trans ?_
    -- extend sum k+2 over full range
    have hfull : ∑ k ∈ Finset.range (n + 1),
        y ^ (n + 2 - (k + 2)) * (y / 2) ^ (k + 2) * (Nat.choose (n + 2) (k + 2) : ℝ) ≤
        ∑ j ∈ Finset.range (n + 3),
          y ^ (n + 2 - j) * (y / 2) ^ j * (Nat.choose (n + 2) j : ℝ) := by
      have hsplit : ∑ j ∈ Finset.range (n + 3),
          y ^ (n + 2 - j) * (y / 2) ^ j * (Nat.choose (n + 2) j : ℝ) =
          (∑ k ∈ Finset.range (n + 1),
            y ^ (n + 2 - (k + 2)) * (y / 2) ^ (k + 2) * (Nat.choose (n + 2) (k + 2) : ℝ)) +
          (∑ j ∈ Finset.range 2, y ^ (n + 2 - j) * (y / 2) ^ j * (Nat.choose (n + 2) j : ℝ)) := by
        have hsum := Finset.sum_range_add (fun j : ℕ => y ^ (n + 2 - j) * (y / 2) ^ j *
          (Nat.choose (n + 2) j : ℝ)) 2 (n + 1)
        have h2 : (2 + (n + 1)) = n + 3 := by omega
        rw [h2] at hsum
        rw [hsum]
        ring
      have hlast_nonneg : 0 ≤ ∑ j ∈ Finset.range 2,
          y ^ (n + 2 - j) * (y / 2) ^ j * (Nat.choose (n + 2) j : ℝ) := by
        apply Finset.sum_nonneg; intro j hj; positivity
      rw [hsplit]
      linarith
    have hinner : (4 / y ^ 2) * (∑ k ∈ Finset.range (n + 1),
        y ^ (n + 2 - (k + 2)) * (y / 2) ^ (k + 2) * (Nat.choose (n + 2) (k + 2) : ℝ)) ≤
        (4 / y ^ 2) * (3 * y / 2) ^ (n + 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine hfull.trans ?_
      have hfull_eq : ∑ j ∈ Finset.range (n + 3),
            y ^ (n + 2 - j) * (y / 2) ^ j * (Nat.choose (n + 2) j : ℝ) =
          (3 * y / 2) ^ (n + 2) := by
        have h := add_pow (y / 2) y (n + 2)
        rw [show y / 2 + y = 3 * y / 2 by ring] at h
        have hrange : n + 2 + 1 = n + 3 := by omega
        rw [hrange] at h
        rw [h]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hfull_eq]
    calc |h| ^ 2 * ((4 / y ^ 2) * (∑ k ∈ Finset.range (n + 1),
          y ^ (n + 2 - (k + 2)) * (y / 2) ^ (k + 2) * (Nat.choose (n + 2) (k + 2) : ℝ)))
        ≤ |h| ^ 2 * ((4 / y ^ 2) * (3 * y / 2) ^ (n + 2)) := by
          exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = |h| ^ 2 * (4 / y ^ 2) * (3 * y / 2) ^ (n + 2) := by ring

end CD005Envelope
