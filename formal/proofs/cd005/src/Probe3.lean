import Probe2
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

def gReal (y : ℝ) : ℝ := ∑' n : ℕ, gCoef n * y ^ n

lemma gCoef_nonneg (n : ℕ) : 0 ≤ gCoef n := by
  unfold gCoef
  split_ifs with h
  · norm_num
  · positivity

lemma summable_n_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
  have h := summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (r := r) (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => ‖(n : ℝ) ^ 1 * r ^ n‖)
    (g := fun n : ℕ => (n : ℝ) * r ^ n) ?_ ?_ h
  · intro n; positivity
  · intro n
    rw [Real.norm_eq_abs, pow_one, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 n))]

lemma summable_n_sq_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) := by
  have h := summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
    (r := r) (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => ‖(n : ℝ) ^ 2 * r ^ n‖)
    (g := fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) ?_ ?_ h
  · intro n; positivity
  · intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 2) (pow_nonneg hr0 n))]

lemma summable_succ_sq_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ n) := by
  have h1 := summable_n_sq_mul_geom hr0 hr1
  have h2 := (summable_n_mul_geom hr0 hr1).mul_left 2
  have h3 := (summable_geometric_of_lt_one hr0 hr1).mul_left 1
  have h := (h1.add h2).add h3
  convert h using 1
  ext n
  ring

lemma summable_gTerm_pos {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z < 2) :
    Summable (fun n : ℕ => gCoef n * z ^ n) := by
  have hr : z / 2 < 1 := by linarith
  have hgeom : Summable (fun n : ℕ => 6 * (z / 2) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left 6
  apply Summable.of_norm_bounded hgeom
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gCoef_nonneg n) (pow_nonneg hz0 n))]
  calc gCoef n * z ^ n ≤ (6 * (1 / 2 : ℝ) ^ n) * z ^ n :=
        mul_le_mul_of_nonneg_right (le_of_abs_le (gCoef_le (n := n))) (pow_nonneg hz0 n)
    _ = 6 * (z / 2) ^ n := by rw [mul_assoc, ← mul_pow]; ring_nf

lemma summable_gD_pos {z : ℝ} (hz0 : 0 < z) (hz2 : z < 2) :
    Summable (fun n : ℕ => (n : ℝ) * gCoef n * z ^ (n - 1)) := by
  have hr : (0:ℝ) ≤ z / 2 := by positivity
  have hr1 : z / 2 < 1 := by linarith
  have h1 : Summable (fun n : ℕ => (n : ℝ) * (z / 2) ^ n) := summable_n_mul_geom hr hr1
  have h2 : Summable (fun n : ℕ => (1 : ℝ) * (z / 2) ^ n) :=
    (summable_geometric_of_lt_one hr hr1).mul_left 1
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) * (z / 2) ^ n) := by
    have h := h1.add h2
    convert h using 1
    ext n
    ring
  have h0 : Summable (fun n : ℕ => (6 / z) * (((n : ℝ) + 1) * (z / 2) ^ n)) := hsum.mul_left _
  apply Summable.of_norm_bounded h0
  intro n
  rcases n with _ | n
  · simp
    positivity
  · rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (gCoef_nonneg _)) (pow_nonneg hz0.le _))]
    have hpow : z ^ (n + 1 - 1) = z ^ n := by simp
    rw [hpow]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hgc := le_of_abs_le (gCoef_le (n := n + 1))
    have hstep1 : ((n + 1 : ℕ) : ℝ) * gCoef (n + 1) * z ^ n ≤
        ((n + 1 : ℕ) : ℝ) * (6 * (1 / 2 : ℝ) ^ (n + 1)) * z ^ n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgc (by positivity)) (pow_nonneg hz0.le n)
    refine hstep1.trans ?_
    rw [hcast]
    have hstep2 : ((n : ℝ) + 1) * (6 * (1 / 2 : ℝ) ^ (n + 1)) * z ^ n ≤
        ((n : ℝ) + 1 + 1) * (6 * (1 / 2 : ℝ) ^ (n + 1)) * z ^ n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz0.le n)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    refine hstep2.trans_eq ?_
    have hz1 : (1 / 2 : ℝ) ^ (n + 1) = 1 / 2 ^ (n + 1) := by rw [one_div_pow]
    have hz2 : (z / 2) ^ (n + 1) = z ^ (n + 1) / 2 ^ (n + 1) := by rw [div_pow]
    have hz3 : z ^ (n + 1) = z ^ n * z := by rw [pow_add, pow_one]
    rw [hz1, hz2, hz3]
    have hz' : z ≠ 0 := hz0.ne'
    field_simp [hz']

lemma summable_gD2_pos {z : ℝ} (hz0 : 0 < z) (hz2 : z < 2) :
    Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * gCoef n * z ^ (n - 2)) := by
  have hr : (0:ℝ) ≤ z / 2 := by positivity
  have hr1 : z / 2 < 1 := by linarith
  have h0 : Summable (fun n : ℕ => (6 / z ^ 2) * (((n : ℝ) + 1) ^ 2 * (z / 2) ^ n)) :=
    (summable_succ_sq_mul_geom hr hr1).mul_left _
  apply Summable.of_norm_bounded h0
  intro n
  rcases n with _ | _ | n
  · simp; positivity
  · norm_num; positivity
  · have hpow : z ^ (n + 2 - 2) = z ^ n := by simp
    rw [hpow]
    have h1 : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) (gCoef_nonneg _))
        (pow_nonneg hz0.le _))]
    have hgc := le_of_abs_le (gCoef_le (n := n + 2))
    have hcoef : 0 ≤ ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) := by
      have : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
      positivity
    have hstep : ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * gCoef (n + 2) * z ^ n ≤
        ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) *
          (6 * (1 / 2 : ℝ) ^ (n + 2)) * z ^ n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgc hcoef) (pow_nonneg hz0.le n)
    refine hstep.trans ?_
    have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have hcast2 : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
    have hcast3 : ((n + 2 : ℕ) : ℝ) + 1 = (n : ℝ) + 3 := by push_cast; ring
    have hLHS : ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) *
        (6 * (1 / 2 : ℝ) ^ (n + 2)) * z ^ n =
        (3 / 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * (z ^ n * (1 / 2 : ℝ) ^ n) := by
      have hhalf : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ n * (1 / 4) := by
        rw [pow_add]; norm_num
      rw [hcast2, hcast, hhalf]
      ring
    have hRHS : (6 / z ^ 2) * (((((n + 2 : ℕ) : ℝ) + 1) ^ 2) * (z / 2) ^ (n + 2)) =
        (3 / 2) * (((n : ℝ) + 3) ^ 2) * (z ^ n * (1 / 2 : ℝ) ^ n) := by
      rw [hcast3]
      have hzpow2 : (z / 2) ^ (n + 2) = z ^ n * (1 / 2 : ℝ) ^ n * (z / 2) ^ 2 := by
        rw [pow_add, div_pow, one_div_pow]
        ring_nf
      rw [hzpow2]
      have hz' : z ≠ 0 := hz0.ne'
      field_simp [hz']
      ring
    rw [hLHS, hRHS]
    have hsq : ((n : ℝ) + 2) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 3) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hcoef : (0 : ℝ) ≤ (3 / 2 : ℝ) * (z ^ n * (1 / 2 : ℝ) ^ n) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsq hcoef
    have e1 : (3 / 2 : ℝ) * (((n : ℝ) + 2) * ((n : ℝ) + 1)) *
        (z ^ n * (1 / 2 : ℝ) ^ n) =
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((3 / 2 : ℝ) * (z ^ n * (1 / 2 : ℝ) ^ n)) := by ring
    have e2 : (3 / 2 : ℝ) * (((n : ℝ) + 3) ^ 2) *
        (z ^ n * (1 / 2 : ℝ) ^ n) =
        ((n : ℝ) + 3) ^ 2 * ((3 / 2 : ℝ) * (z ^ n * (1 / 2 : ℝ) ^ n)) := by ring
    rw [e1, e2]
    exact hmul

end CD005Envelope
