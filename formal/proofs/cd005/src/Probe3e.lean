import Probe3d
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

def gPoly (N : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), gCoef k * y ^ k

def gPolyD (N : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (k : ℝ) * gCoef k * y ^ (k - 1)

def gPolyD2 (N : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (k : ℝ) * ((k : ℝ) - 1) * gCoef k * y ^ (k - 2)

lemma gPolyD_succ (N : ℕ) (y : ℝ) :
    gPolyD (N + 1) y = gPolyD N y + (((N + 1 : ℕ) : ℝ) * gCoef (N + 1) * y ^ N) := by
  unfold gPolyD
  rw [Finset.sum_range_succ]
  have hpow : N + 1 - 1 = N := by omega
  rw [hpow]

lemma gPolyD2_succ (N : ℕ) (y : ℝ) :
    gPolyD2 (N + 1) y = gPolyD2 N y +
      (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) * gCoef (N + 1) * y ^ (N + 1 - 2)) := by
  unfold gPolyD2
  rw [Finset.sum_range_succ]

lemma gPoly_ode (N : ℕ) (hN : 1 ≤ N) (y : ℝ) :
    y * (2 - y) * gPolyD2 N y + (1 - y) * gPolyD N y =
      2 - (N : ℝ) ^ 2 * gCoef N * y ^ N := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [gPolyD2, gPolyD]
    have hsum1 : ∑ k ∈ Finset.range (1 + 1), (k : ℝ) * gCoef k * y ^ (k - 1) =
        (2 : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      norm_num [gCoef, Nat.choose]
    have hsum2 : ∑ k ∈ Finset.range (1 + 1),
        (k : ℝ) * ((k : ℝ) - 1) * gCoef k * y ^ (k - 2) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp
    rw [hsum1, hsum2]
    norm_num [gCoef, Nat.choose]
    ring
  | succ N hN ih =>
    have hD := gPolyD_succ N y
    have hD2 := gPolyD2_succ N y
    have hpowN : N + 1 - 2 = N - 1 := by omega
    rw [hpowN] at hD2
    have hL : y * (2 - y) * gPolyD2 (N + 1) y + (1 - y) * gPolyD (N + 1) y =
        (y * (2 - y) * gPolyD2 N y + (1 - y) * gPolyD N y) +
        (y * (2 - y) * (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) * gCoef (N + 1) * y ^ (N - 1)) +
          (1 - y) * (((N + 1 : ℕ) : ℝ) * gCoef (N + 1) * y ^ N)) := by
      rw [hD, hD2]; ring
    rw [hL, ih]
    have hNcast : ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) * gCoef (N + 1) =
        (N : ℝ) ^ 2 * gCoef N := by
      have hrec := gCoef_recur (n := N) hN
      have h1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      have h2 : (((2 * N + 1 : ℕ)) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
      rwa [h1, h2] at hrec
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hring : y * (2 - y) *
        (((N : ℝ) + 1) * (((N : ℝ) + 1) - 1) * gCoef (N + 1) * y ^ (N - 1)) +
        (1 - y) * (((N : ℝ) + 1) * gCoef (N + 1) * y ^ N) =
        (((N : ℝ) + 1) * (2 * (N : ℝ) + 1) * gCoef (N + 1)) * y ^ N -
        (((N : ℝ) + 1) ^ 2 * gCoef (N + 1)) * y ^ (N + 1) := by
      have hyN : y ^ N = y * y ^ (N - 1) := by
        rw [← pow_succ' y (N - 1), show N - 1 + 1 = N by omega]
      have hyN1 : y ^ (N + 1) = y ^ 2 * y ^ (N - 1) := by
        rw [show N + 1 = 2 + (N - 1) by omega, pow_add]
      rw [hyN, hyN1]
      ring
    rw [hcast]
    rw [show y * (2 - y) * (((N : ℝ) + 1) * (((N : ℝ) + 1) - 1) * gCoef (N + 1) * y ^ (N - 1)) +
        (1 - y) * (((N : ℝ) + 1) * gCoef (N + 1) * y ^ N) = _ from hring]
    rw [← hNcast]
    ring

end CD005Envelope
