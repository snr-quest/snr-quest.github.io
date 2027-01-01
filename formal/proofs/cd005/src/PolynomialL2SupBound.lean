import ResearchTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Fourier.AddCircle
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open Polynomial

namespace CD005Legendre

/-!
# Polynomial L2-to-supremum bound (Nikolskii inequality, explicit constant)

For every real polynomial `P` of degree at most `n` and every `x ∈ [-1,1]`,

  |P(x)| ≤ (n+1) * sqrt (∫_{-1}^1 P(t)^2 dt).

The proof constructs the Legendre polynomials `leg n` by Rodrigues' formula
via Hasse derivatives (`hasseDeriv`), proves their boundary values at `±1`
using Taylor coefficients, their differential equation, their bound
`|leg n(x)| ≤ 1` via the auxiliary function
`n(n+1) leg n(x)^2 + (1-x^2) leg n'(x)^2`, their orthogonality and L² norm
`∫ leg n^2 = 2/(2n+1)` by integration by parts, and expands an arbitrary
polynomial in the `leg` basis.  Cauchy-Schwarz then gives the stated bound.
-/

def fpoly (n : ℕ) : Polynomial ℝ := (X ^ 2 - 1) ^ n
def hpoly (n : ℕ) : Polynomial ℝ := hasseDeriv n (fpoly n)
def leg (n : ℕ) : Polynomial ℝ := C ((2 : ℝ) ^ n)⁻¹ * hpoly n

lemma fpoly_eq_prod (n : ℕ) : fpoly n = (X - 1) ^ n * (X + 1) ^ n := by
  unfold fpoly
  have h : (X : Polynomial ℝ) ^ 2 - 1 = (X - 1) * (X + 1) := by ring
  rw [h, mul_pow]

lemma taylor_X2_sub_one (r : ℝ) :
    taylor r ((X : Polynomial ℝ) ^ 2 - 1) =
      (X + C (r - 1)) * (X + C (r + 1)) := by
  rw [taylor_apply, sub_comp, pow_comp, one_comp, X_comp]
  have hsub : C (r - 1) = C r - 1 := by rw [map_sub, map_one]
  have hadd : C (r + 1) = C r + 1 := by rw [map_add, map_one]
  rw [hsub, hadd]
  ring

lemma taylor_fpoly (n : ℕ) (r : ℝ) :
    taylor r (fpoly n) =
      (X + C (r - 1)) ^ n * (X + C (r + 1)) ^ n := by
  unfold fpoly
  rw [taylor_pow, taylor_X2_sub_one, mul_pow]

lemma derivative_fpoly (n : ℕ) :
    derivative (fpoly n) =
      C (2 * (n : ℝ)) * X * (X ^ 2 - 1) ^ (n - 1) := by
  unfold fpoly
  rw [derivative_pow]
  have h : derivative ((X : Polynomial ℝ) ^ 2 - 1) = C 2 * X := by
    rw [derivative_sub, derivative_X_pow]
    simp
  rw [h]
  have h2 : C ((n : ℝ)) * C 2 = C (2 * (n : ℝ)) := by
    rw [← map_mul]; ring_nf
  have step : C ((n : ℝ)) * (X ^ 2 - 1) ^ (n - 1) * (C 2 * X) =
      (C ((n : ℝ)) * C 2) * ((X ^ 2 - 1) ^ (n - 1) * X) := by ring
  rw [step, h2]
  ring

lemma derivative2_fpoly (n : ℕ) :
    derivative (derivative (fpoly n)) =
      C (2 * (n : ℝ)) * (X ^ 2 - 1) ^ (n - 1) +
        C (2 * (n : ℝ)) * C (2 * ((n : ℝ) - 1)) * X ^ 2 *
          (X ^ 2 - 1) ^ (n - 2) := by
  rw [derivative_fpoly n]
  rw [derivative_mul, derivative_mul]
  simp only [derivative_C, derivative_X, zero_mul, zero_add]
  have hmain : C (2 * (n : ℝ)) * X *
      derivative ((X ^ 2 - 1) ^ (n - 1)) =
      C (2 * (n : ℝ)) * C (2 * ((n : ℝ) - 1)) * X ^ 2 *
        (X ^ 2 - 1) ^ (n - 2) := by
    by_cases hn : n = 0
    · subst n
      simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hpow : derivative (((X : Polynomial ℝ) ^ 2 - 1) ^ (n - 1)) =
          C (2 * (((n - 1 : ℕ) : ℝ))) * X * (X ^ 2 - 1) ^ (n - 1 - 1) := by
        have := derivative_fpoly (n - 1)
        dsimp [fpoly] at this
        exact this
      rw [hpow]
      have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn1]; norm_num
      rw [hcast]
      have hexp : n - 1 - 1 = n - 2 := by omega
      rw [hexp]
      have hC : C (2 * ((n : ℝ) - 1)) = C (2 * ((n : ℝ) - 1)) := rfl
      ring
  rw [hmain]
  ring_nf

lemma base_ode_ge2 (k : ℕ) :
    (1 - X ^ 2) * derivative (derivative (fpoly (k + 2)))
      + C (2 * (((k + 2 : ℕ) : ℝ)) - 2) * X * derivative (fpoly (k + 2))
      + C (2 * (((k + 2 : ℕ) : ℝ))) * fpoly (k + 2) = 0 := by
  rw [derivative2_fpoly (k + 2), derivative_fpoly (k + 2)]
  have hpow1 : (k + 2 - 1 : ℕ) = k + 1 := by omega
  have hpow2 : (k + 2 - 2 : ℕ) = k := by omega
  rw [hpow1, hpow2]
  push_cast
  have e1 : ((X : Polynomial ℝ) ^ 2 - 1) ^ (k + 1) =
      ((X : Polynomial ℝ) ^ 2 - 1) * ((X : Polynomial ℝ) ^ 2 - 1) ^ k := by
    rw [pow_succ']
  have e2 : fpoly (k + 2) =
      ((X : Polynomial ℝ) ^ 2 - 1) ^ 2 * ((X : Polynomial ℝ) ^ 2 - 1) ^ k := by
    unfold fpoly
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ]
    ring
  rw [e1, e2]
  ring_nf

lemma hasseDeriv_eval_one_of_lt {n k : ℕ} (hk : k < n) :
    (hasseDeriv k (fpoly n)).eval 1 = 0 := by
  rw [← taylor_coeff, taylor_fpoly]
  have h1 : (1 : ℝ) - 1 = 0 := by norm_num
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h1, h2, map_zero, add_zero]
  rw [coeff_X_pow_mul']
  simp only [show ¬ (n ≤ k) by omega, ite_false]

lemma hasseDeriv_eval_neg_one_of_lt {n k : ℕ} (hk : k < n) :
    (hasseDeriv k (fpoly n)).eval (-1) = 0 := by
  rw [← taylor_coeff, taylor_fpoly]
  have h1 : (-1 : ℝ) - 1 = -2 := by norm_num
  have h2 : (-1 : ℝ) + 1 = 0 := by norm_num
  rw [h1, h2, map_zero, add_zero]
  rw [mul_comm]
  rw [coeff_X_pow_mul']
  simp only [show ¬ (n ≤ k) by omega, ite_false]

lemma hasseDeriv_eval_one_self (n : ℕ) :
    (hasseDeriv n (fpoly n)).eval 1 = (2 : ℝ) ^ n := by
  rw [← taylor_coeff, taylor_fpoly]
  have h1 : (1 : ℝ) - 1 = 0 := by norm_num
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h1, h2, map_zero, add_zero]
  rw [coeff_X_pow_mul']
  simp only [le_refl, ite_true, Nat.sub_self]
  simpa using (coeff_X_add_C_pow (R := ℝ) 2 n 0)

lemma hasseDeriv_eval_neg_one_self (n : ℕ) :
    (hasseDeriv n (fpoly n)).eval (-1) = (-2 : ℝ) ^ n := by
  rw [← taylor_coeff, taylor_fpoly]
  have h1 : (-1 : ℝ) - 1 = -2 := by norm_num
  have h2 : (-1 : ℝ) + 1 = 0 := by norm_num
  rw [h1, h2, map_zero, add_zero]
  rw [mul_comm, coeff_X_pow_mul']
  simp only [le_refl, ite_true, Nat.sub_self]
  simpa using (coeff_X_add_C_pow (R := ℝ) (-2) n 0)

lemma leg_eval_one (n : ℕ) : (leg n).eval 1 = 1 := by
  unfold leg hpoly
  rw [eval_mul, eval_C, hasseDeriv_eval_one_self]
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [h2]

lemma leg_eval_neg_one (n : ℕ) : (leg n).eval (-1) = (-1 : ℝ) ^ n := by
  unfold leg hpoly
  rw [eval_mul, eval_C, hasseDeriv_eval_neg_one_self]
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hneg : (-2 : ℝ) ^ n = (-1 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [show (-2 : ℝ) = (-1) * 2 by ring, mul_pow]
  rw [hneg]
  field_simp [h2]

lemma natDegree_fpoly (n : ℕ) : (fpoly n).natDegree = 2 * n := by
  unfold fpoly
  rw [show ((X : Polynomial ℝ) ^ 2 - 1) = X ^ 2 - C 1 by rw [map_one]]
  rw [natDegree_pow, natDegree_X_pow_sub_C]
  ring

lemma natDegree_hpoly (n : ℕ) : (hpoly n).natDegree = n := by
  unfold hpoly
  rw [natDegree_hasseDeriv, natDegree_fpoly]
  omega

lemma hpoly_ne_zero (n : ℕ) : hpoly n ≠ 0 := by
  rcases n with _ | k
  · simp [hpoly, fpoly]
  · intro h
    have hd := natDegree_hpoly (k + 1)
    rw [h, natDegree_zero] at hd
    omega

lemma natDegree_leg (n : ℕ) : (leg n).natDegree = n := by
  unfold leg
  rw [natDegree_C_mul]
  · exact natDegree_hpoly n
  · positivity

lemma leg_ne_zero (n : ℕ) : leg n ≠ 0 := by
  intro h
  have hd := natDegree_leg n
  rw [h, natDegree_zero] at hd
  rcases n with _ | k
  · simp [leg, hpoly, fpoly] at h
  · omega

lemma hasseDeriv_derivative (k : ℕ) (g : Polynomial ℝ) :
    hasseDeriv k (derivative g) =
      C (((k + 1 : ℕ) : ℝ)) * hasseDeriv (k + 1) g := by
  rw [← hasseDeriv_one]
  have h := LinearMap.congr_fun (hasseDeriv_comp (R := ℝ) k 1) g
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h]
  rw [Nat.choose_succ_self_right]
  simp [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

lemma derivative_hasseDeriv_comm (k : ℕ) (f : Polynomial ℝ) :
    derivative (hasseDeriv k f) =
      C (((k + 1 : ℕ) : ℝ)) * hasseDeriv (k + 1) f := by
  rw [← hasseDeriv_one]
  have h1 := LinearMap.congr_fun (hasseDeriv_comp (R := ℝ) 1 k) f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
  rw [h1]
  have hidx : 1 + k = k + 1 := Nat.add_comm 1 k
  rw [hidx, Nat.choose_one_right]
  simp [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

lemma derivative_hpoly (n : ℕ) :
    derivative (hpoly n) =
      C (((n + 1 : ℕ) : ℝ)) * hasseDeriv (n + 1) (fpoly n) := by
  unfold hpoly
  exact derivative_hasseDeriv_comm n (fpoly n)

lemma derivative2_hpoly (n : ℕ) :
    derivative (derivative (hpoly n)) =
      C (((n + 1 : ℕ) : ℝ)) * C (((n + 2 : ℕ) : ℝ)) *
        hasseDeriv (n + 2) (fpoly n) := by
  rw [derivative_hpoly n, derivative_mul]
  rw [derivative_C, zero_mul, zero_add]
  rw [derivative_hasseDeriv_comm (n + 1) (fpoly n)]
  ring

lemma hasseDeriv0_one_sub_X_sq :
    hasseDeriv 0 (1 - X ^ 2 : Polynomial ℝ) = 1 - X ^ 2 := by simp

lemma hasseDeriv1_one_sub_X_sq :
    hasseDeriv 1 (1 - X ^ 2 : Polynomial ℝ) = -C 2 * X := by
  rw [hasseDeriv_one, derivative_sub, derivative_one, derivative_X_pow]
  simp

lemma hasseDeriv2_one_sub_X_sq :
    hasseDeriv 2 (1 - X ^ 2 : Polynomial ℝ) = -1 := by
  have h1 : hasseDeriv 2 (1 : Polynomial ℝ) = 0 := by
    rw [← C_1]
    exact hasseDeriv_C 2 1 (by norm_num)
  have h2 : hasseDeriv 2 ((X : Polynomial ℝ) ^ 2) = 1 := by
    rw [X_pow_eq_monomial (R := ℝ) 2, hasseDeriv_monomial]
    simp
  rw [map_sub, h1, h2, zero_sub]

lemma hasseDeriv_ge_three_one_sub_X_sq {a : ℕ} (ha : 3 ≤ a) :
    hasseDeriv a (1 - X ^ 2 : Polynomial ℝ) = 0 := by
  apply hasseDeriv_eq_zero_of_lt_natDegree
  have h : (1 - X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
    have hdeg : (X ^ 2 - 1 : Polynomial ℝ).natDegree = 2 := by
      rw [show ((X : Polynomial ℝ) ^ 2 - 1) = X ^ 2 - C 1 by rw [map_one]]
      exact natDegree_X_pow_sub_C (R := ℝ) (n := 2) 1
    have heq : (1 - X ^ 2 : Polynomial ℝ) = -(X ^ 2 - 1) := by ring
    rw [heq, natDegree_neg, hdeg]
  omega

lemma hasseDeriv_mul_X (n : ℕ) (hn : 1 ≤ n) (g : Polynomial ℝ) :
    hasseDeriv n (X * g) = X * hasseDeriv n g + hasseDeriv (n - 1) g := by
  rw [hasseDeriv_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => hasseDeriv a X * hasseDeriv b g)]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
    omega
  rw [← Finset.sum_subset hsub ?_]
  · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    simp [hasseDeriv_zero, hasseDeriv_one]
  · intro i hi hmem
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    obtain ⟨h0, h1⟩ := hmem
    have h2 : 2 ≤ i := by omega
    rw [hasseDeriv_X i (by omega : 1 < i)]
    simp

lemma hasseDeriv_mul_one_sub_X_sq (n : ℕ) (hn : 2 ≤ n) (g : Polynomial ℝ) :
    hasseDeriv n ((1 - X ^ 2 : Polynomial ℝ) * g) =
      (1 - X ^ 2) * hasseDeriv n g + (-C 2 * X) * hasseDeriv (n - 1) g +
        (-1) * hasseDeriv (n - 2) g := by
  rw [hasseDeriv_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => hasseDeriv a (1 - X ^ 2 : Polynomial ℝ) * hasseDeriv b g)]
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp <;> omega
  rw [← Finset.sum_subset hsub ?_]
  · rw [Finset.sum_insert (by norm_num : (0 : ℕ) ∉ ({1, 2} : Finset ℕ))]
    rw [Finset.sum_insert (by norm_num : (1 : ℕ) ∉ ({2} : Finset ℕ))]
    rw [Finset.sum_singleton]
    simp only [hasseDeriv0_one_sub_X_sq, hasseDeriv1_one_sub_X_sq,
      hasseDeriv2_one_sub_X_sq, Nat.sub_zero]
    ring
  · intro i hi hmem
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    obtain ⟨h0, h1, h2⟩ := hmem
    have h3 : 3 ≤ i := by omega
    rw [hasseDeriv_ge_three_one_sub_X_sq h3]
    simp

lemma derivative2_eq_C2_hasse2 (f : Polynomial ℝ) :
    derivative (derivative f) = C 2 * hasseDeriv 2 f := by
  rw [← hasseDeriv_one]
  have h := LinearMap.congr_fun (hasseDeriv_comp (R := ℝ) 1 1) f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h]
  rw [show (1 + 1 : ℕ) = 2 by norm_num]
  rw [show (2 : ℕ).choose 1 = 2 by norm_num]
  rw [nsmul_eq_mul]
  rw [show ((2 : ℕ) : Polynomial ℝ) = C (2 : ℝ) from (C_eq_natCast (R := ℝ) 2).symm]

lemma hasseDeriv_C_mul (n : ℕ) (a : ℝ) (g : Polynomial ℝ) :
    hasseDeriv n (C a * g) = C a * hasseDeriv n g := by
  have h : C a * g = a • g := by
    rw [smul_eq_C_mul]
  rw [h]
  rw [LinearMap.map_smul]
  rw [smul_eq_C_mul]

lemma hasseDeriv_comp2 (n : ℕ) (f : Polynomial ℝ) :
    hasseDeriv n (hasseDeriv 2 f) =
      C (((n + 2).choose n : ℕ) : ℝ) * hasseDeriv (n + 2) f := by
  have h := LinearMap.congr_fun (hasseDeriv_comp (R := ℝ) n 2) f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h]
  rw [nsmul_eq_mul]
  rw [show ((((n + 2).choose n : ℕ) : Polynomial ℝ)) =
      C ((((n + 2).choose n : ℕ) : ℝ)) from by rw [C_eq_natCast]]

lemma choose_np2_n_real (n : ℕ) :
    (((n + 2).choose n : ℕ) : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  have hsym : (n + 2).choose n = (n + 2).choose 2 := by
    simpa [Nat.add_comm] using (Nat.choose_symm_add (a := n) (b := 2))
  rw [hsym, Nat.cast_choose_two]
  push_cast
  ring

lemma choose_np1_nm1_real (n : ℕ) (hn : 1 ≤ n) :
    (((n + 1).choose (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have hsym : (n + 1).choose (n - 1) = (n + 1).choose 2 := by
    exact Nat.choose_symm_of_eq_add (by omega : n + 1 = (n - 1) + 2)
  rw [hsym, Nat.cast_choose_two]
  push_cast
  ring

lemma choose_n_nm2_real (n : ℕ) (hn : 2 ≤ n) :
    ((n.choose (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hsym : n.choose (n - 2) = n.choose 2 := by
    exact Nat.choose_symm_of_eq_add (by omega : n = (n - 2) + 2)
  rw [hsym, Nat.cast_choose_two]

lemma choose_np1_n_real (n : ℕ) :
    (((n + 1).choose n : ℕ) : ℝ) = (n : ℝ) + 1 := by
  rw [Nat.choose_succ_self_right]
  push_cast
  ring

lemma choose_n_nm1_real (n : ℕ) (hn : 1 ≤ n) :
    ((n.choose (n - 1) : ℕ) : ℝ) = (n : ℝ) := by
  have hsym : n.choose (n - 1) = n.choose 1 := by
    exact Nat.choose_symm_of_eq_add (by omega : n = (n - 1) + 1)
  rw [hsym, Nat.choose_one_right]


lemma hasseDeriv_comp1 (n : ℕ) (f : Polynomial ℝ) :
    hasseDeriv n (hasseDeriv 1 f) =
      C ((n : ℝ) + 1) * hasseDeriv (n + 1) f := by
  have h := LinearMap.congr_fun (hasseDeriv_comp (R := ℝ) n 1) f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h, nsmul_eq_mul]
  rw [Nat.choose_succ_self_right n]
  rw [show (((n + 1 : ℕ)) : Polynomial ℝ) = C (((n + 1 : ℕ) : ℝ)) from
    (C_eq_natCast (R := ℝ) (n + 1)).symm]
  push_cast
  ring

lemma choose_k4_k2_real (k : ℕ) :
    (((k + 4).choose (k + 2) : ℕ) : ℝ) = ((k : ℝ) + 3) * ((k : ℝ) + 4) / 2 := by
  have hsym : (k + 4).choose (k + 2) = (k + 4).choose 2 :=
    Nat.choose_symm_of_eq_add (by omega : k + 4 = (k + 2) + 2)
  rw [hsym, Nat.cast_choose_two]
  push_cast
  ring

lemma choose_k3_k1_real (k : ℕ) :
    (((k + 3).choose (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2 := by
  have hsym : (k + 3).choose (k + 1) = (k + 3).choose 2 :=
    Nat.choose_symm_of_eq_add (by omega : k + 3 = (k + 1) + 2)
  rw [hsym, Nat.cast_choose_two]
  push_cast
  ring

lemma choose_k2_k_real (k : ℕ) :
    (((k + 2).choose k : ℕ) : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
  have hsym : (k + 2).choose k = (k + 2).choose 2 :=
    by simpa [Nat.add_comm] using (Nat.choose_symm_add (a := k) (b := 2))
  rw [hsym, Nat.cast_choose_two]
  push_cast
  ring

lemma hasseDeriv_ode_k (k : ℕ) :
    (1 - X ^ 2) *
        (C 2 * (C (((k : ℝ) + 3) * ((k : ℝ) + 4) / 2) *
          hasseDeriv (k + 4) (fpoly (k + 2)))) +
      (-C 2 * X) *
        (C 2 * (C (((k : ℝ) + 2) * ((k : ℝ) + 3) / 2) *
          hasseDeriv (k + 3) (fpoly (k + 2)))) +
      (-1) *
        (C 2 * (C (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) *
          hasseDeriv (k + 2) (fpoly (k + 2)))) +
      C (2 * ((k + 2 : ℕ) : ℝ) - 2) *
        (X * (C (((k + 2 : ℕ) : ℝ) + 1) *
            hasseDeriv (k + 3) (fpoly (k + 2))) +
          C (((k + 1 : ℕ) : ℝ) + 1) *
            hasseDeriv (k + 2) (fpoly (k + 2))) +
      C (2 * ((k + 2 : ℕ) : ℝ)) *
        hasseDeriv (k + 2) (fpoly (k + 2)) = 0 := by
  have hbase := base_ode_ge2 k
  have h := congrArg (hasseDeriv (k + 2)) hbase
  rw [map_add, map_add, map_zero] at h
  rw [show derivative (derivative (fpoly (k + 2))) =
      C 2 * hasseDeriv 2 (fpoly (k + 2)) from derivative2_eq_C2_hasse2 _] at h
  rw [show derivative (fpoly (k + 2)) =
      hasseDeriv 1 (fpoly (k + 2)) from (hasseDeriv_one' (f := fpoly (k + 2))).symm] at h
  have ht1 : hasseDeriv (k + 2) ((1 - X ^ 2 : Polynomial ℝ) *
      (C 2 * hasseDeriv 2 (fpoly (k + 2)))) =
      (1 - X ^ 2) *
        (C 2 * (C (((k + 4).choose (k + 2) : ℕ) : ℝ) *
          hasseDeriv (k + 4) (fpoly (k + 2)))) +
      (-C 2 * X) *
        (C 2 * (C (((k + 3).choose (k + 1) : ℕ) : ℝ) *
          hasseDeriv (k + 3) (fpoly (k + 2)))) +
      (-1) *
        (C 2 * (C (((k + 2).choose k : ℕ) : ℝ) *
          hasseDeriv (k + 2) (fpoly (k + 2)))) := by
    have h2 : (1 - X ^ 2 : Polynomial ℝ) * (C 2 * hasseDeriv 2 (fpoly (k + 2))) =
        C 2 * ((1 - X ^ 2) * hasseDeriv 2 (fpoly (k + 2))) := by ring
    rw [h2, hasseDeriv_C_mul]
    rw [hasseDeriv_mul_one_sub_X_sq (k + 2) (by omega)]
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    simp only [hasseDeriv_comp2]
    ring
  have ht2 : hasseDeriv (k + 2) (C (2 * (((k + 2 : ℕ) : ℝ)) - 2) * X *
      hasseDeriv 1 (fpoly (k + 2))) =
      C (2 * (((k + 2 : ℕ) : ℝ)) - 2) *
        (X * (C (((k + 2 : ℕ) : ℝ) + 1) *
            hasseDeriv (k + 3) (fpoly (k + 2))) +
          C (((k + 1 : ℕ) : ℝ) + 1) *
            hasseDeriv (k + 2) (fpoly (k + 2))) := by
    have hmul : C (2 * (((k + 2 : ℕ) : ℝ)) - 2) * X *
        hasseDeriv 1 (fpoly (k + 2)) =
        C (2 * (((k + 2 : ℕ) : ℝ)) - 2) *
          (X * hasseDeriv 1 (fpoly (k + 2))) := by ring
    rw [hmul, hasseDeriv_C_mul]
    rw [hasseDeriv_mul_X (k + 2) (by omega) (hasseDeriv 1 (fpoly (k + 2)))]
    rw [show k + 2 - 1 = k + 1 by omega]
    rw [hasseDeriv_comp1 (k + 2) (fpoly (k + 2)), hasseDeriv_comp1 (k + 1) (fpoly (k + 2))]
  have ht3 : hasseDeriv (k + 2) (C (2 * (((k + 2 : ℕ) : ℝ))) *
      fpoly (k + 2)) =
      C (2 * (((k + 2 : ℕ) : ℝ))) * hasseDeriv (k + 2) (fpoly (k + 2)) := by
    rw [hasseDeriv_C_mul]
  rw [ht1, ht2, ht3] at h
  rw [choose_k4_k2_real k, choose_k3_k1_real k, choose_k2_k_real k] at h
  exact h

lemma eval_hasseDeriv_self_eq (n : ℕ) (x : ℝ) :
    (hasseDeriv n (fpoly n)).eval x = (2 : ℝ) ^ n * (leg n).eval x := by
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  unfold leg hpoly
  rw [eval_mul, eval_C]
  field_simp [h2]

lemma derivative_leg_eq (n : ℕ) :
    derivative (leg n) =
      C (((2 : ℝ) ^ n)⁻¹ * ((n : ℝ) + 1)) *
        hasseDeriv (n + 1) (fpoly n) := by
  unfold leg
  rw [derivative_C_mul, derivative_hpoly]
  rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
  rw [← mul_assoc, ← map_mul]

lemma eval_hasseDeriv_succ_eq (n : ℕ) (x : ℝ) :
    (hasseDeriv (n + 1) (fpoly n)).eval x =
      ((2 : ℝ) ^ n / ((n : ℝ) + 1)) * (derivative (leg n)).eval x := by
  rw [derivative_leg_eq n]
  simp only [eval_mul, eval_C]
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h2, hn]

lemma derivative2_leg_eq (n : ℕ) :
    derivative (derivative (leg n)) =
      C (((2 : ℝ) ^ n)⁻¹ * ((n : ℝ) + 1) * ((n : ℝ) + 2)) *
        hasseDeriv (n + 2) (fpoly n) := by
  rw [derivative_leg_eq n, derivative_mul]
  rw [derivative_C, zero_mul, zero_add]
  rw [derivative_hasseDeriv_comm (n + 1) (fpoly n)]
  rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]
  rw [← mul_assoc, ← map_mul]

lemma eval_hasseDeriv_succ2_eq (n : ℕ) (x : ℝ) :
    (hasseDeriv (n + 2) (fpoly n)).eval x =
      ((2 : ℝ) ^ n / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (derivative (derivative (leg n))).eval x := by
  rw [derivative2_leg_eq n]
  simp only [eval_mul, eval_C]
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h2, hn1, hn2]

lemma leg_ode_pointwise (k : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (derivative (derivative (leg (k + 2)))).eval x
      - 2 * x * (derivative (leg (k + 2))).eval x
      + ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) *
          (leg (k + 2)).eval x = 0 := by
  have h := hasseDeriv_ode_k k
  have he := congrArg (fun p : Polynomial ℝ => p.eval x) h
  simp only [eval_zero, eval_add, eval_mul, eval_sub, eval_neg, eval_one, eval_pow,
    eval_X, eval_C] at he
  rw [eval_hasseDeriv_self_eq (k + 2) x] at he
  rw [eval_hasseDeriv_succ_eq (k + 2) x] at he
  rw [show k + 4 = (k + 2) + 2 by omega,
    eval_hasseDeriv_succ2_eq (k + 2) x] at he
  push_cast at he
  set L0 : ℝ := (leg (k + 2)).eval x with hL0
  set L1 : ℝ := (derivative (leg (k + 2))).eval x with hL1
  set L2 : ℝ := (derivative (derivative (leg (k + 2)))).eval x with hL2
  have d1 : (k : ℝ) + 2 + 1 = (k : ℝ) + 3 := by ring
  have d2 : (k : ℝ) + 2 + 2 = (k : ℝ) + 4 := by ring
  rw [d1, d2] at he
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
  have h2 : ((2 : ℝ) ^ (k + 2)) ≠ 0 := by positivity
  have e1 : (2 : ℝ) * (((k : ℝ) + 3) * ((k : ℝ) + 4) / 2 *
      ((2 : ℝ) ^ (k + 2) / (((k : ℝ) + 3) * ((k : ℝ) + 4)) * L2)) =
      (2 : ℝ) ^ (k + 2) * L2 := by
    field_simp [hk3, hk4]
  have e2 : (2 : ℝ) * (((k : ℝ) + 2) * ((k : ℝ) + 3) / 2 *
      ((2 : ℝ) ^ (k + 2) / ((k : ℝ) + 3) * L1)) =
      ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 2) * L1 := by
    field_simp [hk3]
  have e3 : (2 : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 *
      ((2 : ℝ) ^ (k + 2) * L0)) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 2) * L0 := by ring
  have e4 : ((k : ℝ) + 3) *
      ((2 : ℝ) ^ (k + 2) / ((k : ℝ) + 3) * L1) =
      (2 : ℝ) ^ (k + 2) * L1 := by
    field_simp [hk3]
  have e5 : ((k : ℝ) + 1 + 1) * ((2 : ℝ) ^ (k + 2) * L0) =
      ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 2) * L0 := by ring
  rw [e1, e2, e3, e4, e5] at he
  -- he : 2^(k+2) * clean = 0 (up to ring)
  have he2 : (2 : ℝ) ^ (k + 2) *
      ((1 - x ^ 2) * L2 - 2 * x * L1 + ((k : ℝ) + 2) * ((k : ℝ) + 3) * L0) = 0 := by
    rw [← he]
    ring
  have hclean := (mul_eq_zero.mp he2).resolve_left h2
  have hcast : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) =
      ((k : ℝ) + 2) * ((k : ℝ) + 3) := by push_cast; ring
  rw [hcast]
  exact hclean

lemma leg_zero : leg 0 = 1 := by
  simp [leg, hpoly, fpoly]

lemma leg_one : leg 1 = X := by
  simp [leg, hpoly, fpoly, hasseDeriv_one]
  have h2 : (C (2 : ℝ) : Polynomial ℝ) * C ((2 : ℝ)⁻¹) = 1 := by
    rw [← map_mul]
    norm_num
  calc C ((2 : ℝ)⁻¹) * ((1 + 1 : Polynomial ℝ) * X)
      = C ((2 : ℝ)⁻¹) * ((C (2 : ℝ)) * X) := by
        congr 1
        rw [show (1 + 1 : Polynomial ℝ) = (2 : Polynomial ℝ) by norm_num,
          show (2 : Polynomial ℝ) = C (2 : ℝ) from (C_eq_natCast (R := ℝ) 2).symm]
    _ = (C (2 : ℝ) * C ((2 : ℝ)⁻¹)) * X := by ring
    _ = X := by rw [h2, one_mul]

lemma poly_hasDerivAt (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y => p.eval y) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      convert hp.add hq using 1
      · ext y
        simp [Polynomial.eval_add]
      · simp [derivative_add]
  | monomial n a =>
      rw [Polynomial.derivative_monomial]
      have h := (hasDerivAt_pow n x).const_mul a
      convert h using 1
      · ext y
        simp [Polynomial.eval_monomial]
      · simp [Polynomial.eval_monomial]
        ring
lemma hasDerivAt_leg_eval (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (leg n).eval y) ((derivative (leg n)).eval x) x :=
  poly_hasDerivAt (leg n) x

lemma hasDerivAt_deriv_leg_eval (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (derivative (leg n)).eval y)
      ((derivative (derivative (leg n))).eval x) x :=
  poly_hasDerivAt (derivative (leg n)) x


lemma hasDerivAt_hfun (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (((n : ℝ) * ((n : ℝ) + 1)) * ((leg n).eval y) ^ 2)
        + (1 - y ^ 2) * ((derivative (leg n)).eval y) ^ 2)
      (2 * ((n : ℝ) * ((n : ℝ) + 1)) * ((leg n).eval x) *
          ((derivative (leg n)).eval x)
        + (-2 * x) * ((derivative (leg n)).eval x) ^ 2
        + (1 - x ^ 2) * (2 * ((derivative (leg n)).eval x) *
            ((derivative (derivative (leg n))).eval x))) x := by
  have hf := hasDerivAt_leg_eval n x
  have hg := hasDerivAt_deriv_leg_eval n x
  have hsqf : HasDerivAt (fun y => ((leg n).eval y) ^ 2)
      (2 * (leg n).eval x * (derivative (leg n)).eval x) x := by
    have := hf.pow 2
    convert this using 1
    ring
  have hterm1 := hsqf.const_mul ((n : ℝ) * ((n : ℝ) + 1))
  have hsub : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * x)) x := by
    have h := (hasDerivAt_const (x := x) (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)
    convert h using 1
    · ext y
      simp
    · simp
  have hsqg : HasDerivAt (fun y => ((derivative (leg n)).eval y) ^ 2)
      (2 * (derivative (leg n)).eval x *
        (derivative (derivative (leg n))).eval x) x := by
    have := hg.pow 2
    convert this using 1
    ring
  have hterm2 := hsub.mul hsqg
  convert hterm1.add hterm2 using 1
  ring

lemma hfun_deriv_eq (k : ℕ) (x : ℝ) :
    deriv (fun y => (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1)) *
          ((leg (k + 2)).eval y) ^ 2
        + (1 - y ^ 2) * ((derivative (leg (k + 2))).eval y) ^ 2) x =
      2 * x * ((derivative (leg (k + 2))).eval x) ^ 2 := by
  have hd := hasDerivAt_hfun (k + 2) x
  rw [hd.deriv]
  have hode := leg_ode_pointwise k x
  have hcast : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) =
      ((k : ℝ) + 2) * ((k : ℝ) + 3) := by push_cast; ring
  rw [hcast] at hode ⊢
  linear_combination 2 * ((derivative (leg (k + 2))).eval x) * hode

lemma abs_leg_eval_le_one_ge_two (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(leg (k + 2)).eval x| ≤ 1 := by
  set c : ℝ := ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]
    have h1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) + 1 := by positivity
    positivity
  let h : ℝ → ℝ := fun y => c * ((leg (k + 2)).eval y) ^ 2
    + (1 - y ^ 2) * ((derivative (leg (k + 2))).eval y) ^ 2
  have hderiv : ∀ y, deriv h y = 2 * y * ((derivative (leg (k + 2))).eval y) ^ 2 := by
    intro y
    have := hfun_deriv_eq k y
    simpa [h, hcdef] using this
  have hcont : Continuous h := by
    have hc1 : Continuous (fun y : ℝ => (leg (k + 2)).eval y) :=
      (leg (k + 2)).continuous
    have hc2 : Continuous (fun y : ℝ => (derivative (leg (k + 2))).eval y) :=
      (derivative (leg (k + 2))).continuous
    exact (continuous_const.mul (hc1.pow 2)).add
      (((continuous_const.sub (continuous_id.pow 2)).mul (hc2.pow 2)))
  have hdiff : Differentiable ℝ h := by
    intro y
    have hd := hasDerivAt_hfun (k + 2) y
    -- h equals the function in hd
    have hfun : h = fun z => c * ((leg (k + 2)).eval z)^2 +
        (1 - z^2) * ((derivative (leg (k + 2))).eval z)^2 := rfl
    rw [hfun]
    exact hd.differentiableAt
  have h1 : h 1 = c := by
    dsimp [h]
    rw [leg_eval_one]
    norm_num
  have hm1 : h (-1) = c := by
    dsimp [h]
    rw [leg_eval_neg_one]
    have : ((-1 : ℝ) ^ (k + 2)) ^ 2 = 1 := by
      rw [← pow_mul]; norm_num
    rw [this]
    norm_num
  have hle : h x ≤ c := by
    rcases le_total 0 x with hx0 | hx0
    · have hmono : MonotoneOn h (Set.Icc (0 : ℝ) 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [hderiv y]
        have hy0 : 0 ≤ y := by
          have : y ∈ Set.Ioo (0:ℝ) 1 := by simpa using hy
          linarith [this.1]
        exact mul_nonneg (mul_nonneg (by norm_num) hy0) (sq_nonneg _)
      have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx.2⟩
      have := hmono hxmem ⟨by norm_num, le_rfl⟩ hx.2
      simpa [h1] using this
    · have hanti : AntitoneOn h (Set.Icc (-1 : ℝ) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [hderiv y]
        have hy0 : y ≤ 0 := by
          have : y ∈ Set.Ioo (-1:ℝ) 0 := by simpa using hy
          linarith [this.2]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hy0) (sq_nonneg _)
      have hxmem : x ∈ Set.Icc (-1 : ℝ) 0 := ⟨hx.1, hx0⟩
      have := hanti ⟨le_rfl, by norm_num⟩ hxmem hx.1
      simpa [hm1] using this
  have hlower : c * ((leg (k + 2)).eval x) ^ 2 ≤ h x := by
    dsimp [h]
    have hnonneg : 0 ≤ (1 - x ^ 2) * ((derivative (leg (k + 2))).eval x) ^ 2 := by
      have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
    linarith
  have hsq : ((leg (k + 2)).eval x) ^ 2 ≤ 1 := by
    have hcle : c * ((leg (k + 2)).eval x) ^ 2 ≤ c := hlower.trans hle
    have : ((leg (k + 2)).eval x) ^ 2 ≤ c / c := by
      rw [le_div_iff₀ hcpos]
      simpa [mul_comm] using hcle
    simpa [div_self hcpos.ne'] using this
  rw [abs_le_one_iff_mul_self_le_one]
  simpa [sq] using hsq

lemma abs_leg_eval_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(leg n).eval x| ≤ 1 := by
  rcases n with _ | _ | k
  · simp [leg_zero]
  · simp [leg_one]
    exact abs_le.mpr ⟨hx.1, hx.2⟩
  · exact abs_leg_eval_le_one_ge_two k hx

noncomputable def intPoly (p : Polynomial ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, p.eval x

lemma continuous_poly_eval (p : Polynomial ℝ) :
    Continuous (fun x : ℝ => p.eval x) := p.continuous

lemma intervalIntegrable_poly (p : Polynomial ℝ) :
    IntervalIntegrable (fun x : ℝ => p.eval x) volume (-1) 1 :=
  p.continuous.intervalIntegrable (-1) 1

lemma intPoly_add (p q : Polynomial ℝ) :
    intPoly (p + q) = intPoly p + intPoly q := by
  unfold intPoly
  simp only [eval_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_poly p) (intervalIntegrable_poly q)]

lemma intPoly_neg (p : Polynomial ℝ) :
    intPoly (-p) = - intPoly p := by
  unfold intPoly
  simp only [eval_neg]
  rw [intervalIntegral.integral_neg]

lemma intPoly_const_mul (a : ℝ) (p : Polynomial ℝ) :
    intPoly (C a * p) = a * intPoly p := by
  unfold intPoly
  have hfun : (fun x : ℝ => (C a * p).eval x) = fun x => a * p.eval x := by
    funext x; simp
  rw [hfun, intervalIntegral.integral_const_mul]

lemma intPoly_derivative (p : Polynomial ℝ) :
    intPoly (derivative p) = p.eval 1 - p.eval (-1) := by
  unfold intPoly
  have hderiv : (fun x : ℝ => deriv (fun y : ℝ => p.eval y) x) =
      fun x => (derivative p).eval x := by
    funext x
    exact (poly_hasDerivAt p x).deriv
  have hdiff : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, DifferentiableAt ℝ (fun y : ℝ => p.eval y) x := by
    intro x _
    exact (poly_hasDerivAt p x).differentiableAt
  have hint : IntervalIntegrable (fun x : ℝ => deriv (fun y : ℝ => p.eval y) x) volume (-1) 1 := by
    rw [hderiv]
    exact intervalIntegrable_poly (derivative p)
  have h := intervalIntegral.integral_deriv_eq_sub (a := (-1 : ℝ)) (b := 1) hdiff hint
  rw [hderiv] at h
  exact h

lemma intPoly_mul_derivative (p q : Polynomial ℝ) :
    intPoly (p * derivative q) =
      p.eval 1 * q.eval 1 - p.eval (-1) * q.eval (-1) - intPoly (derivative p * q) := by
  have htot := intPoly_derivative (p * q)
  rw [derivative_mul] at htot
  have hadd : intPoly (derivative p * q + p * derivative q) =
      intPoly (derivative p * q) + intPoly (p * derivative q) := by
    unfold intPoly
    simp only [eval_add]
    rw [intervalIntegral.integral_add (intervalIntegrable_poly _) (intervalIntegrable_poly _)]
  rw [hadd] at htot
  have he1 : (p * q).eval 1 = p.eval 1 * q.eval 1 := by simp
  have hem1 : (p * q).eval (-1) = p.eval (-1) * q.eval (-1) := by simp
  rw [he1, hem1] at htot
  linarith

lemma derivative_iterate_eq_factorial_smul_hasseDeriv (n : ℕ) (f : Polynomial ℝ) :
    (derivative^[n]) f = C (((n.factorial : ℕ) : ℝ)) * hasseDeriv n f := by
  have h := congrFun (factorial_smul_hasseDeriv (R := ℝ) n) f
  rw [← h]
  change ((n.factorial : ℕ) • hasseDeriv n f) =
    C (((n.factorial : ℕ) : ℝ)) * hasseDeriv n f
  rw [nsmul_eq_mul]
  rw [show ((n.factorial : ℕ) : Polynomial ℝ) = C (((n.factorial : ℕ) : ℝ)) from
    (C_eq_natCast (R := ℝ) n.factorial).symm]

lemma iterate_derivative_fpoly_eval_one_of_lt {n j : ℕ} (hj : j < n) :
    ((derivative^[j]) (fpoly n)).eval 1 = 0 := by
  rw [derivative_iterate_eq_factorial_smul_hasseDeriv]
  simp only [eval_mul, eval_C]
  rw [hasseDeriv_eval_one_of_lt hj]
  ring

lemma iterate_derivative_fpoly_eval_neg_one_of_lt {n j : ℕ} (hj : j < n) :
    ((derivative^[j]) (fpoly n)).eval (-1) = 0 := by
  rw [derivative_iterate_eq_factorial_smul_hasseDeriv]
  simp only [eval_mul, eval_C]
  rw [hasseDeriv_eval_neg_one_of_lt hj]
  ring

lemma intPoly_iterate_derivative_mul (f : Polynomial ℝ) (n : ℕ)
    (hvan : ∀ j < n, ((derivative^[j]) f).eval 1 = 0 ∧
      ((derivative^[j]) f).eval (-1) = 0)
    (g : Polynomial ℝ) :
    intPoly ((derivative^[n]) f * g) =
      (-1 : ℝ) ^ n * intPoly (f * (derivative^[n]) g) := by
  induction n generalizing g with
  | zero =>
      simp [intPoly]
  | succ m ih =>
      have hstep : (derivative^[m + 1]) f = derivative ((derivative^[m]) f) := by
        rw [Function.iterate_succ_apply']
      rw [hstep]
      have hpart := intPoly_mul_derivative ((derivative^[m]) f) g
      -- boundary terms vanish
      have hb1 : ((derivative^[m]) f).eval 1 = 0 := (hvan m (by omega)).1
      have hb2 : ((derivative^[m]) f).eval (-1) = 0 := (hvan m (by omega)).2
      rw [hb1, hb2] at hpart
      have hpart' : intPoly (derivative ((derivative^[m]) f) * g) =
          - intPoly ((derivative^[m]) f * derivative g) := by
        linarith
      rw [hpart']
      have hvan' : ∀ j < m, ((derivative^[j]) f).eval 1 = 0 ∧
          ((derivative^[j]) f).eval (-1) = 0 := by
        intro j hj
        exact hvan j (by omega)
      have hih := ih hvan' (derivative g)
      have hiter : (derivative^[m]) (derivative g) = (derivative^[m + 1]) g := by
        rw [Function.iterate_succ_apply]
      rw [hiter] at hih
      rw [hih]
      have hpow : (-1 : ℝ) ^ (m + 1) = - (-1 : ℝ) ^ m := by ring
      rw [hpow, neg_mul]

lemma leadingCoeff_fpoly (n : ℕ) : (fpoly n).leadingCoeff = 1 := by
  unfold fpoly
  have hp : ((X : Polynomial ℝ) ^ 2 - 1) = X ^ 2 - C 1 := by rw [map_one]
  have hlc : ((X : Polynomial ℝ) ^ 2 - 1).leadingCoeff = 1 := by
    rw [hp]
    exact leadingCoeff_X_pow_sub_C (R := ℝ) (n := 2) (by norm_num) (r := (1 : ℝ))
  have hne : (((X : Polynomial ℝ) ^ 2 - 1).leadingCoeff) ^ n ≠ 0 := by
    rw [hlc]
    norm_num
  rw [leadingCoeff_pow' (p := ((X : Polynomial ℝ) ^ 2 - 1)) (n := n) hne, hlc]
  norm_num

lemma coeff_fpoly_natDegree (n : ℕ) : (fpoly n).coeff (2 * n) = 1 := by
  have h := leadingCoeff_fpoly n
  rw [Polynomial.leadingCoeff, natDegree_fpoly] at h
  exact h

lemma hasseDeriv_eq_inv_factorial (n : ℕ) (f : Polynomial ℝ) :
    hasseDeriv n f = C ((((n.factorial : ℕ) : ℝ))⁻¹) * (derivative^[n]) f := by
  have h := derivative_iterate_eq_factorial_smul_hasseDeriv n f
  have hfac : (((n.factorial : ℕ) : ℝ)) ≠ 0 := by positivity
  calc hasseDeriv n f
      = C ((((n.factorial : ℕ) : ℝ))⁻¹) *
          (C ((((n.factorial : ℕ) : ℝ))) * hasseDeriv n f) := by
            rw [← mul_assoc, ← map_mul]
            have h1 : (((n.factorial : ℕ) : ℝ))⁻¹ * (((n.factorial : ℕ) : ℝ)) = 1 := by
              field_simp [hfac]
            rw [h1, map_one, one_mul]
    _ = C ((((n.factorial : ℕ) : ℝ))⁻¹) * (derivative^[n]) f := by
          rw [h]

lemma leg_eq_scalar (n : ℕ) :
    leg n = C ((((2 : ℝ) ^ n) * (((n.factorial : ℕ) : ℝ)))⁻¹) *
      (derivative^[n]) (fpoly n) := by
  unfold leg hpoly
  rw [hasseDeriv_eq_inv_factorial n (fpoly n)]
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hf : (((n.factorial : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [← mul_assoc, ← map_mul]
  congr 1
  field_simp [h2, hf]

lemma hvan_fpoly (n : ℕ) : ∀ j < n, ((derivative^[j]) (fpoly n)).eval 1 = 0 ∧
    ((derivative^[j]) (fpoly n)).eval (-1) = 0 := by
  intro j hj
  exact ⟨iterate_derivative_fpoly_eval_one_of_lt hj,
    iterate_derivative_fpoly_eval_neg_one_of_lt hj⟩

lemma intPoly_leg_mul_leg_eq_zero {m n : ℕ} (hmn : m < n) :
    intPoly (leg m * leg n) = 0 := by
  rw [leg_eq_scalar n]
  have hcomm : leg m * (C ((((2 : ℝ) ^ n) * (((n.factorial : ℕ) : ℝ)))⁻¹) *
      (derivative^[n]) (fpoly n)) =
      C ((((2 : ℝ) ^ n) * (((n.factorial : ℕ) : ℝ)))⁻¹) *
        (leg m * (derivative^[n]) (fpoly n)) := by ring
  rw [hcomm, intPoly_const_mul]
  have hcomm2 : leg m * (derivative^[n]) (fpoly n) =
      (derivative^[n]) (fpoly n) * leg m := by ring
  rw [hcomm2, intPoly_iterate_derivative_mul (fpoly n) n (hvan_fpoly n) (leg m)]
  have hz : (derivative^[n]) (leg m) = 0 := by
    apply Polynomial.iterate_derivative_eq_zero
    rw [natDegree_leg]
    exact hmn
  rw [hz]
  simp [intPoly]

lemma iterate_derivative_2n_fpoly (n : ℕ) :
    (derivative^[2 * n]) (fpoly n) = C (((2 * n).factorial : ℕ) : ℝ) := by
  ext m
  rw [coeff_iterate_derivative, coeff_C]
  by_cases hm : m = 0
  · subst m
    rw [zero_add, Nat.descFactorial_self]
    simp [coeff_fpoly_natDegree n]
  · simp only [hm, ite_false]
    have hdeg : (fpoly n).natDegree < m + 2 * n := by
      rw [natDegree_fpoly]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    simp

lemma derivative_one_sub_X_sq_pow (m : ℕ) :
    derivative ((1 - X ^ 2 : Polynomial ℝ) ^ m) =
      C (-(2 * (m : ℝ))) * X * (1 - X ^ 2) ^ (m - 1) := by
  rw [derivative_pow]
  have h : derivative ((1 - X ^ 2 : Polynomial ℝ)) = -C 2 * X := by
    rw [derivative_sub, derivative_one, derivative_X_pow]
    simp
  rw [h]
  have h2 : C ((m : ℝ)) * (-C 2) = C (-(2 * (m : ℝ))) := by
    rw [← map_neg, ← map_mul]
    congr 1
    ring
  calc C ((m : ℝ)) * (1 - X ^ 2) ^ (m - 1) * (-C 2 * X)
      = (C ((m : ℝ)) * (-C 2)) * (1 - X ^ 2) ^ (m - 1) * X := by ring
    _ = C (-(2 * (m : ℝ))) * (1 - X ^ 2) ^ (m - 1) * X := by rw [h2]
    _ = C (-(2 * (m : ℝ))) * X * (1 - X ^ 2) ^ (m - 1) := by ring

noncomputable def Isq (n : ℕ) : ℝ :=
  intPoly ((1 - X ^ 2 : Polynomial ℝ) ^ n)

lemma intPoly_fpoly (n : ℕ) : intPoly (fpoly n) = (-1 : ℝ) ^ n * Isq n := by
  unfold fpoly Isq
  have h : ((X : Polynomial ℝ) ^ 2 - 1) ^ n = C ((-1 : ℝ) ^ n) * (1 - X ^ 2) ^ n := by
    have h1 : ((X : Polynomial ℝ) ^ 2 - 1) = -((1 - X ^ 2 : Polynomial ℝ)) := by ring
    rw [h1, neg_pow]
    have hm1 : (-1 : Polynomial ℝ) = C (-1 : ℝ) := by
      rw [show ((-1 : ℝ)) = -(1 : ℝ) by norm_num, map_neg, map_one]
    rw [hm1, ← map_pow]
  rw [h, intPoly_const_mul]

lemma intPoly_sub (p q : Polynomial ℝ) :
    intPoly (p - q) = intPoly p - intPoly q := by
  rw [sub_eq_add_neg, intPoly_add, intPoly_neg, sub_eq_add_neg]

lemma Isq_succ (n : ℕ) :
    Isq (n + 1) = Isq n * (2 * ((n : ℝ) + 1)) / (2 * (n : ℝ) + 3) := by
  let q : Polynomial ℝ := (1 - X ^ 2) ^ (n + 1)
  have hsplit : (1 - X ^ 2 : Polynomial ℝ) ^ (n + 1) =
      (1 - X ^ 2) ^ n - X ^ 2 * (1 - X ^ 2) ^ n := by
    rw [pow_succ]
    ring
  have hIsq : Isq (n + 1) = Isq n - intPoly (X ^ 2 * (1 - X ^ 2) ^ n) := by
    unfold Isq
    rw [hsplit, intPoly_sub]
  have hqeval1 : q.eval 1 = 0 := by
    dsimp [q]; simp
  have hqevalm1 : q.eval (-1) = 0 := by
    dsimp [q]; simp
  have h1 := intPoly_mul_derivative (X : Polynomial ℝ) q
  rw [hqeval1, hqevalm1] at h1
  have hderX : derivative (X : Polynomial ℝ) = 1 := derivative_X
  rw [hderX] at h1
  have hone : (1 : Polynomial ℝ) * q = q := one_mul q
  rw [hone] at h1
  have hqint : intPoly q = Isq (n + 1) := rfl
  rw [hqint] at h1
  -- rewrite derivative q
  have hder : derivative q = C (-(2 * ((n + 1 : ℕ) : ℝ))) * X * (1 - X ^ 2) ^ n := by
    dsimp [q]
    rw [show derivative ((1 - X ^ 2 : Polynomial ℝ) ^ (n + 1)) =
        C (-(2 * ((n + 1 : ℕ) : ℝ))) * X * (1 - X ^ 2) ^ (n + 1 - 1) from
      derivative_one_sub_X_sq_pow (n + 1)]
    rw [show n + 1 - 1 = n by omega]
  rw [hder] at h1
  have hrearr : (X : Polynomial ℝ) * (C (-(2 * ((n + 1 : ℕ) : ℝ))) * X * (1 - X ^ 2) ^ n) =
      C (-(2 * (((n : ℝ) + 1)))) * (X ^ 2 * (1 - X ^ 2) ^ n) := by
    push_cast
    ring
  rw [hrearr, intPoly_const_mul] at h1
  -- h1 : -(2(n+1)) * J = - Isq(n+1)
  have hJ : (2 * ((n : ℝ) + 1)) * intPoly (X ^ 2 * (1 - X ^ 2) ^ n) = Isq (n + 1) := by
    linarith
  -- hIsq : Isq(n+1)=Isq n - J
  have h2n3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp [h2n3]
  nlinarith [hIsq, hJ]

lemma Isq_closed (n : ℕ) :
    Isq n = (2 : ℝ) ^ (2 * n + 1) * (((n.factorial : ℕ) : ℝ)) ^ 2 /
      (((2 * n + 1).factorial : ℕ) : ℝ) := by
  induction n with
  | zero =>
      rw [Isq]
      have h : (1 - X ^ 2 : Polynomial ℝ) ^ 0 = 1 := pow_zero _
      rw [h]
      unfold intPoly
      simp
      norm_num
  | succ n ih =>
      rw [Isq_succ, ih]
      have hpow : (2 : ℝ) ^ (2 * (n + 1) + 1) =
          (2 : ℝ) ^ (2 * n + 1) * 4 := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
        norm_num
      rw [hpow]
      have hfac1 : (((n + 1).factorial : ℕ) : ℝ) =
          ((n : ℝ) + 1) * ((n.factorial : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfac2 : (((2 * (n + 1) + 1).factorial : ℕ) : ℝ) =
          (2 * (n : ℝ) + 3) * ((2 * n + 1).factorial : ℕ) * (2 * (n : ℝ) + 2) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]
        rw [show (2 * n + 1) + 2 = ((2 * n + 1) + 1) + 1 by omega]
        rw [Nat.factorial_succ ((2 * n + 1) + 1), Nat.factorial_succ (2 * n + 1)]
        push_cast
        ring
      rw [hfac1, hfac2]
      have hf1 : (((2 * n + 1).factorial : ℕ) : ℝ) ≠ 0 := by
        have hpos : (0 : ℝ) < (((2 * n + 1).factorial : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_pos (2 * n + 1)
        exact hpos.ne'
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hn2 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      have hn3 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hf1, hn1, hn2, hn3]
      ring

lemma neg_one_pow_mul_self (n : ℕ) :
    ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
  rw [← pow_add, show n + n = 2 * n by omega, pow_mul]
  norm_num

lemma intPoly_leg_sq (n : ℕ) :
    intPoly (leg n * leg n) = 2 / (2 * (n : ℝ) + 1) := by
  let c : ℝ := (((2 : ℝ) ^ n) * (((n.factorial : ℕ) : ℝ)))⁻¹
  let D : Polynomial ℝ := (derivative^[n]) (fpoly n)
  have hleg : leg n = C c * D := by
    dsimp [c, D]
    exact leg_eq_scalar n
  have hsq : leg n * leg n = C (c ^ 2) * (D * D) := by
    rw [hleg]
    have hC : C c * C c = C (c ^ 2) := by
      rw [← map_mul, sq]
    calc (C c * D) * (C c * D) = (C c * C c) * (D * D) := by ring
      _ = C (c ^ 2) * (D * D) := by rw [hC]
  rw [hsq, intPoly_const_mul]
  have hDD : intPoly (D * D) = (((2 * n).factorial : ℕ) : ℝ) * Isq n := by
    have h := intPoly_iterate_derivative_mul (fpoly n) n (hvan_fpoly n) D
    have hiter : (derivative^[n]) D = (derivative^[2 * n]) (fpoly n) := by
      dsimp [D]
      rw [show 2 * n = n + n by omega, Function.iterate_add_apply]
    rw [h, hiter, iterate_derivative_2n_fpoly n]
    have hcomm : fpoly n * C (((2 * n).factorial : ℕ) : ℝ) =
        C (((2 * n).factorial : ℕ) : ℝ) * fpoly n := mul_comm _ _
    rw [hcomm, intPoly_const_mul, intPoly_fpoly]
    have hsq1 : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := neg_one_pow_mul_self n
    have hre : ((-1 : ℝ) ^ n) * ((((2 * n).factorial : ℕ) : ℝ) *
        (((-1 : ℝ) ^ n) * Isq n)) = ((((2 * n).factorial : ℕ) : ℝ) * Isq n) *
          (((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n)) := by ring
    rw [hre, hsq1, mul_one]
  rw [hDD, Isq_closed n]
  -- algebra
  have hc2 : c ^ 2 = ((((2 : ℝ) ^ n) ^ 2) * ((((n.factorial : ℕ) : ℝ)) ^ 2))⁻¹ := by
    dsimp [c]
    rw [inv_pow, mul_pow]
  rw [hc2]
  have hpow : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow]
  have hfac1 : (((2 * n + 1).factorial : ℕ) : ℝ) =
      (2 * (n : ℝ) + 1) * (((2 * n).factorial : ℕ) : ℝ) := by
    rw [show 2 * n + 1 = (2 * n) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  rw [hfac1]
  have hf2 : (((2 * n).factorial : ℕ) : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (((2 * n).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * n)
    exact hpos.ne'
  have hnf : (((n.factorial : ℕ) : ℝ)) ≠ 0 := by
    have hpos : (0 : ℝ) < (((n.factorial : ℕ) : ℝ)) := by
      exact_mod_cast Nat.factorial_pos n
    exact hpos.ne'
  have hpow2 : ((2 : ℝ) ^ (2 * n)) ≠ 0 := by positivity
  have hn1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hf2, hnf, hpow2, hn1]
  ring

lemma exists_leg_expansion (P : Polynomial ℝ) (n : ℕ) (hP : P.natDegree ≤ n) :
    ∃ c : Fin (n + 1) → ℝ, P = ∑ k : Fin (n + 1), C (c k) * leg k.val := by
  induction n generalizing P with
  | zero =>
      refine ⟨fun _ => P.coeff 0, ?_⟩
      rw [eq_C_of_natDegree_le_zero hP]
      simp [leg_zero]
  | succ n ih =>
      by_cases hle : P.natDegree ≤ n
      · obtain ⟨c, hc⟩ := ih P hle
        refine ⟨fun k => if h : k.val < n + 1 then c ⟨k.val, h⟩ else 0, ?_⟩
        rw [hc]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        have h0 : (fun k : Fin (n + 2) =>
            if h : k.val < n + 1 then c ⟨k.val, h⟩ else 0) (Fin.last (n + 1)) = 0 := by
          simp [Fin.val_last]
        rw [h0]
        simp only [Fin.val_last, map_zero, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro k hk
        have hlt : k.val < n + 1 := k.isLt
        simp [hlt]
      · have hnat : P.natDegree = n + 1 := by omega
        have hPne : P ≠ 0 := by
          intro h0
          rw [h0, natDegree_zero] at hle
          omega
        let a : ℝ := P.leadingCoeff / (leg (n + 1)).leadingCoeff
        let Q : Polynomial ℝ := P - C a * leg (n + 1)
        have hlc_leg : (leg (n + 1)).leadingCoeff ≠ 0 :=
          leadingCoeff_ne_zero.mpr (leg_ne_zero (n + 1))
        have ha : a ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hPne) hlc_leg
        have hdegP : P.degree = (n + 1 : ℕ) := by
          rw [degree_eq_natDegree hPne, hnat]
        have hqne : C a * leg (n + 1) ≠ 0 :=
          mul_ne_zero (by simp [ha]) (leg_ne_zero (n + 1))
        have hdegq : (C a * leg (n + 1)).degree = (n + 1 : ℕ) := by
          rw [degree_eq_natDegree hqne,
            natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ha), natDegree_leg]
        have hlcq : (C a * leg (n + 1)).leadingCoeff = P.leadingCoeff := by
          rw [leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ha)]
          dsimp [a]
          field_simp [hlc_leg]
        have hlt : Q.degree < P.degree := by
          dsimp [Q]
          apply degree_sub_lt_left
          · rw [hdegP, hdegq]
          · exact hPne
          · exact hlcq.symm
        have hQnat : Q.natDegree ≤ n := by
          by_cases hQ0 : Q = 0
          · rw [hQ0, natDegree_zero]; omega
          · have hdegQlt : Q.degree < (n + 1 : ℕ) := by
              rw [← hdegP]; exact hlt
            have := (natDegree_lt_iff_degree_lt hQ0).mpr hdegQlt
            omega
        obtain ⟨c, hc⟩ := ih Q hQnat
        refine ⟨fun k => if h : k.val < n + 1 then c ⟨k.val, h⟩ else a, ?_⟩
        have hPsplit : P = Q + C a * leg (n + 1) := by
          dsimp [Q]; ring
        rw [hPsplit, hc]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        have hsum : (∑ k : Fin (n + 1), C ((fun k : Fin (n + 2) =>
            if h : k.val < n + 1 then c ⟨k.val, h⟩ else a) k.castSucc) *
              leg k.castSucc.val) =
            ∑ k : Fin (n + 1), C (c k) * leg k.val := by
          apply Finset.sum_congr rfl
          intro k hk
          have hlt : k.val < n + 1 := k.isLt
          simp [hlt]
        rw [hsum]
        have hlast : (fun k : Fin (n + 2) =>
            if h : k.val < n + 1 then c ⟨k.val, h⟩ else a) (Fin.last (n + 1)) = a := by
          simp [Fin.val_last]
        rw [hlast]
        simp only [Fin.val_last]

lemma intPoly_zero : intPoly 0 = 0 := by
  unfold intPoly
  simp

lemma intPoly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    intPoly (∑ i ∈ s, f i) = ∑ i ∈ s, intPoly (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intPoly_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, intPoly_add, ih]

lemma intPoly_leg_mul_leg (j k : ℕ) :
    intPoly (leg j * leg k) =
      if j = k then 2 / (2 * (j : ℝ) + 1) else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    exact intPoly_leg_sq j
  · simp only [hjk, ite_false]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact intPoly_leg_mul_leg_eq_zero hlt
    · rw [mul_comm]
      exact intPoly_leg_mul_leg_eq_zero hgt

lemma intPoly_const_mul_leg_pair (a b : ℝ) (j k : ℕ) :
    intPoly ((C a * leg j) * (C b * leg k)) =
      a * b * intPoly (leg j * leg k) := by
  have h : (C a * leg j) * (C b * leg k) = C (a * b) * (leg j * leg k) := by
    have hC : C a * C b = C (a * b) := by rw [← map_mul]
    calc (C a * leg j) * (C b * leg k) = (C a * C b) * (leg j * leg k) := by ring
      _ = C (a * b) * (leg j * leg k) := by rw [hC]
  rw [h, intPoly_const_mul]

lemma intPoly_sq_expansion (n : ℕ) (c : Fin (n + 1) → ℝ) :
    intPoly ((∑ k : Fin (n + 1), C (c k) * leg k.val) *
        (∑ k : Fin (n + 1), C (c k) * leg k.val)) =
      ∑ k : Fin (n + 1), (c k) ^ 2 * (2 / (2 * (k.val : ℝ) + 1)) := by
  rw [Finset.sum_mul_sum]
  rw [intPoly_sum]
  have hinner : ∀ j : Fin (n + 1),
      intPoly (∑ k : Fin (n + 1), (C (c j) * leg j.val) * (C (c k) * leg k.val)) =
        ∑ k : Fin (n + 1), (c j) * (c k) *
          (if j.val = k.val then 2 / (2 * (j.val : ℝ) + 1) else 0) := by
    intro j
    rw [intPoly_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intPoly_const_mul_leg_pair, intPoly_leg_mul_leg]
  rw [Finset.sum_congr rfl (fun j _ => hinner j)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single k]
  · simp only [ite_true]
    ring
  · intro j hj hjk
    have hne : j.val ≠ k.val := by
      intro h
      exact hjk (Fin.ext h)
    simp [hne]
  · intro hknot
    simp at hknot

lemma intPoly_sq_nonneg (P : Polynomial ℝ) : 0 ≤ intPoly (P * P) := by
  unfold intPoly
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro y _
  simp only [eval_mul]
  exact mul_self_nonneg _

lemma abs_eval_le_of_l2_expansion (n : ℕ) (P : Polynomial ℝ) (hP : P.natDegree ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |P.eval x| ≤ ((n : ℝ) + 1) * Real.sqrt (intPoly (P * P)) := by
  obtain ⟨c, hc⟩ := exists_leg_expansion P n hP
  have hS : intPoly (P * P) =
      ∑ k : Fin (n + 1), (c k) ^ 2 * (2 / (2 * (k.val : ℝ) + 1)) := by
    rw [hc]
    exact intPoly_sq_expansion n c
  have hSnonneg : 0 ≤ intPoly (P * P) := intPoly_sq_nonneg P
  -- pointwise bound
  have hpoint : |P.eval x| ≤ ∑ k : Fin (n + 1), |c k| := by
    rw [hc]
    rw [Polynomial.eval_finsetSum]
    simp only [eval_mul, eval_C]
    calc |∑ k : Fin (n + 1), c k * (leg k.val).eval x|
        ≤ ∑ k : Fin (n + 1), |c k * (leg k.val).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (n + 1), |c k| := by
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul]
          have hleg := abs_leg_eval_le_one k.val hx
          exact mul_le_of_le_one_right (abs_nonneg _) hleg
      _ = ∑ k : Fin (n + 1), |c k| := rfl
  -- Cauchy-Schwarz
  let a : Fin (n + 1) → ℝ := fun k => |c k| * Real.sqrt (2 / (2 * (k.val : ℝ) + 1))
  let b : Fin (n + 1) → ℝ := fun k => Real.sqrt ((2 * (k.val : ℝ) + 1) / 2)
  have hab : ∀ k : Fin (n + 1), a k * b k = |c k| := by
    intro k
    dsimp [a, b]
    have h1 : (0 : ℝ) ≤ 2 / (2 * (k.val : ℝ) + 1) := by positivity
    have h2 : 2 / (2 * (k.val : ℝ) + 1) * ((2 * (k.val : ℝ) + 1) / 2) = 1 := by
      have hk : (2 * (k.val : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk]
    rw [mul_assoc, ← Real.sqrt_mul h1, h2, Real.sqrt_one, mul_one]
  have hcs : (∑ k : Fin (n + 1), |c k|) ^ 2 ≤
      (∑ k : Fin (n + 1), (a k) ^ 2) * (∑ k : Fin (n + 1), (b k) ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    simpa [hab] using this
  have ha2 : ∑ k : Fin (n + 1), (a k) ^ 2 =
      ∑ k : Fin (n + 1), (c k) ^ 2 * (2 / (2 * (k.val : ℝ) + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 / (2 * (k.val : ℝ) + 1))]
    rw [sq_abs]
  have hb2 : ∑ k : Fin (n + 1), (b k) ^ 2 = ((n : ℝ) + 1) ^ 2 / 2 := by
    have hbterm : ∀ k : Fin (n + 1), (b k) ^ 2 = ((2 * (k.val : ℝ) + 1) / 2) := by
      intro k
      dsimp [b]
      rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ (2 * (k.val : ℝ) + 1) / 2)]
    rw [Finset.sum_congr rfl (fun k _ => hbterm k)]
    have hsum : ∑ k : Fin (n + 1), ((2 * (k.val : ℝ) + 1) / 2) =
        (∑ k : Fin (n + 1), ((k.val : ℝ) + 1 / 2)) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [hsum]
    rw [Finset.sum_add_distrib]
    have hsum_val : ∑ k : Fin (n + 1), (k.val : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) (n + 1)]
      have hcast : ∑ i ∈ Finset.range (n + 1), (i : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 := by
        induction (n + 1) with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
      rw [hcast]
      push_cast
      ring
    rw [hsum_val]
    have hconst : ∑ k : Fin (n + 1), ((1 : ℝ) / 2) = ((n : ℝ) + 1) / 2 := by
      simp
      ring
    rw [hconst]
    ring
  have hbound_sq : (∑ k : Fin (n + 1), |c k|) ^ 2 ≤
      ((n : ℝ) + 1) ^ 2 * intPoly (P * P) := by
    have hcs' := hcs
    rw [ha2, hb2] at hcs'
    rw [hS]
    have hprod_nonneg : 0 ≤ ∑ k : Fin (n + 1), (c k) ^ 2 * (2 / (2 * (k.val : ℝ) + 1)) := by
      apply Finset.sum_nonneg
      intro k hk
      positivity
    nlinarith [hcs', hprod_nonneg]
  have hpoint_nonneg : 0 ≤ |P.eval x| := abs_nonneg _
  have hRHS_nonneg : 0 ≤ ((n : ℝ) + 1) * Real.sqrt (intPoly (P * P)) := by
    apply mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hsq_le : (|P.eval x|) ^ 2 ≤ (((n : ℝ) + 1) * Real.sqrt (intPoly (P * P))) ^ 2 := by
    have h1 : (|P.eval x|) ^ 2 ≤ (∑ k : Fin (n + 1), |c k|) ^ 2 := by
      exact pow_le_pow_left₀ hpoint_nonneg hpoint 2
    have h2 : (((n : ℝ) + 1) * Real.sqrt (intPoly (P * P))) ^ 2 =
        ((n : ℝ) + 1) ^ 2 * intPoly (P * P) := by
      rw [mul_pow, Real.sq_sqrt hSnonneg]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq hpoint_nonneg, Real.sqrt_sq hRHS_nonneg] at hsqrt

end CD005Legendre

