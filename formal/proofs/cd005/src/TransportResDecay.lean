import UniformDichotomy
import DichotomyLower
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar
open CD005ScalarEnvelope CD005Envelope

namespace CD005ScalarEnvelope

lemma eventually_const_mul_poly_pow_exp_le {a r C ε : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hε : 0 < ε) (hlt : a * Real.exp r < 1) :
    ∀ᶠ n : ℕ in atTop,
      C * ((n : ℝ) + 2) * a ^ (n + 1) * Real.exp (((n : ℝ) + 2) * r) ≤ ε := by
  let q : ℝ := a * Real.exp r
  have hq0 : 0 ≤ q := mul_nonneg ha (Real.exp_pos r).le
  have hq1 : q < 1 := hlt
  have hT := tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq1
  have hT' : Tendsto (fun n : ℕ => (n : ℝ) * q ^ n) atTop (𝓝 0) := by
    simpa using hT
  have hT2 : Tendsto (fun n : ℕ =>
      (2 * C * a * Real.exp (2 * r)) * ((n : ℝ) * q ^ n)) atTop (𝓝 0) := by
    have := hT'.const_mul (2 * C * a * Real.exp (2 * r))
    simpa using this
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (2 * C * a * Real.exp (2 * r)) * ((n : ℝ) * q ^ n) < ε := by
    have := hT2.eventually_lt tendsto_const_nhds hε
    simpa using this
  filter_upwards [hsmall, Filter.eventually_ge_atTop (2 : ℕ)] with n hn hge
  have hqpow : q ^ n = a ^ n * Real.exp ((n : ℝ) * r) := by
    dsimp only [q]
    rw [mul_pow, ← Real.exp_nat_mul]
  have hExpSplit : Real.exp (((n : ℝ) + 2) * r) =
      Real.exp ((n : ℝ) * r) * Real.exp (2 * r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hLHS : C * ((n : ℝ) + 2) * a ^ (n + 1) *
      Real.exp (((n : ℝ) + 2) * r) =
      (C * a * Real.exp (2 * r)) * ((n : ℝ) + 2) * q ^ n := by
    rw [hqpow, hExpSplit, pow_succ]
    ring
  have hnc : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
  have hfactor_nonneg : 0 ≤ C * a * Real.exp (2 * r) := by positivity
  have hstep1 : (C * a * Real.exp (2 * r)) * ((n : ℝ) + 2) * q ^ n ≤
      (2 * C * a * Real.exp (2 * r)) * ((n : ℝ) * q ^ n) := by
    have hqnn : 0 ≤ q ^ n := pow_nonneg hq0 n
    have hcoef : C * a * Real.exp (2 * r) * ((n : ℝ) + 2) ≤
        2 * C * a * Real.exp (2 * r) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) + 2 ≤ 2 * (n : ℝ))
        hfactor_nonneg
      nlinarith
    have := mul_le_mul_of_nonneg_right hcoef hqnn
    linarith
  have hfinal : C * ((n : ℝ) + 2) * a ^ (n + 1) *
      Real.exp (((n : ℝ) + 2) * r) ≤ ε := by
    rw [hLHS]
    exact hstep1.trans hn.le
  exact hfinal

lemma transportRes_eventually_dominated {s J δ C2 : ℝ}
    (hs0 : 0 < s) (hs8 : s < 1 / 8) (hC2 : 0 < C2) (_hδ : 0 < δ)
    (hy : yBandMax s / 2 * Real.exp (J + δ) < 1)
    (hpole : poleRz (R s) * Real.exp (J + δ) < 1) :
    ∀ᶠ n : ℕ in atTop,
      C2 * ((n : ℝ) + 2) * transportRes s n *
        Real.exp (((n : ℝ) + 2) * (J + δ)) ≤ 1 / 2 := by
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  have hzspos : 0 < zScale s := zScale_pos hs0 hs8
  have hbpos : 0 < poleRz (R s) := poleRz_pos hR1
  have hsqrtpos : 0 < Real.sqrt ((R s) ^ 2 - 1) := sqrt_sq_sub_one_pos hR1
  have hRm1pos : 0 < R s - 1 := by linarith
  have hyb_nonneg : 0 ≤ yBandMax s / 2 := by
    rw [yBandMax_eq hs0 hs8]
    have hcos := Real.cos_le_one (π / 8 + π * s)
    linarith
  let a : ℝ := yBandMax s / 2
  let b : ℝ := poleRz (R s)
  let Bcoef : ℝ := (3072 / zScale s) *
    ((1 + poleRz (R s)) /
      (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1)))
  have hBcoef_nonneg : 0 ≤ Bcoef := by
    dsimp only [Bcoef]
    have hnum : 0 ≤ 1 + poleRz (R s) := by linarith
    have hdenpos : 0 < Real.sqrt ((R s) ^ 2 - 1) * (R s - 1) :=
      mul_pos hsqrtpos hRm1pos
    exact mul_nonneg (by positivity) (div_nonneg hnum hdenpos.le)
  have hbase_a : 0 ≤ a := by simpa only [a] using hyb_nonneg
  have hbase_b : 0 ≤ b := by simpa only [b] using hbpos.le
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.mp
    (eventually_const_mul_poly_pow_exp_le (a := a) (r := J + δ)
      (C := C2 * (308000 / 3 : ℝ)) (ε := 1 / 4)
      hbase_a (by positivity) (by norm_num) (by simpa [a] using hy))
  obtain ⟨n2, hn2⟩ := Filter.eventually_atTop.mp
    (eventually_const_mul_poly_pow_exp_le (a := b) (r := J + δ)
      (C := C2 * Bcoef) (ε := 1 / 4)
      hbase_b (by positivity) (by norm_num) (by simpa [b] using hpole))
  refine Filter.eventually_atTop.mpr ⟨max n1 n2, ?_⟩
  intro n hn
  have h1 := hn1 n (le_of_max_le_left hn)
  have h2 := hn2 n (le_of_max_le_right hn)
  have htr : transportRes s n =
      (308000 / 3 : ℝ) * a ^ (n + 1) + Bcoef * b ^ (n + 1) := by
    unfold transportRes
    dsimp only [a, b, Bcoef]
    ring
  have hEq : C2 * ((n : ℝ) + 2) * transportRes s n *
      Real.exp (((n : ℝ) + 2) * (J + δ)) =
      C2 * ((n : ℝ) + 2) * (308000 / 3 : ℝ) * a ^ (n + 1) *
          Real.exp (((n : ℝ) + 2) * (J + δ)) +
        C2 * ((n : ℝ) + 2) * Bcoef * b ^ (n + 1) *
          Real.exp (((n : ℝ) + 2) * (J + δ)) := by
    rw [htr]
    ring
  rw [hEq]
  have h1' : C2 * ((n : ℝ) + 2) * (308000 / 3 : ℝ) * a ^ (n + 1) *
      Real.exp (((n : ℝ) + 2) * (J + δ)) ≤ 1 / 4 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  have h2' : C2 * ((n : ℝ) + 2) * Bcoef * b ^ (n + 1) *
      Real.exp (((n : ℝ) + 2) * (J + δ)) ≤ 1 / 4 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using h2
  linarith

end CD005ScalarEnvelope
