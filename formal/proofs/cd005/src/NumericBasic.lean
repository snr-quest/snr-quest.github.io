import Elementary
import ScalarArith
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Scalar

/-! ## Rational interval evaluation of `sin` and `cos` -/

def sinPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

def sinErr (n : ℕ) (x : ℝ) : ℝ := x ^ (2 * n + 1) / ((2 * n).factorial : ℝ)

def cosPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

def cosErr (n : ℕ) (x : ℝ) : ℝ := x ^ (2 * n + 2) / ((2 * n + 1).factorial : ℝ)

lemma sin_interval_bounds {l u x : ℝ} (hl : 0 ≤ l) (hxl : l ≤ x) (hxu : x ≤ u)
    (hu : u ≤ π / 2) (n : ℕ) :
    sinPoly n l - sinErr n l ≤ Real.sin x ∧ Real.sin x ≤ sinPoly n u + sinErr n u := by
  have hx0 : 0 ≤ x := le_trans hl hxl
  have hxhalf : x ≤ π / 2 := le_trans hxu hu
  have hpi : 0 < π := Real.pi_pos
  constructor
  · rcases eq_or_lt_of_le hl with hl0 | hlpos
    · rw [← hl0]
      have hS0 : sinPoly n 0 = 0 := by
        unfold sinPoly
        apply Finset.sum_eq_zero
        intro k hk
        have hne : 2 * k + 1 ≠ 0 := by omega
        rw [zero_pow hne, mul_zero, zero_div]
      have hE0 : sinErr n 0 = 0 := by
        unfold sinErr
        have hne : 2 * n + 1 ≠ 0 := by omega
        rw [zero_pow hne, zero_div]
      rw [hS0, hE0, sub_zero]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
    · have hsin_l : Real.sin l ≤ Real.sin x :=
        Real.monotoneOn_sin ⟨by linarith, le_trans hxl hxhalf⟩
          ⟨by linarith, hxhalf⟩ hxl
      have hb := sin_taylor_bound n hlpos
      rw [abs_le] at hb
      have hb1 : -(sinErr n l) ≤ Real.sin l - sinPoly n l := hb.1
      linarith [hb1, hsin_l]
  · rcases eq_or_lt_of_le (show 0 ≤ u from le_trans hx0 hxu) with hu0 | hupos
    · have hxzero : x = 0 := le_antisymm (by linarith) hx0
      rw [hxzero, ← hu0]
      have hS0 : sinPoly n 0 = 0 := by
        unfold sinPoly
        apply Finset.sum_eq_zero
        intro k hk
        have hne : 2 * k + 1 ≠ 0 := by omega
        rw [zero_pow hne, mul_zero, zero_div]
      have hE0 : sinErr n 0 = 0 := by
        unfold sinErr
        have hne : 2 * n + 1 ≠ 0 := by omega
        rw [zero_pow hne, zero_div]
      rw [hS0, hE0, add_zero, Real.sin_zero]
    · have hsin_u : Real.sin x ≤ Real.sin u :=
        Real.monotoneOn_sin ⟨by linarith, hxhalf⟩
          ⟨by linarith, hu⟩ hxu
      have hb := sin_taylor_bound n hupos
      rw [abs_le] at hb
      have hb2 : Real.sin u - sinPoly n u ≤ sinErr n u := hb.2
      linarith [hb2, hsin_u]

lemma cos_interval_bounds {l u x : ℝ} (hl : 0 ≤ l) (hxl : l ≤ x) (hxu : x ≤ u)
    (hu : u ≤ π / 2) (n : ℕ) :
    cosPoly n u - cosErr n u ≤ Real.cos x ∧ Real.cos x ≤ cosPoly n l + cosErr n l := by
  have hx0 : 0 ≤ x := le_trans hl hxl
  have hxhalf : x ≤ π / 2 := le_trans hxu hu
  have hpi : 0 < π := Real.pi_pos
  have hxpi : x ≤ π := by linarith
  have hupi : u ≤ π := by linarith
  constructor
  · rcases eq_or_lt_of_le (show 0 ≤ u from le_trans hx0 hxu) with hu0 | hupos
    · have hxzero : x = 0 := le_antisymm (by linarith) hx0
      rw [hxzero, ← hu0]
      have hP0 : cosPoly n 0 = 1 := by
        unfold cosPoly
        rw [Finset.sum_range_succ']
        simp
      have hE0 : cosErr n 0 = 0 := by
        unfold cosErr
        have hne : 2 * n + 2 ≠ 0 := by omega
        rw [zero_pow hne, zero_div]
      rw [hP0, hE0, sub_zero, Real.cos_zero]
    · have hmem_x : x ∈ Set.Icc (0 : ℝ) π := ⟨hx0, hxpi⟩
      have hmem_u : u ∈ Set.Icc (0 : ℝ) π := ⟨le_of_lt hupos, hupi⟩
      have hcos_u : Real.cos u ≤ Real.cos x := Real.antitoneOn_cos hmem_x hmem_u hxu
      have hb := cos_taylor_bound n hupos
      rw [abs_le] at hb
      have hb1 : -(cosErr n u) ≤ Real.cos u - cosPoly n u := hb.1
      linarith [hb1, hcos_u]
  · rcases eq_or_lt_of_le hl with hl0 | hlpos
    · rw [← hl0]
      have hP0 : cosPoly n 0 = 1 := by
        unfold cosPoly
        rw [Finset.sum_range_succ']
        simp
      have hE0 : cosErr n 0 = 0 := by
        unfold cosErr
        have hne : 2 * n + 2 ≠ 0 := by omega
        rw [zero_pow hne, zero_div]
      rw [hP0, hE0, add_zero]
      exact Real.cos_le_one x
    · have hmem_x : x ∈ Set.Icc (0 : ℝ) π := ⟨hx0, hxpi⟩
      have hmem_l : l ∈ Set.Icc (0 : ℝ) π := ⟨hlpos.le, by linarith⟩
      have hcos_l : Real.cos x ≤ Real.cos l := Real.antitoneOn_cos hmem_l hmem_x hxl
      have hb := cos_taylor_bound n hlpos
      rw [abs_le] at hb
      have hb2 : Real.cos l - cosPoly n l ≤ cosErr n l := hb.2
      linarith [hb2, hcos_l]

/-! ## Concrete certified enclosures -/

/-- `sin (π/8)` and `cos (π/8)` to 8 decimals. -/
lemma sin_cos_pi_div_eight_bounds :
    (38268342 : ℝ) / 100000000 < Real.sin (π / 8) ∧
      Real.sin (π / 8) < (38268344 : ℝ) / 100000000 ∧
      (92387953 : ℝ) / 100000000 < Real.cos (π / 8) ∧
      Real.cos (π / 8) < (92387954 : ℝ) / 100000000 := by
  have hpi := pi_bounds
  have hsin := sin_interval_bounds (l := (392699081 : ℝ) / 1000000000)
    (u := (392699082 : ℝ) / 1000000000) (x := π / 8)
    (by norm_num) (by linarith [hpi.1]) (by linarith [hpi.2])
    (by linarith [hpi.1]) 4
  have hcos := cos_interval_bounds (l := (392699081 : ℝ) / 1000000000)
    (u := (392699082 : ℝ) / 1000000000) (x := π / 8)
    (by norm_num) (by linarith [hpi.1]) (by linarith [hpi.2])
    (by linarith [hpi.1]) 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS : (38268342 : ℝ) / 100000000 <
        sinPoly 4 ((392699081 : ℝ) / 1000000000) - sinErr 4 ((392699081 : ℝ) / 1000000000) := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.1, hS]
  · have hS : sinPoly 4 ((392699082 : ℝ) / 1000000000) + sinErr 4 ((392699082 : ℝ) / 1000000000) <
        (38268344 : ℝ) / 100000000 := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.2, hS]
  · have hS : (92387953 : ℝ) / 100000000 <
        cosPoly 4 ((392699082 : ℝ) / 1000000000) - cosErr 4 ((392699082 : ℝ) / 1000000000) := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.1, hS]
  · have hS : cosPoly 4 ((392699081 : ℝ) / 1000000000) + cosErr 4 ((392699081 : ℝ) / 1000000000) <
        (92387954 : ℝ) / 100000000 := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.2, hS]

/-- `sin (π s)` and `cos (π s)` at the two window endpoints. -/
lemma sin_cos_pi_mul_sLo_bounds :
    (83156 : ℝ) / 1000000 < Real.sin (π * sLo) ∧
      Real.sin (π * sLo) < (83157 : ℝ) / 1000000 ∧
      (996536 : ℝ) / 1000000 < Real.cos (π * sLo) ∧
      Real.cos (π * sLo) < (996537 : ℝ) / 1000000 := by
  have hpi := pi_bounds
  have hs : sLo = 2650 / 100000 := rfl
  have hargl : (8325220 : ℝ) / 100000000 < π * sLo := by
    have h2 : (8325220 : ℝ) / 100000000 < (3141592653 : ℝ) / 1000000000 * sLo := by
      rw [hs]; norm_num
    have h3 : (3141592653 : ℝ) / 1000000000 * sLo ≤ π * sLo :=
      mul_le_mul_of_nonneg_right hpi.1.le (by rw [hs]; norm_num)
    linarith
  have hargu : π * sLo < (8325221 : ℝ) / 100000000 := by
    have h2 : (3141592654 : ℝ) / 1000000000 * sLo < (8325221 : ℝ) / 100000000 := by
      rw [hs]; norm_num
    have h3 : π * sLo < (3141592654 : ℝ) / 1000000000 * sLo :=
      mul_lt_mul_of_pos_right hpi.2 (by rw [hs]; norm_num)
    linarith
  have hsin := sin_interval_bounds (l := (8325220 : ℝ) / 100000000)
    (u := (8325221 : ℝ) / 100000000) (x := π * sLo)
    (by norm_num) hargl.le hargu.le (by linarith [hpi.1]) 4
  have hcos := cos_interval_bounds (l := (8325220 : ℝ) / 100000000)
    (u := (8325221 : ℝ) / 100000000) (x := π * sLo)
    (by norm_num) hargl.le hargu.le (by linarith [hpi.1]) 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS : (83156 : ℝ) / 1000000 <
        sinPoly 4 ((8325220 : ℝ) / 100000000) - sinErr 4 ((8325220 : ℝ) / 100000000) := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.1, hS]
  · have hS : sinPoly 4 ((8325221 : ℝ) / 100000000) + sinErr 4 ((8325221 : ℝ) / 100000000) <
        (83157 : ℝ) / 1000000 := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.2, hS]
  · have hS : (996536 : ℝ) / 1000000 <
        cosPoly 4 ((8325221 : ℝ) / 100000000) - cosErr 4 ((8325221 : ℝ) / 100000000) := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.1, hS]
  · have hS : cosPoly 4 ((8325220 : ℝ) / 100000000) + cosErr 4 ((8325220 : ℝ) / 100000000) <
        (996537 : ℝ) / 1000000 := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.2, hS]

lemma sin_cos_pi_mul_sHi_bounds :
    (83187 : ℝ) / 1000000 < Real.sin (π * sHi) ∧
      Real.sin (π * sHi) < (83188 : ℝ) / 1000000 ∧
      (996533 : ℝ) / 1000000 < Real.cos (π * sHi) ∧
      Real.cos (π * sHi) < (996534 : ℝ) / 1000000 := by
  have hpi := pi_bounds
  have hs : sHi = 2651 / 100000 := rfl
  have hargl : (8328362 : ℝ) / 100000000 < π * sHi := by
    have h2 : (8328362 : ℝ) / 100000000 < (3141592653 : ℝ) / 1000000000 * sHi := by
      rw [hs]; norm_num
    have h3 : (3141592653 : ℝ) / 1000000000 * sHi ≤ π * sHi :=
      mul_le_mul_of_nonneg_right hpi.1.le (by rw [hs]; norm_num)
    linarith
  have hargu : π * sHi < (8328363 : ℝ) / 100000000 := by
    have h2 : (3141592654 : ℝ) / 1000000000 * sHi < (8328363 : ℝ) / 100000000 := by
      rw [hs]; norm_num
    have h3 : π * sHi < (3141592654 : ℝ) / 1000000000 * sHi :=
      mul_lt_mul_of_pos_right hpi.2 (by rw [hs]; norm_num)
    linarith
  have hsin := sin_interval_bounds (l := (8328362 : ℝ) / 100000000)
    (u := (8328363 : ℝ) / 100000000) (x := π * sHi)
    (by norm_num) hargl.le hargu.le (by linarith [hpi.1]) 4
  have hcos := cos_interval_bounds (l := (8328362 : ℝ) / 100000000)
    (u := (8328363 : ℝ) / 100000000) (x := π * sHi)
    (by norm_num) hargl.le hargu.le (by linarith [hpi.1]) 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS : (83187 : ℝ) / 1000000 <
        sinPoly 4 ((8328362 : ℝ) / 100000000) - sinErr 4 ((8328362 : ℝ) / 100000000) := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.1, hS]
  · have hS : sinPoly 4 ((8328363 : ℝ) / 100000000) + sinErr 4 ((8328363 : ℝ) / 100000000) <
        (83188 : ℝ) / 1000000 := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.2, hS]
  · have hS : (996533 : ℝ) / 1000000 <
        cosPoly 4 ((8328363 : ℝ) / 100000000) - cosErr 4 ((8328363 : ℝ) / 100000000) := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.1, hS]
  · have hS : cosPoly 4 ((8328362 : ℝ) / 100000000) + cosErr 4 ((8328362 : ℝ) / 100000000) <
        (996534 : ℝ) / 1000000 := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.2, hS]

/-- Rational enclosures of the affine parameters `Abar sLo`, `Rbar sLo`,
`Abar sHi`, `Rbar sHi`. -/
lemma Abar_Rbar_sLo_bounds :
    (-60357 : ℝ) / 1000 < Abar sLo ∧ Abar sLo < (-60355 : ℝ) / 1000 ∧
      (2492 : ℝ) / 1000 < Rbar sLo ∧ Rbar sLo < (2494 : ℝ) / 1000 := by
  have h1 := sin_cos_pi_div_eight_bounds
  have h2 := sin_cos_pi_mul_sLo_bounds
  obtain ⟨hs8l, hs8u, hc8l, hc8u⟩ := h1
  obtain ⟨htl, htu, hctl, hctu⟩ := h2
  have hdenpos : 0 < Real.sin (π / 8) * Real.sin (π * sLo) := by
    have : 0 < Real.sin (π / 8) := by linarith
    have : 0 < Real.sin (π * sLo) := by linarith
    positivity
  unfold Abar Rbar
  constructor
  · have hnum : 1 + Real.cos (π / 8) * Real.cos (π * sLo) <
        1 + (92387954 : ℝ) / 100000000 * ((996537 : ℝ) / 1000000) := by nlinarith
    have hden : Real.sin (π / 8) * Real.sin (π * sLo) >
        (38268342 : ℝ) / 100000000 * ((83156 : ℝ) / 1000000) := by nlinarith
    have hkey : 1 + (92387954 : ℝ) / 100000000 * ((996537 : ℝ) / 1000000) <
        (60357 : ℝ) / 1000 * ((38268342 : ℝ) / 100000000 * ((83156 : ℝ) / 1000000)) := by
      norm_num
    have h : (1 + Real.cos (π / 8) * Real.cos (π * sLo)) /
        (Real.sin (π / 8) * Real.sin (π * sLo)) < (60357 : ℝ) / 1000 := by
      rw [div_lt_iff₀ hdenpos]
      nlinarith
    linarith
  constructor
  · have hnum : (1 : ℝ) + (92387953 : ℝ) / 100000000 * ((996536 : ℝ) / 1000000) <
        1 + Real.cos (π / 8) * Real.cos (π * sLo) := by nlinarith
    have hden : Real.sin (π / 8) * Real.sin (π * sLo) <
        (38268344 : ℝ) / 100000000 * ((83157 : ℝ) / 1000000) := by nlinarith
    have hkey : (60355 : ℝ) / 1000 * ((38268344 : ℝ) / 100000000 * ((83157 : ℝ) / 1000000)) <
        1 + (92387953 : ℝ) / 100000000 * ((996536 : ℝ) / 1000000) := by
      norm_num
    have h : (60355 : ℝ) / 1000 < (1 + Real.cos (π / 8) * Real.cos (π * sLo)) /
        (Real.sin (π / 8) * Real.sin (π * sLo)) := by
      rw [lt_div_iff₀ hdenpos]
      nlinarith
    linarith
  constructor
  · have hnum : 1 - (92387954 : ℝ) / 100000000 * ((996537 : ℝ) / 1000000) <
        1 - Real.cos (π / 8) * Real.cos (π * sLo) := by nlinarith
    have hden : Real.sin (π / 8) * Real.sin (π * sLo) <
        (38268344 : ℝ) / 100000000 * ((83157 : ℝ) / 1000000) := by nlinarith
    have hkey : (2492 : ℝ) / 1000 * ((38268344 : ℝ) / 100000000 * ((83157 : ℝ) / 1000000)) <
        1 - (92387954 : ℝ) / 100000000 * ((996537 : ℝ) / 1000000) := by
      norm_num
    have h : (2492 : ℝ) / 1000 < (1 - Real.cos (π / 8) * Real.cos (π * sLo)) /
        (Real.sin (π / 8) * Real.sin (π * sLo)) := by
      rw [lt_div_iff₀ hdenpos]
      nlinarith
    linarith
  · have hnum : 1 - Real.cos (π / 8) * Real.cos (π * sLo) <
        1 - (92387953 : ℝ) / 100000000 * ((996536 : ℝ) / 1000000) := by nlinarith
    have hden : Real.sin (π / 8) * Real.sin (π * sLo) >
        (38268342 : ℝ) / 100000000 * ((83156 : ℝ) / 1000000) := by nlinarith
    have hkey : 1 - (92387953 : ℝ) / 100000000 * ((996536 : ℝ) / 1000000) <
        (2494 : ℝ) / 1000 * ((38268342 : ℝ) / 100000000 * ((83156 : ℝ) / 1000000)) := by
      norm_num
    have h : (1 - Real.cos (π / 8) * Real.cos (π * sLo)) /
        (Real.sin (π / 8) * Real.sin (π * sLo)) < (2494 : ℝ) / 1000 := by
      rw [div_lt_iff₀ hdenpos]
      nlinarith
    linarith

lemma Abar_Rbar_sHi_bounds :
    (-60334 : ℝ) / 1000 < Abar sHi ∧ Abar sHi < (-60332 : ℝ) / 1000 ∧
      (2491 : ℝ) / 1000 < Rbar sHi ∧ Rbar sHi < (2493 : ℝ) / 1000 := by
  have h1 := sin_cos_pi_div_eight_bounds
  have h2 := sin_cos_pi_mul_sHi_bounds
  obtain ⟨hs8l, hs8u, hc8l, hc8u⟩ := h1
  obtain ⟨htl, htu, hctl, hctu⟩ := h2
  have hdenpos : 0 < Real.sin (π / 8) * Real.sin (π * sHi) := by
    have : 0 < Real.sin (π / 8) := by linarith
    have : 0 < Real.sin (π * sHi) := by linarith
    positivity
  unfold Abar Rbar
  constructor
  · have hnum : 1 + Real.cos (π / 8) * Real.cos (π * sHi) <
        1 + (92387954 : ℝ) / 100000000 * ((996534 : ℝ) / 1000000) := by nlinarith
    have hden : Real.sin (π / 8) * Real.sin (π * sHi) >
        (38268342 : ℝ) / 100000000 * ((83187 : ℝ) / 1000000) := by nlinarith
    have hkey : 1 + (92387954 : ℝ) / 100000000 * ((996534 : ℝ) / 1000000) <
        (60334 : ℝ) / 1000 * ((38268342 : ℝ) / 100000000 * ((83187 : ℝ) / 1000000)) := by
      norm_num
    have h : (1 + Real.cos (π / 8) * Real.cos (π * sHi)) /
        (Real.sin (π / 8) * Real.sin (π * sHi)) < (60334 : ℝ) / 1000 := by
      rw [div_lt_iff₀ hdenpos]
      nlinarith
    linarith
  constructor
  · have hnum : (1 : ℝ) + (92387953 : ℝ) / 100000000 * ((996533 : ℝ) / 1000000) <
        1 + Real.cos (π / 8) * Real.cos (π * sHi) := by nlinarith
    have hden : Real.sin (π / 8) * Real.sin (π * sHi) <
        (38268344 : ℝ) / 100000000 * ((83188 : ℝ) / 1000000) := by nlinarith
    have hkey : (60332 : ℝ) / 1000 * ((38268344 : ℝ) / 100000000 * ((83188 : ℝ) / 1000000)) <
        1 + (92387953 : ℝ) / 100000000 * ((996533 : ℝ) / 1000000) := by
      norm_num
    have h : (60332 : ℝ) / 1000 < (1 + Real.cos (π / 8) * Real.cos (π * sHi)) /
        (Real.sin (π / 8) * Real.sin (π * sHi)) := by
      rw [lt_div_iff₀ hdenpos]
      nlinarith
    linarith
  constructor
  · have hnum : 1 - (92387954 : ℝ) / 100000000 * ((996534 : ℝ) / 1000000) <
        1 - Real.cos (π / 8) * Real.cos (π * sHi) := by nlinarith
    have hden : Real.sin (π / 8) * Real.sin (π * sHi) <
        (38268344 : ℝ) / 100000000 * ((83188 : ℝ) / 1000000) := by nlinarith
    have hkey : (2491 : ℝ) / 1000 * ((38268344 : ℝ) / 100000000 * ((83188 : ℝ) / 1000000)) <
        1 - (92387954 : ℝ) / 100000000 * ((996534 : ℝ) / 1000000) := by
      norm_num
    have h : (2491 : ℝ) / 1000 < (1 - Real.cos (π / 8) * Real.cos (π * sHi)) /
        (Real.sin (π / 8) * Real.sin (π * sHi)) := by
      rw [lt_div_iff₀ hdenpos]
      nlinarith
    linarith
  · have hnum : 1 - Real.cos (π / 8) * Real.cos (π * sHi) <
        1 - (92387953 : ℝ) / 100000000 * ((996533 : ℝ) / 1000000) := by nlinarith
    have hden : Real.sin (π / 8) * Real.sin (π * sHi) >
        (38268342 : ℝ) / 100000000 * ((83187 : ℝ) / 1000000) := by nlinarith
    have hkey : 1 - (92387953 : ℝ) / 100000000 * ((996533 : ℝ) / 1000000) <
        (2493 : ℝ) / 1000 * ((38268342 : ℝ) / 100000000 * ((83187 : ℝ) / 1000000)) := by
      norm_num
    have h : (1 - Real.cos (π / 8) * Real.cos (π * sHi)) /
        (Real.sin (π / 8) * Real.sin (π * sHi)) < (2493 : ℝ) / 1000 := by
      rw [div_lt_iff₀ hdenpos]
      nlinarith
    linarith

end CD005Scalar
