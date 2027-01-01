import NumericBasic
set_option linter.all false

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Scalar

lemma sin_cos_pi_div_eight_tight :
    (382683432296 : ℝ) / 1000000000000 ≤ Real.sin (π / 8) ∧
      Real.sin (π / 8) ≤ (382683432413 : ℝ) / 1000000000000 ∧
      (923879532491 : ℝ) / 1000000000000 ≤ Real.cos (π / 8) ∧
      Real.cos (π / 8) ≤ (923879532540 : ℝ) / 1000000000000 := by
  have hpi := pi_bounds
  have hargl : (392699081625 : ℝ) / 1000000000000 ≤ π / 8 := by
    linarith [hpi.1]
  have hargu : π / 8 ≤ (392699081750 : ℝ) / 1000000000000 := by
    linarith [hpi.2]
  have hsin := sin_interval_bounds (l := (392699081625 : ℝ) / 1000000000000)
    (u := (392699081750 : ℝ) / 1000000000000) (x := π / 8)
    (by norm_num) hargl hargu (by linarith [hpi.1]) 6
  have hcos := cos_interval_bounds (l := (392699081625 : ℝ) / 1000000000000)
    (u := (392699081750 : ℝ) / 1000000000000) (x := π / 8)
    (by norm_num) hargl hargu (by linarith [hpi.1]) 6
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS : (382683432296 : ℝ) / 1000000000000 ≤
        sinPoly 6 ((392699081625 : ℝ) / 1000000000000) -
          sinErr 6 ((392699081625 : ℝ) / 1000000000000) := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.1, hS]
  · have hS : sinPoly 6 ((392699081750 : ℝ) / 1000000000000) +
        sinErr 6 ((392699081750 : ℝ) / 1000000000000) ≤
        (382683432413 : ℝ) / 1000000000000 := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.2, hS]
  · have hS : (923879532491 : ℝ) / 1000000000000 ≤
        cosPoly 6 ((392699081750 : ℝ) / 1000000000000) -
          cosErr 6 ((392699081750 : ℝ) / 1000000000000) := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.1, hS]
  · have hS : cosPoly 6 ((392699081625 : ℝ) / 1000000000000) +
        cosErr 6 ((392699081625 : ℝ) / 1000000000000) ≤
        (923879532540 : ℝ) / 1000000000000 := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.2, hS]

lemma sin_cos_pi_mul_sLo_tight :
    (83156069428 : ℝ) / 1000000000000 ≤ Real.sin (π * sLo) ∧
      Real.sin (π * sLo) ≤ (83156069456 : ℝ) / 1000000000000 ∧
      (996536536265 : ℝ) / 1000000000000 ≤ Real.cos (π * sLo) ∧
      Real.cos (π * sLo) ≤ (996536536269 : ℝ) / 1000000000000 := by
  have hpi := pi_bounds
  have hs : sLo = 2650 / 100000 := rfl
  have hargl : (83252205304 : ℝ) / 1000000000000 ≤ π * sLo := by
    have h2 : (83252205304 : ℝ) / 1000000000000 ≤
        (3141592653 : ℝ) / 1000000000 * sLo := by
      rw [hs]
      norm_num
    have h3 : (3141592653 : ℝ) / 1000000000 * sLo ≤ π * sLo :=
      mul_le_mul_of_nonneg_right hpi.1.le (by rw [hs]; norm_num)
    linarith
  have hargu : π * sLo ≤ (83252205331 : ℝ) / 1000000000000 := by
    have h2 : (3141592654 : ℝ) / 1000000000 * sLo ≤
        (83252205331 : ℝ) / 1000000000000 := by
      rw [hs]
      norm_num
    have h3 : π * sLo ≤ (3141592654 : ℝ) / 1000000000 * sLo :=
      mul_le_mul_of_nonneg_right hpi.2.le (by rw [hs]; norm_num)
    linarith
  have hsin := sin_interval_bounds (l := (83252205304 : ℝ) / 1000000000000)
    (u := (83252205331 : ℝ) / 1000000000000) (x := π * sLo)
    (by norm_num) hargl hargu (by linarith [hpi.1]) 6
  have hcos := cos_interval_bounds (l := (83252205304 : ℝ) / 1000000000000)
    (u := (83252205331 : ℝ) / 1000000000000) (x := π * sLo)
    (by norm_num) hargl hargu (by linarith [hpi.1]) 6
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS : (83156069428 : ℝ) / 1000000000000 ≤
        sinPoly 6 ((83252205304 : ℝ) / 1000000000000) -
          sinErr 6 ((83252205304 : ℝ) / 1000000000000) := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.1, hS]
  · have hS : sinPoly 6 ((83252205331 : ℝ) / 1000000000000) +
        sinErr 6 ((83252205331 : ℝ) / 1000000000000) ≤
        (83156069456 : ℝ) / 1000000000000 := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.2, hS]
  · have hS : (996536536265 : ℝ) / 1000000000000 ≤
        cosPoly 6 ((83252205331 : ℝ) / 1000000000000) -
          cosErr 6 ((83252205331 : ℝ) / 1000000000000) := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.1, hS]
  · have hS : cosPoly 6 ((83252205304 : ℝ) / 1000000000000) +
        cosErr 6 ((83252205304 : ℝ) / 1000000000000) ≤
        (996536536269 : ℝ) / 1000000000000 := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.2, hS]

lemma sin_cos_pi_mul_sHi_tight :
    (83187376506 : ℝ) / 1000000000000 ≤ Real.sin (π * sHi) ∧
      Real.sin (π * sHi) ≤ (83187376534 : ℝ) / 1000000000000 ∧
      (996533923349 : ℝ) / 1000000000000 ≤ Real.cos (π * sHi) ∧
      Real.cos (π * sHi) ≤ (996533923352 : ℝ) / 1000000000000 := by
  have hpi := pi_bounds
  have hs : sHi = 2651 / 100000 := rfl
  have hargl : (83283621231 : ℝ) / 1000000000000 ≤ π * sHi := by
    have h2 : (83283621231 : ℝ) / 1000000000000 ≤
        (3141592653 : ℝ) / 1000000000 * sHi := by
      rw [hs]
      norm_num
    have h3 : (3141592653 : ℝ) / 1000000000 * sHi ≤ π * sHi :=
      mul_le_mul_of_nonneg_right hpi.1.le (by rw [hs]; norm_num)
    linarith
  have hargu : π * sHi ≤ (83283621258 : ℝ) / 1000000000000 := by
    have h2 : (3141592654 : ℝ) / 1000000000 * sHi ≤
        (83283621258 : ℝ) / 1000000000000 := by
      rw [hs]
      norm_num
    have h3 : π * sHi ≤ (3141592654 : ℝ) / 1000000000 * sHi :=
      mul_le_mul_of_nonneg_right hpi.2.le (by rw [hs]; norm_num)
    linarith
  have hsin := sin_interval_bounds (l := (83283621231 : ℝ) / 1000000000000)
    (u := (83283621258 : ℝ) / 1000000000000) (x := π * sHi)
    (by norm_num) hargl hargu (by linarith [hpi.1]) 6
  have hcos := cos_interval_bounds (l := (83283621231 : ℝ) / 1000000000000)
    (u := (83283621258 : ℝ) / 1000000000000) (x := π * sHi)
    (by norm_num) hargl hargu (by linarith [hpi.1]) 6
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS : (83187376506 : ℝ) / 1000000000000 ≤
        sinPoly 6 ((83283621231 : ℝ) / 1000000000000) -
          sinErr 6 ((83283621231 : ℝ) / 1000000000000) := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.1, hS]
  · have hS : sinPoly 6 ((83283621258 : ℝ) / 1000000000000) +
        sinErr 6 ((83283621258 : ℝ) / 1000000000000) ≤
        (83187376534 : ℝ) / 1000000000000 := by
      norm_num [sinPoly, sinErr, Finset.sum_range_succ]
    linarith [hsin.2, hS]
  · have hS : (996533923349 : ℝ) / 1000000000000 ≤
        cosPoly 6 ((83283621258 : ℝ) / 1000000000000) -
          cosErr 6 ((83283621258 : ℝ) / 1000000000000) := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.1, hS]
  · have hS : cosPoly 6 ((83283621231 : ℝ) / 1000000000000) +
        cosErr 6 ((83283621231 : ℝ) / 1000000000000) ≤
        (996533923352 : ℝ) / 1000000000000 := by
      norm_num [cosPoly, cosErr, Finset.sum_range_succ]
    linarith [hcos.2, hS]

end CD005Scalar
