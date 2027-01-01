import DsgJBoxes
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

/-! ### Identities for the derivative integrands -/

lemma dsgIth_eq_coef (c s θ : ℝ) (hA : Abar s < c) (hc : c < -1) :
    dsgIth c s θ =
      Real.sin θ ^ 2 * (dAbar s * (-1 - c) /
        ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
          Real.sqrt ((c + (-1 - c) * Real.sin θ ^ 2 - Abar s) *
            (2 + (-1 - c) * Real.cos θ ^ 2)))) := by
  set u : ℝ := -1 - c with hu
  set y : ℝ := Real.sin θ ^ 2 with hy
  set k : ℝ := 2 + u * Real.cos θ ^ 2 with hk
  have hu0 : 0 < u := by rw [hu]; linarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hkpos : 0 < k := by
    rw [hk]; nlinarith [sq_nonneg (Real.cos θ), hu0]
  have hDpos : 0 < c + u * y - Abar s := by
    have h1 : 0 ≤ u * y := mul_nonneg hu0.le hy0
    linarith
  have hprod : 0 < (c + u * y - Abar s) * k := mul_pos hDpos hkpos
  have hsqne : Real.sqrt ((c + u * y - Abar s) * k) ≠ 0 :=
    (Real.sqrt_pos.mpr hprod).ne'
  unfold dsgIth gIth
  rw [← hu, ← hy]
  have hcos : 2 + (-1 - c) * Real.cos θ ^ 2 = k := by rw [← hu, ← hk]
  rw [hcos]
  field_simp [hsqne]

lemma dsgJth_eq_coef (c s θ : ℝ) (hA : Abar s < c) (hc : c < -1)
    (hR : 1 < Rbar s) :
    dsgJth c s θ =
      Real.cos θ *
        ((2 * Real.sqrt (Rbar s - 1) *
          Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) /
          Real.sqrt ((1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) *
            (2 + (Rbar s - 1) * Real.sin θ ^ 2))) *
          (dAbar s / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) +
            dRbar s * (1 / (2 * (Rbar s - 1)) +
              Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) -
              Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) -
              Real.sin θ ^ 2 / (2 * (2 + (Rbar s - 1) * Real.sin θ ^ 2))))) := by
  set y : ℝ := Real.sin θ ^ 2 with hy
  set v : ℝ := Rbar s - 1 with hv
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hv0 : 0 < v := by rw [hv]; linarith
  have hLpos : 0 < 1 + v * y - c := by
    have : 0 ≤ v * y := mul_nonneg hv0.le hy0
    linarith
  have hDpos : 0 < 1 + v * y - Abar s := by
    have : 0 ≤ v * y := mul_nonneg hv0.le hy0
    linarith
  have hEpos : 0 < 2 + v * y := by
    have : 0 ≤ v * y := mul_nonneg hv0.le hy0
    linarith
  have hDEpos : 0 < (1 + v * y - Abar s) * (2 + v * y) := mul_pos hDpos hEpos
  have hsqrtDEne : Real.sqrt ((1 + v * y - Abar s) * (2 + v * y)) ≠ 0 :=
    (Real.sqrt_pos.mpr hDEpos).ne'
  have hLne : Real.sqrt (1 + v * y - c) ≠ 0 := (Real.sqrt_pos.mpr hLpos).ne'
  unfold dsgJth gJth
  rw [← hy, ← hv]
  field_simp [hsqrtDEne, hLne, hv0.ne', hLpos.ne', hDpos.ne', hEpos.ne']

/-! ### Continuity of the derivative integrands on a cell -/

lemma continuousOn_dsgIth (c s : ℝ) (hA : Abar s < c) (hc : c < -1) :
    ContinuousOn (fun θ : ℝ => dsgIth c s θ) (Set.Icc (0 : ℝ) (π / 2)) := by
  have hu0 : 0 < -1 - c := by linarith
  have hg := gIth_continuousOn (c := c) (s := s) hA hc
  have hDcont : ContinuousOn (fun θ : ℝ => c + (-1 - c) * Real.sin θ ^ 2 - Abar s)
      (Set.Icc (0 : ℝ) (π / 2)) := by fun_prop
  have hDne : ∀ θ ∈ Set.Icc (0 : ℝ) (π / 2),
      c + (-1 - c) * Real.sin θ ^ 2 - Abar s ≠ 0 := by
    intro θ _
    have hy : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (-1 - c) * Real.sin θ ^ 2 := mul_nonneg hu0.le hy
    have hDpos : 0 < c + (-1 - c) * Real.sin θ ^ 2 - Abar s := by linarith
    exact ne_of_gt hDpos
  have hdiv : ContinuousOn
      (fun θ : ℝ => (dAbar s * gIth c s θ) /
        (2 * (c + (-1 - c) * Real.sin θ ^ 2 - Abar s))) (Set.Icc (0 : ℝ) (π / 2)) := by
    exact (hg.const_mul (dAbar s)).div (hDcont.const_mul 2)
      (fun θ hθ => by
        have h := hDne θ hθ
        exact mul_ne_zero (by norm_num) h)
  refine hdiv.congr ?_
  intro θ _
  unfold dsgIth
  ring

lemma continuousOn_dsgJth (c s : ℝ) (hA : Abar s < c) (hc : c < -1)
    (hR : 1 < Rbar s) :
    ContinuousOn (fun θ : ℝ => dsgJth c s θ) (Set.Icc (0 : ℝ) (π / 2)) := by
  -- work with the explicit bracket factors
  set v : ℝ := Rbar s - 1 with hv
  have hv0 : 0 < v := by rw [hv]; linarith
  have hg := gJth_continuousOn (c := c) (s := s) hA hc hR
  have hDcont : ContinuousOn (fun θ : ℝ => (1 + v * Real.sin θ ^ 2) - Abar s)
      (Set.Icc (0 : ℝ) (π / 2)) := by fun_prop
  have hLcont : ContinuousOn (fun θ : ℝ => 1 + v * Real.sin θ ^ 2 - c)
      (Set.Icc (0 : ℝ) (π / 2)) := by fun_prop
  have hEcont : ContinuousOn (fun θ : ℝ => 2 + v * Real.sin θ ^ 2)
      (Set.Icc (0 : ℝ) (π / 2)) := by fun_prop
  have hDne : ∀ θ ∈ Set.Icc (0 : ℝ) (π / 2),
      (1 + v * Real.sin θ ^ 2) - Abar s ≠ 0 := by
    intro θ _
    have hy : 0 ≤ v * Real.sin θ ^ 2 := mul_nonneg hv0.le (sq_nonneg _)
    have : 0 < 1 + v * Real.sin θ ^ 2 - Abar s := by linarith
    exact ne_of_gt this
  have hLne : ∀ θ ∈ Set.Icc (0 : ℝ) (π / 2),
      1 + v * Real.sin θ ^ 2 - c ≠ 0 := by
    intro θ _
    have hy : 0 ≤ v * Real.sin θ ^ 2 := mul_nonneg hv0.le (sq_nonneg _)
    have : 0 < 1 + v * Real.sin θ ^ 2 - c := by linarith
    exact ne_of_gt this
  have hEne : ∀ θ ∈ Set.Icc (0 : ℝ) (π / 2), 2 + v * Real.sin θ ^ 2 ≠ 0 := by
    intro θ _
    have hy : 0 ≤ v * Real.sin θ ^ 2 := mul_nonneg hv0.le (sq_nonneg _)
    have : 0 < 2 + v * Real.sin θ ^ 2 := by linarith
    exact ne_of_gt this
  have hterm1 : ContinuousOn
      (fun θ : ℝ => gJth c s θ / (2 * ((1 + v * Real.sin θ ^ 2) - Abar s)))
      (Set.Icc (0 : ℝ) (π / 2)) := by
    exact hg.div (hDcont.const_mul 2)
      (fun θ hθ => mul_ne_zero (by norm_num) (hDne θ hθ))
  have hbracket : ContinuousOn
      (fun θ : ℝ => 1 / (2 * v) +
        Real.sin θ ^ 2 / (2 * (1 + v * Real.sin θ ^ 2 - c)) -
        Real.sin θ ^ 2 / (2 * (1 + v * Real.sin θ ^ 2 - Abar s)) -
        Real.sin θ ^ 2 / (2 * (2 + v * Real.sin θ ^ 2)))
      (Set.Icc (0 : ℝ) (π / 2)) := by
    have hsin2 : ContinuousOn (fun θ : ℝ => Real.sin θ ^ 2) (Set.Icc (0 : ℝ) (π / 2)) := by
      fun_prop
    have h1 : ContinuousOn (fun θ : ℝ => (Real.sin θ ^ 2) /
        (2 * (1 + v * Real.sin θ ^ 2 - c))) (Set.Icc (0 : ℝ) (π / 2)) :=
      hsin2.div (hLcont.const_mul 2) (fun θ hθ => mul_ne_zero (by norm_num) (hLne θ hθ))
    have h2 : ContinuousOn (fun θ : ℝ => (Real.sin θ ^ 2) /
        (2 * (1 + v * Real.sin θ ^ 2 - Abar s))) (Set.Icc (0 : ℝ) (π / 2)) :=
      hsin2.div (hDcont.const_mul 2) (fun θ hθ => mul_ne_zero (by norm_num) (hDne θ hθ))
    have h3 : ContinuousOn (fun θ : ℝ => (Real.sin θ ^ 2) /
        (2 * (2 + v * Real.sin θ ^ 2))) (Set.Icc (0 : ℝ) (π / 2)) :=
      hsin2.div (hEcont.const_mul 2) (fun θ hθ => mul_ne_zero (by norm_num) (hEne θ hθ))
    have hcst : ContinuousOn (fun _ : ℝ => 1 / (2 * v)) (Set.Icc (0 : ℝ) (π / 2)) :=
      continuousOn_const
    exact ((hcst.add h1).sub h2).sub h3
  have hterm2 : ContinuousOn
      (fun θ : ℝ => gJth c s θ *
        (1 / (2 * v) +
          Real.sin θ ^ 2 / (2 * (1 + v * Real.sin θ ^ 2 - c)) -
          Real.sin θ ^ 2 / (2 * (1 + v * Real.sin θ ^ 2 - Abar s)) -
          Real.sin θ ^ 2 / (2 * (2 + v * Real.sin θ ^ 2))))
      (Set.Icc (0 : ℝ) (π / 2)) := hg.mul hbracket
  have hsum : ContinuousOn
      (fun θ : ℝ => dAbar s * (gJth c s θ /
          (2 * ((1 + v * Real.sin θ ^ 2) - Abar s))) +
        dRbar s * (gJth c s θ *
          (1 / (2 * v) +
            Real.sin θ ^ 2 / (2 * (1 + v * Real.sin θ ^ 2 - c)) -
            Real.sin θ ^ 2 / (2 * (1 + v * Real.sin θ ^ 2 - Abar s)) -
            Real.sin θ ^ 2 / (2 * (2 + v * Real.sin θ ^ 2)))))
      (Set.Icc (0 : ℝ) (π / 2)) :=
    (hterm1.const_mul (dAbar s)).add (hterm2.const_mul (dRbar s))
  refine hsum.congr ?_
  intro θ _
  unfold dsgJth
  rw [hv]
  field_simp

end CD005Interval
