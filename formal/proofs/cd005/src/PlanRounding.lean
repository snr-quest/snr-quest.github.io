import NearUniformity
import Mathlib.Tactic.GCongr
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5

namespace CD005NearUniformity

/-- Explicit integer rounding at `R = sqrt C`.  For `2 < X*R` and `X < R`,
the floor construction gives an allowed plan with one-sided allocation errors
`O(1/R)`. -/
lemma rounded_plan_bounds {C : ℕ} {X R : ℝ} (_hC : 0 < C)
    (hRdef : R = Real.sqrt C) (hR : 0 < R) (hX : 0 < X)
    (hXR : 2 < X * R) (hRX : X < R) :
    ∃ p : Plan, allowed C p ∧
      (X - 2 / R < x C p ∧ x C p ≤ X) ∧
      (1 / X - 1 / R < (p.bits : ℝ) / R ∧
        (p.bits : ℝ) / R < 1 / (X - 2 / R)) := by
  let n : ℕ := ⌊(X * R - 1) / 2⌋₊
  let S : ℕ := 2 * n + 1
  let B : ℕ := ⌊R ^ 2 / (S : ℝ)⌋₊
  let p : Plan := Plan.mk n B
  have hn0 : 0 ≤ (X * R - 1) / 2 := by linarith
  have hn_le : (n : ℝ) ≤ (X * R - 1) / 2 := Nat.floor_le hn0
  have hn_lt : (X * R - 1) / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hS_upper : (S : ℝ) ≤ X * R := by
    dsimp [S]
    push_cast
    linarith
  have hS_lower : X * R - 2 < (S : ℝ) := by
    dsimp [S]
    push_cast
    linarith
  have hSposR : 0 < (S : ℝ) := by linarith
  have hSpos : 0 < S := by exact_mod_cast hSposR
  have hB_le : (B : ℝ) ≤ R ^ 2 / (S : ℝ) :=
    Nat.floor_le (by positivity)
  have hB_lt : R ^ 2 / (S : ℝ) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hRX' : 1 < R / X := (lt_div_iff₀ hX).2 (by nlinarith)
  have hRS : R / X ≤ R ^ 2 / (S : ℝ) := by
    rw [div_le_div_iff₀ hX hSposR]
    nlinarith [mul_le_mul_of_nonneg_left hS_upper hR.le]
  have hBpos : 0 < B := Nat.floor_pos.mpr (hRX'.le.trans hRS)
  have hRsq : R ^ 2 = (C : ℝ) := by
    rw [hRdef, Real.sq_sqrt (Nat.cast_nonneg C)]
  have hmulR : (S : ℝ) * (B : ℝ) ≤ R ^ 2 := by
    calc
      (S : ℝ) * (B : ℝ) ≤ (S : ℝ) * (R ^ 2 / (S : ℝ)) :=
        mul_le_mul_of_nonneg_left hB_le hSposR.le
      _ = R ^ 2 := by field_simp [hSposR.ne']
  have hmulC : (S : ℝ) * (B : ℝ) ≤ (C : ℝ) := hmulR.trans_eq hRsq
  have hmulNat : S * B ≤ C := by exact_mod_cast hmulC
  have hallowed : allowed C p := by
    refine ⟨hBpos, ?_⟩
    simpa [p, S, samples] using hmulNat
  have hx_eq : x C p = (S : ℝ) / R := by
    simp [x, p, S, samples, hRdef]
  have hx_upper : x C p ≤ X := by
    rw [hx_eq, div_le_iff₀ hR]
    exact hS_upper
  have hden : 0 < X - 2 / R := by
    have h : 2 / R < X := (div_lt_iff₀ hR).2 (by nlinarith)
    linarith
  have hx_lower : X - 2 / R < x C p := by
    rw [hx_eq, lt_div_iff₀ hR]
    have hid : (X - 2 / R) * R = X * R - 2 := by
      field_simp [hR.ne']
    rw [hid]
    exact hS_lower
  have hXS : 1 / X ≤ R / (S : ℝ) := by
    rw [div_le_div_iff₀ hX hSposR]
    nlinarith [hS_upper]
  have hy_lower : 1 / X - 1 / R < (p.bits : ℝ) / R := by
    have hmid : R / (S : ℝ) - 1 / R < (B : ℝ) / R := by
      rw [lt_div_iff₀ hR]
      have hid : (R / (S : ℝ) - 1 / R) * R = R ^ 2 / (S : ℝ) - 1 := by
        field_simp [hR.ne', hSposR.ne']
      rw [hid]
      linarith
    have hlow : 1 / X - 1 / R ≤ R / (S : ℝ) - 1 / R :=
      sub_le_sub_right hXS _
    exact hlow.trans_lt (by simpa [p] using hmid)
  have hBR_upper : (B : ℝ) / R ≤ R / (S : ℝ) := by
    calc
      (B : ℝ) / R ≤ (R ^ 2 / (S : ℝ)) / R :=
        div_le_div_of_nonneg_right hB_le hR.le
      _ = R / (S : ℝ) := by
        field_simp [hR.ne', hSposR.ne']
  have hRS_upper : R / (S : ℝ) < 1 / (X - 2 / R) := by
    rw [div_lt_div_iff₀ hSposR hden]
    have hid : R * (X - 2 / R) = X * R - 2 := by
      field_simp [hR.ne']
    rw [hid]
    nlinarith
  have hy_upper : (p.bits : ℝ) / R < 1 / (X - 2 / R) := by
    have hBR : (p.bits : ℝ) / R ≤ R / (S : ℝ) := by simpa [p] using hBR_upper
    exact hBR.trans_lt hRS_upper
  exact ⟨p, hallowed, ⟨hx_lower, hx_upper⟩, ⟨hy_lower, hy_upper⟩⟩

/-- Convert the one-sided rounding bounds to absolute errors when the three
scalar error bounds are available. -/
lemma rounded_plan_abs_of_error_bounds {C : ℕ} {X R ε : ℝ} (hC : 0 < C)
    (hRdef : R = Real.sqrt C) (hR : 0 < R) (hX : 0 < X)
    (hXR : 2 < X * R) (hRX : X < R)
    (h2 : 2 / R < ε) (h1 : 1 / R < ε)
    (hD : 1 / (X - 2 / R) - 1 / X < ε) :
    ∃ p : Plan, allowed C p ∧ |x C p - X| < ε ∧
      |(p.bits : ℝ) / R - 1 / X| < ε := by
  obtain ⟨p, hp, hx, hy⟩ := rounded_plan_bounds hC hRdef hR hX hXR hRX
  refine ⟨p, hp, ?_, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  · rw [abs_lt]
    constructor <;> linarith [hy.1, hy.2]

/-- The reciprocal bit-allocation error is small when `R` dominates `4/X`
and `4/(X²ε)`. -/
lemma reciprocal_error_lt {X R ε : ℝ} (hX : 0 < X) (hR : 0 < R)
    (hε : 0 < ε) (h4 : 4 / X < R) (h4ε : 4 / (X ^ 2 * ε) < R) :
    1 / (X - 2 / R) - 1 / X < ε := by
  have h2X : 2 / R < X / 2 := by
    apply (div_lt_iff₀ hR).2
    have h := (div_lt_iff₀ hX).mp h4
    nlinarith
  have hden : 0 < X - 2 / R := by linarith
  have hhalf : X / 2 ≤ X - 2 / R := by linarith
  have hXRpos : 0 < X * R - 2 := by
    have h := (div_lt_iff₀ hX).mp h4
    nlinarith
  have hD_eq : 1 / (X - 2 / R) - 1 / X =
      (2 / R) / (X * (X - 2 / R)) := by
    field_simp [hX.ne', hR.ne', hden.ne', hXRpos.ne']
    ring
  have hprod : X * (X / 2) ≤ X * (X - 2 / R) :=
    mul_le_mul_of_nonneg_left hhalf hX.le
  have hfrac : (2 / R) / (X * (X - 2 / R)) ≤
      (2 / R) / (X * (X / 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
  have hsimpl : (2 / R) / (X * (X / 2)) = 4 / (X ^ 2 * R) := by
    field_simp [hR.ne', hX.ne']
    ring
  have hlast : 4 / (X ^ 2 * R) < ε := by
    apply (div_lt_iff₀ (by positivity : 0 < X ^ 2 * R)).2
    have h := (div_lt_iff₀ (by positivity : 0 < X ^ 2 * ε)).mp h4ε
    calc
      4 < R * (X ^ 2 * ε) := h
      _ = ε * (X ^ 2 * R) := by ring
  rw [hD_eq]
  rw [hsimpl] at hfrac
  exact hfrac.trans_lt hlast

/-- For every positive target allocation and tolerance, all sufficiently large
budgets admit an allowed integer plan whose sample and bit allocations are
within that tolerance of `X` and `1/X`. -/
lemma exists_rounded_plan {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∃ p : Plan, allowed C p ∧ |x C p - X| < ε ∧
        |(p.bits : ℝ) / Real.sqrt C - 1 / X| < ε := by
  let R₀ : ℝ := max (3 / X) (max (X + 1) (max (4 / X)
    (max (2 / ε) (max (1 / ε) (4 / (X ^ 2 * ε))))))
  have hle : 3 / X ≤ R₀ ∧ X + 1 ≤ R₀ ∧ 4 / X ≤ R₀ ∧
      2 / ε ≤ R₀ ∧ 1 / ε ≤ R₀ ∧ 4 / (X ^ 2 * ε) ≤ R₀ := by
    simp [R₀]
  obtain ⟨h3le, hX1le, h4le, h2εle, h1εle, h4εle⟩ := hle
  have hR₀pos : 0 < R₀ := by
    have h : 0 < 3 / X := div_pos (by norm_num) hX
    linarith
  obtain ⟨C₀, hC₀, hcut⟩ := exists_sqrt_gt R₀ hR₀pos
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC
  have hCpos : 0 < C := hC₀.trans_le hC
  have hR₀sqrt' : R₀ < Real.sqrt C := hcut C hC
  set R : ℝ := Real.sqrt C with hRdef
  have hR₀sqrt : R₀ < R := by rwa [hRdef]
  have hR : 0 < R := hR₀pos.trans hR₀sqrt
  have h3 : 3 / X < R := by
    exact h3le.trans_lt hR₀sqrt
  have hX1 : X + 1 < R := by
    exact hX1le.trans_lt hR₀sqrt
  have h4 : 4 / X < R := by
    exact h4le.trans_lt hR₀sqrt
  have h2ε : 2 / ε < R := by
    exact h2εle.trans_lt hR₀sqrt
  have h1ε : 1 / ε < R := by
    exact h1εle.trans_lt hR₀sqrt
  have h4ε : 4 / (X ^ 2 * ε) < R := by
    exact h4εle.trans_lt hR₀sqrt
  have hXR : 2 < X * R := by
    have h := (div_lt_iff₀ hX).mp h3
    nlinarith
  have hRX : X < R := by linarith
  have h2 : 2 / R < ε := by
    apply (div_lt_iff₀ hR).2
    have h := (div_lt_iff₀ hε).mp h2ε
    nlinarith
  have h1 : 1 / R < ε := by
    apply (div_lt_iff₀ hR).2
    have h := (div_lt_iff₀ hε).mp h1ε
    nlinarith
  have hD : 1 / (X - 2 / R) - 1 / X < ε :=
    reciprocal_error_lt hX hR hε h4 h4ε
  simpa [R] using
    (rounded_plan_abs_of_error_bounds hCpos hRdef hR hX hXR hRX h2 h1 hD)


/-- The rounded plans assemble directly into the exact `near` quantifier order,
with both allocation tolerances given by the outer `η`. -/
lemma near_rounded_plan (t : RT5.Candidate) (left : Bool) {X : ℝ} (hX : 0 < X) :
    RT5.near t left (fun η _ C =>
      ∃ p : Plan, allowed C p ∧ |x C p - X| < η ∧
        |(p.bits : ℝ) / Real.sqrt C - 1 / X| < η) := by
  intro η hη
  obtain ⟨C₀, hC₀, h⟩ := exists_rounded_plan hX hη
  refine ⟨1, by norm_num, ?_⟩
  intro s _ _ _ _
  exact ⟨C₀, hC₀, fun C hC => h C hC⟩

end CD005NearUniformity

#print axioms CD005NearUniformity.rounded_plan_bounds
#print axioms CD005NearUniformity.rounded_plan_abs_of_error_bounds
#print axioms CD005NearUniformity.reciprocal_error_lt
#print axioms CD005NearUniformity.exists_rounded_plan
#print axioms CD005NearUniformity.near_rounded_plan
