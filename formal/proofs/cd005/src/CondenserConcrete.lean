import CondenserUniform
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- A concrete compact parameter rectangle containing the expected condenser
parameters.  Every point satisfies `A < c < -1`. -/
def concreteWindow : Set (ℝ × ℝ) :=
  Set.Icc (-62 : ℝ) (-59) ×ˢ Set.Icc (-7 : ℝ) (-4)

lemma mem_concreteWindow_iff {Ac : ℝ × ℝ} :
    Ac ∈ concreteWindow ↔
      -62 ≤ Ac.1 ∧ Ac.1 ≤ -59 ∧ -7 ≤ Ac.2 ∧ Ac.2 ≤ -4 := by
  simp only [concreteWindow, Set.mem_prod, Set.mem_Icc]
  tauto

lemma bounds_of_mem_concreteWindow {Ac : ℝ × ℝ} (h : Ac ∈ concreteWindow) :
    -62 ≤ Ac.1 ∧ Ac.1 ≤ -59 ∧ -7 ≤ Ac.2 ∧ Ac.2 ≤ -4 :=
  mem_concreteWindow_iff.mp h

lemma lt_of_mem_concreteWindow {Ac : ℝ × ℝ} (h : Ac ∈ concreteWindow) :
    Ac.1 < Ac.2 := by
  obtain ⟨hA0, hA1, hc0, hc1⟩ := bounds_of_mem_concreteWindow h
  linarith

lemma neg_one_lt_of_mem_concreteWindow {Ac : ℝ × ℝ} (h : Ac ∈ concreteWindow) :
    Ac.2 < -1 := by
  obtain ⟨hA0, hA1, hc0, hc1⟩ := bounds_of_mem_concreteWindow h
  linarith

lemma isCompact_concreteWindow : IsCompact concreteWindow := by
  exact isCompact_Icc.prod isCompact_Icc

/-- A uniform positive lower bound for the density on the fixed central
subinterval `[-1/2,1/2]` of the right plate. -/
lemma muDens_lower_of_mem_concreteWindow {Ac : ℝ × ℝ} {t : ℝ}
    (hAc : Ac ∈ concreteWindow) (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (7 / 176 : ℝ) ≤ muDens Ac.1 Ac.2 t := by
  obtain ⟨hA0, hA1, hc0, hc1⟩ := bounds_of_mem_concreteWindow hAc
  obtain ⟨ht0, ht1⟩ := ht
  have hAlt : Ac.1 < Ac.2 := by linarith
  have hcneg : Ac.2 < -1 := by linarith
  have hQ : Q Ac.1 Ac.2 t < 0 :=
    Q_neg_on_right_plate hAlt hcneg (by linarith [ht0]) (by linarith [ht1])
  have hQA : 0 ≤ t - Ac.1 := by linarith
  have hQC : 0 ≤ t - Ac.2 := by linarith
  have hQt : 0 ≤ 1 - t * t := by nlinarith [ht0, ht1]
  have h₁ : t - Ac.1 ≤ 125 / 2 := by linarith
  have h₂ : t - Ac.2 ≤ 15 / 2 := by linarith
  have h₃ : 1 - t * t ≤ 1 := by nlinarith [sq_nonneg t]
  have h₁₂ := mul_le_mul h₁ h₂ hQC (by norm_num : (0 : ℝ) ≤ 125 / 2)
  have hprod := mul_le_mul h₁₂ h₃ hQt (by norm_num : (0 : ℝ) ≤ (125 / 2) * (15 / 2))
  have hQbound : -Q Ac.1 Ac.2 t ≤ 1875 / 4 := by
    calc
      -Q Ac.1 Ac.2 t = (t - Ac.1) * (t - Ac.2) * (1 - t * t) :=
        neg_Q_right_factor _ _ _
      _ ≤ ((125 / 2) * (15 / 2)) * 1 := hprod
      _ = 1875 / 4 := by norm_num
  have hsqrt : Real.sqrt (-Q Ac.1 Ac.2 t) ≤ 22 :=
    (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 22)).mpr (by nlinarith [hQbound])
  have hden : π * Real.sqrt (-Q Ac.1 Ac.2 t) ≤ 88 := by
    calc
      π * Real.sqrt (-Q Ac.1 Ac.2 t) ≤ 4 * 22 :=
        mul_le_mul Real.pi_le_four hsqrt (Real.sqrt_nonneg _) (by norm_num)
      _ = 88 := by norm_num
  have hdenpos : 0 < π * Real.sqrt (-Q Ac.1 Ac.2 t) :=
    mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by linarith))
  have habs : |t - Ac.2| = t - Ac.2 := abs_of_pos (by linarith)
  rw [muDens, habs]
  apply (le_div_iff₀ hdenpos).mpr
  calc
    (7 / 176 : ℝ) * (π * Real.sqrt (-Q Ac.1 Ac.2 t)) ≤ (7 / 176 : ℝ) * 88 :=
      mul_le_mul_of_nonneg_left hden (by norm_num)
    _ = 7 / 2 := by norm_num
    _ ≤ t - Ac.2 := by linarith

lemma rightPlateMass_lower_of_mem_concreteWindow {Ac : ℝ × ℝ}
    (hAc : Ac ∈ concreteWindow) : (7 / 176 : ℝ) ≤ rightPlateMass Ac.1 Ac.2 := by
  have hAlt := lt_of_mem_concreteWindow hAc
  have hcneg := neg_one_lt_of_mem_concreteWindow hAc
  have hhalfInt : IntervalIntegrable (muDens Ac.1 Ac.2) volume (-1 / 2 : ℝ) (1 / 2) :=
    intervalIntegrable_muDens_right (x := -1 / 2) (y := 1 / 2) hAlt hcneg
      (by norm_num) (by norm_num) (by norm_num)
  have hmono := intervalIntegral.integral_mono_on
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (μ := volume)
    (by norm_num) (intervalIntegrable_const (c := (7 / 176 : ℝ))) hhalfInt
    (fun _ ht => muDens_lower_of_mem_concreteWindow hAc ht)
  have hconst : (∫ _t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (7 / 176 : ℝ)) = 7 / 176 := by
    rw [intervalIntegral.integral_const]
    norm_num
  rw [hconst] at hmono
  have hfullInt : IntervalIntegrable (muDens Ac.1 Ac.2) volume (-1 : ℝ) 1 :=
    intervalIntegrable_muDens_right (x := -1) (y := 1) hAlt hcneg
      le_rfl le_rfl (by norm_num)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] (muDens Ac.1 Ac.2) :=
    ae_of_all _ (fun t => muDens_nonneg Ac.1 Ac.2 t)
  have hrestrict := intervalIntegral.integral_mono_interval
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (c := (-1 : ℝ)) (d := (1 : ℝ))
    (μ := volume) (by norm_num) (by norm_num) (by norm_num) hnonneg hfullInt
  unfold rightPlateMass rightCdf
  exact hmono.trans hrestrict

lemma condenserMass_lower_of_mem_concreteWindow {Ac : ℝ × ℝ}
    (hAc : Ac ∈ concreteWindow) : (7 / 176 : ℝ) ≤ condenserMass Ac.1 Ac.2 := by
  have hAlt := lt_of_mem_concreteWindow hAc
  have hright := rightPlateMass_lower_of_mem_concreteWindow hAc
  have hleft : 0 ≤ leftPlateMass Ac.1 Ac.2 := by
    unfold leftPlateMass leftCdf
    exact intervalIntegral.integral_nonneg hAlt.le
      (fun t _ => muDens_nonneg Ac.1 Ac.2 t)
  unfold condenserMass
  linarith

lemma leftDensityScale_le_two_of_mem_concreteWindow {Ac : ℝ × ℝ}
    (hAc : Ac ∈ concreteWindow) : leftDensityScale Ac.1 Ac.2 ≤ 2 := by
  obtain ⟨hA0, hA1, hc0, hc1⟩ := bounds_of_mem_concreteWindow hAc
  have hnum : Real.sqrt (Ac.2 - Ac.1) ≤ 8 :=
    (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 8)).mpr (by nlinarith)
  have hcsq : 16 ≤ Ac.2 * Ac.2 := by
    have h := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 4)
      (show 4 ≤ -Ac.2 by linarith)
    nlinarith
  have hsqrt : 3 ≤ Real.sqrt (Ac.2 * Ac.2 - 1) :=
    (Real.le_sqrt' (by norm_num : (0 : ℝ) < 3)).mpr (by nlinarith)
  have hden : 6 ≤ π * Real.sqrt (Ac.2 * Ac.2 - 1) := by
    calc
      6 = 2 * 3 := by norm_num
      _ ≤ π * Real.sqrt (Ac.2 * Ac.2 - 1) :=
        mul_le_mul Real.two_le_pi hsqrt (by norm_num) Real.pi_pos.le
  have hdenpos : 0 < π * Real.sqrt (Ac.2 * Ac.2 - 1) := by linarith
  unfold leftDensityScale
  apply (div_le_iff₀ hdenpos).mpr
  linarith

lemma rightDensityScale_le_one_of_mem_concreteWindow {Ac : ℝ × ℝ}
    (hAc : Ac ∈ concreteWindow) : rightDensityScale Ac.1 Ac.2 ≤ 1 := by
  obtain ⟨hA0, hA1, hc0, hc1⟩ := bounds_of_mem_concreteWindow hAc
  have hnum : Real.sqrt (1 - Ac.2) ≤ 3 :=
    (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3)).mpr (by nlinarith)
  have hsqrt : 7 ≤ Real.sqrt (-1 - Ac.1) :=
    (Real.le_sqrt' (by norm_num : (0 : ℝ) < 7)).mpr (by nlinarith)
  have hden : 14 ≤ π * Real.sqrt (-1 - Ac.1) := by
    calc
      14 = 2 * 7 := by norm_num
      _ ≤ π * Real.sqrt (-1 - Ac.1) :=
        mul_le_mul Real.two_le_pi hsqrt (by norm_num) Real.pi_pos.le
  have hdenpos : 0 < π * Real.sqrt (-1 - Ac.1) := by linarith
  unfold rightDensityScale
  apply (div_le_iff₀ hdenpos).mpr
  linarith

lemma gap_lower_of_mem_concreteWindow {Ac : ℝ × ℝ}
    (hAc : Ac ∈ concreteWindow) : 3 ≤ -1 - Ac.2 := by
  obtain ⟨hA0, hA1, hc0, hc1⟩ := bounds_of_mem_concreteWindow hAc
  linarith

/-- Explicit constant associated with the concrete uniform window. -/
def concreteL : ℝ :=
  2 * 2 / (7 / 176 : ℝ) + 4 * 1 / (7 / 176 : ℝ) + 1 / Real.sqrt 3

lemma concreteL_le_203 : concreteL ≤ 203 := by
  have hs : 1 ≤ Real.sqrt 3 :=
    (Real.le_sqrt' (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)
  have hi : 1 / Real.sqrt 3 ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))).mpr hs
  have hr : (2 * 2 / (7 / 176 : ℝ) + 4 * 1 / (7 / 176 : ℝ)) = 1408 / 7 := by
    norm_num
  unfold concreteL
  rw [hr]
  linarith

/-- A fully instantiated compact uniform-window package. -/
theorem concreteUniformWindow :
    UniformWindow concreteWindow (7 / 176 : ℝ) 2 1 3 concreteL where
  hM₀ := by norm_num
  hKL := by norm_num
  hKR := by norm_num
  hg₀ := by norm_num
  hmass := fun _ h => condenserMass_lower_of_mem_concreteWindow h
  hleft := fun _ h => leftDensityScale_le_two_of_mem_concreteWindow h
  hright := fun _ h => rightDensityScale_le_one_of_mem_concreteWindow h
  hgap := fun _ h => gap_lower_of_mem_concreteWindow h
  hLdef := rfl

/-- The explicit global Hölder modulus is at most `203` on the whole compact
rectangle, with no additional analytic hypothesis. -/
theorem globalHolderConstant_le_203 {Ac : ℝ × ℝ} (hAc : Ac ∈ concreteWindow) :
    globalHolderConstant Ac.1 Ac.2 ≤ 203 :=
  (globalHolderConstant_le_of_uniformWindow concreteUniformWindow hAc).trans concreteL_le_203

#print axioms CD005Condenser.condenserMass_lower_of_mem_concreteWindow
#print axioms CD005Condenser.concreteUniformWindow
#print axioms CD005Condenser.globalHolderConstant_le_203

end CD005Condenser
