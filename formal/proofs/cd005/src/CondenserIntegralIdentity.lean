import CondenserRealValues
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma integral_mu_div_x_sub_z_eq_neg (A c z p q : ℝ) :
    (∫ x in p..q, (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ))) =
      -((∫ x in p..q, muDens A c x / (z - x) : ℝ) : ℂ) := by
  have hpt : ∀ x : ℝ, (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ)) =
      -((muDens A c x / (z - x) : ℝ) : ℂ) := by
    intro x
    by_cases hxz : x = z
    · subst x; simp
    · have h1 : z - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxz)
      have h2 : (x : ℂ) - (z : ℂ) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        exact hxz (by linarith)
      have hcast : ((muDens A c x / (z - x) : ℝ) : ℂ) =
          (muDens A c x : ℂ) / ((z : ℂ) - (x : ℂ)) := by
        push_cast
        rfl
      rw [hcast]
      have hnegden : ((x : ℂ) - (z : ℂ)) = -((z : ℂ) - (x : ℂ)) := by ring
      rw [hnegden]
      have hdenne : ((z : ℂ) - (x : ℂ)) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        exact hxz (by linarith)
      field_simp [hdenne]
  have hcongr : (∫ x in p..q, (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ))) =
      ∫ x in p..q, -((muDens A c x / (z - x) : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hpt x
  rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_ofReal]

end CD005Cauchy
