import CondenserQuantile
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- If the total mass is one, the raw quantile integral is exactly the
unnormalised two-plate logarithmic potential. -/
theorem global_quantile_log_integral_of_mass_one {A c z u₀ : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hM : condenserMass A c = 1)
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (hz : z = globalQuantile hAc hc1 u₀) :
    (∫ u in (0 : ℝ)..1, Real.log |z - globalQuantile hAc hc1 u|) =
      globalLogPotential A c z := by
  rw [global_quantile_log_integral hAc hc1 hu₀ hz, hM, div_one]

/-- Global nodal bound specialized to the normalized condenser measure. -/
theorem global_nodal_bound_of_mass_one {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    let t := globalQuantile hAc hc1
    let L := globalHolderConstant A c
    abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval (t u)) ≤
      Real.exp ((n + 1 : ℕ) *
        (globalLogPotential A c (t u) +
          (4 * L + 2 * Real.log (n + 1 : ℕ)) / (n + 1 : ℕ))) := by
  have h := global_nodal_bound hAc hc1 hu n
  dsimp only at h ⊢
  simp only [hM, div_one] at h ⊢
  exact h

/-- Exterior potential identity specialized to total mass one. -/
theorem global_quantile_log_integral_of_one_lt_of_mass_one {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hM : condenserMass A c = 1) (hz : 1 < z) :
    (∫ u in (0 : ℝ)..1, Real.log |z - globalQuantile hAc hc1 u|) =
      globalLogPotential A c z := by
  rw [global_quantile_log_integral_of_one_lt hAc hc1 hz, hM, div_one]

/-- Exterior two-sided nodal estimate specialized to total mass one. -/
theorem global_nodal_abs_bounds_below_potential_of_mass_one {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hM : condenserMass A c = 1) (hz : 1 < z) (n : ℕ) :
    let t := globalQuantile hAc hc1
    let D : ℝ := (n + 1 : ℕ)
    let E : ℝ := (abs (Real.log (abs (z - A))) + abs (Real.log (abs (z - 1)))) / D
    Real.exp (D * (globalLogPotential A c z - E)) ≤
        abs ((Lagrange.nodal (Finset.range n)
          (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z) ∧
      abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z) ≤
        Real.exp (D * (globalLogPotential A c z + E)) := by
  have h := global_nodal_abs_bounds_below_potential hAc hc1 hz n
  dsimp only at h ⊢
  simp only [hM, div_one] at h ⊢
  exact h

/-- Explicit bounds sufficient for a uniform modulus on a parameter set.
The analytic work of establishing these bounds on a compact scalar window is
intentionally isolated from the quantile construction. -/
structure UniformWindow (P : Set (ℝ × ℝ)) (M₀ KL KR g₀ L : ℝ) : Prop where
  hM₀ : 0 < M₀
  hKL : 0 ≤ KL
  hKR : 0 ≤ KR
  hg₀ : 0 < g₀
  hmass : ∀ Ac ∈ P, M₀ ≤ condenserMass Ac.1 Ac.2
  hleft : ∀ Ac ∈ P, leftDensityScale Ac.1 Ac.2 ≤ KL
  hright : ∀ Ac ∈ P, rightDensityScale Ac.1 Ac.2 ≤ KR
  hgap : ∀ Ac ∈ P, g₀ ≤ -1 - Ac.2
  hLdef : L = 2 * KL / M₀ + 4 * KR / M₀ + 1 / Real.sqrt g₀

/-- A uniform-window package bounds the explicit global Hölder constant. -/
theorem globalHolderConstant_le_of_uniformWindow {P : Set (ℝ × ℝ)} {M₀ KL KR g₀ L : ℝ}
    (h : UniformWindow P M₀ KL KR g₀ L) {Ac : ℝ × ℝ} (hAc : Ac ∈ P) :
    globalHolderConstant Ac.1 Ac.2 ≤ L := by
  have hM := h.hmass Ac hAc
  have hscaleL := h.hleft Ac hAc
  have hscaleR := h.hright Ac hAc
  have hgap := h.hgap Ac hAc
  have h₁ : 2 * leftDensityScale Ac.1 Ac.2 / condenserMass Ac.1 Ac.2 ≤ 2 * KL / M₀ := by
    apply div_le_div₀ (mul_nonneg (by norm_num) h.hKL)
      (mul_le_mul_of_nonneg_left hscaleL (by norm_num)) h.hM₀ hM
  have h₂ : 4 * rightDensityScale Ac.1 Ac.2 / condenserMass Ac.1 Ac.2 ≤ 4 * KR / M₀ := by
    apply div_le_div₀ (mul_nonneg (by norm_num) h.hKR)
      (mul_le_mul_of_nonneg_left hscaleR (by norm_num)) h.hM₀ hM
  have h₃ : 1 / Real.sqrt (-1 - Ac.2) ≤ 1 / Real.sqrt g₀ :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr h.hg₀) (Real.sqrt_le_sqrt hgap)
  rw [h.hLdef]
  unfold globalHolderConstant
  exact add_le_add (add_le_add h₁ h₂) h₃

#print axioms CD005Condenser.global_quantile_log_integral_of_mass_one
#print axioms CD005Condenser.global_nodal_bound_of_mass_one
#print axioms CD005Condenser.global_quantile_log_integral_of_one_lt_of_mass_one
#print axioms CD005Condenser.global_nodal_abs_bounds_below_potential_of_mass_one
#print axioms CD005Condenser.globalHolderConstant_le_of_uniformWindow

end CD005Condenser
