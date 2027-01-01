import CondenserBasic
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- The upper-half-plane boundary value of `Y(z) = ∏ √(z-r_i)` on the cuts
under the principal-sqrt convention: `+i√(-Q)` on the right plate and
`-i√(-Q)` on the left plate. -/
def yUpper (A c x : ℝ) : ℂ :=
  (if c < x then (1 : ℂ) else -1) * Complex.I *
    (Real.sqrt (-Q A c x) : ℂ)

/-- Boundary value of `F(z) = (z-c)/Y(z)` from the upper half-plane on cuts. -/
def Fupper (A c x : ℝ) : ℂ :=
  ((x - c : ℝ) : ℂ) / yUpper A c x

/-- Boundary value of `F` from the lower half-plane on cuts. -/
def Flower (A c x : ℝ) : ℂ :=
  ((x - c : ℝ) : ℂ) / (-yUpper A c x)

lemma yUpper_ne_zero {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hpl : (A < x ∧ x < c) ∨ (-1 < x ∧ x < 1)) : yUpper A c x ≠ 0 := by
  rcases hpl with ⟨hAx, hxc⟩ | ⟨h1x, hx1⟩
  · have hQ : Q A c x < 0 := Q_neg_on_left_plate hAc hc1 hAx hxc
    have hneg : 0 < -Q A c x := by linarith
    have hs : (Real.sqrt (-Q A c x) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hneg))
    have hsign : ¬ c < x := by linarith
    simp only [yUpper, hsign, ite_false]
    apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num
      · exact Complex.I_ne_zero
    · exact hs
  · have hQ : Q A c x < 0 := Q_neg_on_right_plate hAc hc1 h1x hx1
    have hneg : 0 < -Q A c x := by linarith
    have hs : (Real.sqrt (-Q A c x) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hneg))
    have hcx : c < x := by linarith
    simp only [yUpper, hcx, ite_true]
    apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num
      · exact Complex.I_ne_zero
    · exact hs

lemma Fupper_sub_Flower {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hpl : (A < x ∧ x < c) ∨ (-1 < x ∧ x < 1)) :
    Fupper A c x - Flower A c x = 2 * (((x - c : ℝ) : ℂ) / yUpper A c x) := by
  have hy : yUpper A c x ≠ 0 := yUpper_ne_zero hAc hc1 hpl
  dsimp [Fupper, Flower]
  field_simp [hy]
  ring

/-- Exact Plemelj jump identity: across either plate the jump of
`(x-c)/Y` equals `-2π i μ_c(x)`. -/
theorem jump_eq_muDens {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hpl : (A < x ∧ x < c) ∨ (-1 < x ∧ x < 1)) :
    Fupper A c x - Flower A c x =
      -((2 * π * Complex.I : ℂ)) * (muDens A c x : ℂ) := by
  have hQneg : Q A c x < 0 := by
    rcases hpl with ⟨hAx, hxc⟩ | ⟨h1x, hx1⟩
    · exact Q_neg_on_left_plate hAc hc1 hAx hxc
    · exact Q_neg_on_right_plate hAc hc1 h1x hx1
  have hneg : 0 < -Q A c x := by linarith
  have hs : 0 < Real.sqrt (-Q A c x) := Real.sqrt_pos.mpr hneg
  have hR : (Real.sqrt (-Q A c x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [Fupper_sub_Flower hAc hc1 hpl]
  rcases hpl with ⟨hAx, hxc⟩ | ⟨h1x, hx1⟩
  · have hsign : ¬ c < x := by linarith
    have habs : |x - c| = c - x := by
      rw [abs_of_neg (by linarith)]
      ring
    dsimp [yUpper, muDens]
    simp only [hsign, ite_false]
    rw [habs]
    push_cast
    field_simp [hR, hpi]
    ring_nf
    rw [Complex.I_sq]
    ring
  · have hsign : c < x := by linarith
    have habs : |x - c| = x - c := abs_of_pos (by linarith)
    dsimp [yUpper, muDens]
    simp only [hsign, ite_true]
    rw [habs]
    push_cast
    field_simp [hR, hpi]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The Cauchy transform of the condenser density, written as the sum of the
two plate interval integrals. -/
def cauchyTransform (A c : ℝ) (z : ℝ) : ℝ :=
  (∫ x in A..c, muDens A c x / (z - x)) +
    (∫ x in (-1)..1, muDens A c x / (z - x))

/-- The remaining complex-analytic theorem (Cauchy-transform/Plemelj
inversion): off the cuts, the Cauchy transform of the jump density equals the
algebraic function `(z-c)/√Q(z)` (with sign on the left gap). -/
def CauchyTransformIdentity (A c : ℝ) : Prop :=
  A < c ∧ c < -1 ∧
    (∀ z : ℝ, 1 < z → cauchyTransform A c z = (z - c) / Real.sqrt (Q A c z)) ∧
    (∀ z : ℝ, c < z → z < -1 →
      cauchyTransform A c z = -((z - c) / Real.sqrt (Q A c z)))

end CD005Condenser

#print axioms CD005Condenser.jump_eq_muDens
