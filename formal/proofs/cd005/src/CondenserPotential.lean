import CondenserBasic
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- Interface for the condenser potential on the real axis.  All fields except
the two derivative identities are elementary; the hard analytic input is the
Cauchy-transform identity producing `hderiv_right` and `hderiv_gap`. -/
structure PotentialSpec (A c R : ℝ) (U : ℝ → ℝ) : Prop where
  hAc : A < c
  hc1 : c < -1
  hR1 : 1 < R
  hderiv_right : ∀ z ∈ Set.Ioo (1 : ℝ) R,
    HasDerivAt U ((z - c) / Real.sqrt (Q A c z)) z
  hderiv_gap : ∀ z ∈ Set.Ioo c (-1 : ℝ),
    HasDerivAt U (-((z - c) / Real.sqrt (Q A c z))) z
  hcont_right : ContinuousOn U (Set.Icc (1 : ℝ) R)
  hcont_gap : ContinuousOn U (Set.Icc c (-1 : ℝ))
  hint_right : IntervalIntegrable
    (fun z : ℝ => (z - c) / Real.sqrt (Q A c z)) volume (1 : ℝ) R
  hint_gap : IntervalIntegrable
    (fun z : ℝ => -((z - c) / Real.sqrt (Q A c z))) volume c (-1 : ℝ)
  hplate_right : ∀ t ∈ Set.Icc (-1 : ℝ) 1, U t = U 1
  hplate_left : ∀ t ∈ Set.Icc A c, U t = U c

/-- The potential difference between the right exterior pole `R` and the
right plate equals `J(c)`. -/
theorem potential_R_sub_plate_right {A c R : ℝ} {U : ℝ → ℝ}
    (h : PotentialSpec A c R U) : U R - U 1 = Jint A R c := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (le_of_lt h.hR1) h.hcont_right h.hderiv_right h.hint_right
  rw [Jint_eq_integral_Q h.hAc h.hc1 h.hR1]
  exact hFTC.symm

/-- The potential difference between the left plate and the right plate
equals `I(c)`. -/
theorem potential_plate_left_sub_plate_right {A c R : ℝ} {U : ℝ → ℝ}
    (h : PotentialSpec A c R U) : U c - U (-1) = Iint A c := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (le_of_lt h.hc1) h.hcont_gap h.hderiv_gap h.hint_gap
  have hneg : (∫ z : ℝ in c..(-1),
      -((z - c) / Real.sqrt (Q A c z))) =
      -(∫ z : ℝ in c..(-1), (z - c) / Real.sqrt (Q A c z)) := by
    rw [intervalIntegral.integral_neg]
  rw [hneg] at hFTC
  rw [Iint_eq_integral_Q h.hAc h.hc1]
  linarith

/-- The potential difference between the left plate and the right exterior
pole equals `I(c) - J(c)`. -/
theorem potential_plate_left_sub_R {A c R : ℝ} {U : ℝ → ℝ}
    (h : PotentialSpec A c R U) : U c - U R = Iint A c - Jint A R c := by
  have h1 := potential_R_sub_plate_right h
  have h2 := potential_plate_left_sub_plate_right h
  have h1eq : U (-1) = U 1 := h.hplate_right (-1) (by constructor <;> norm_num)
  linarith

/-- Value of the condenser potential `v = U - U(R)` on the two plates. -/
theorem potential_shifted_plate_values {A c R : ℝ} {U : ℝ → ℝ}
    (h : PotentialSpec A c R U) :
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, U t - U R = -Jint A R c) ∧
    (∀ t ∈ Set.Icc A c, U t - U R = Iint A c - Jint A R c) := by
  constructor
  · intro t ht
    have htr := h.hplate_right t ht
    have hJ := potential_R_sub_plate_right h
    linarith
  · intro t ht
    have htl := h.hplate_left t ht
    have hI := potential_plate_left_sub_R h
    linarith

end CD005Condenser

#print axioms CD005Condenser.potential_R_sub_plate_right
#print axioms CD005Condenser.potential_plate_left_sub_R
