import Probe12
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope CD005Condenser

namespace CD005Envelope

/-- The transported duality dichotomy holds for the infimum
`analyticE s n B = sInf (range (dualE s B ·))` as well, with weak inequalities.
The constants `C1..C4` are independent of the coefficient vector. -/
theorem analyticE_dichotomy_of_modelPoleApprox
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {c : ℝ} (hc1 : c < -1)
    {δ : ℝ}
    (hmp : ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m (R s) (A s) c P ε M →
        Real.exp (-(m : ℝ) * (Jint (A s) (R s) c + δ)) < ε ∨
          Real.exp ((m : ℝ) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) < M) :
    ∃ C1 C2 C3 C4 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (B : ℕ), 1 ≤ B →
        (Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) ≤
            C1 * ((n : ℝ) + 2) * analyticE s n B +
              C2 * ((n : ℝ) + 2) *
                ((308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
                  (3072 / zScale s) *
                    ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
                      (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))))) ∨
        (Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) ≤
            C3 * (1 + analyticE s n B / (epsBE B * gainNorm s)) + C4 * ((n : ℝ) + 1)) := by
  obtain ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hfam⟩ :=
    dualE_dichotomy_of_modelPoleApprox hs0 hs8 hc1 hmp
  refine ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, ?_⟩
  filter_upwards [hfam] with n hn B hB
  by_contra hnot
  rw [not_or, not_le, not_le] at hnot
  obtain ⟨hlt1, hlt2⟩ := hnot
  set epsr : ℝ := (308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
      (3072 / zScale s) *
        ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
          (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))) with hepsr
  have hlam : 0 < epsBE B * gainNorm s :=
    mul_pos (epsBE_pos hB) (gainNorm_pos hs0 hs8)
  set Rval : ℝ := analyticE s n B with hRval
  set a : ℝ := C1 * ((n : ℝ) + 2) with ha
  set b : ℝ := C2 * ((n : ℝ) + 2) * epsr with hb
  have ha_pos : 0 < a := by rw [ha]; positivity
  have hc_pos : 0 < C3 / (epsBE B * gainNorm s) := div_pos hC3 hlam
  -- the two right-hand sides as affine functions of `Rval`
  have hrhs2 : C3 * (1 + Rval / (epsBE B * gainNorm s)) + C4 * ((n : ℝ) + 1) =
      (C3 / (epsBE B * gainNorm s)) * Rval + (C3 + C4 * ((n : ℝ) + 1)) := by
    field_simp [hlam.ne']
    ring
  set d : ℝ := C3 + C4 * ((n : ℝ) + 1) with hd
  -- strict gaps
  have hgap1 : 0 < Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) - (a * Rval + b) := by
    have : a * Rval + b < Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) := by
      simpa [Rval, a, b, epsr] using hlt1
    linarith
  have hgap2 : 0 < Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
      ((C3 / (epsBE B * gainNorm s)) * Rval + d) := by
    have h := hlt2
    rw [hrhs2] at h
    linarith
  set d1 : ℝ := (Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) - (a * Rval + b)) /
      (2 * a) with hd1
  set d2 : ℝ := (Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
      ((C3 / (epsBE B * gainNorm s)) * Rval + d)) / (2 * (C3 / (epsBE B * gainNorm s))) with hd2
  have hd1pos : 0 < d1 := by rw [hd1]; exact div_pos hgap1 (by positivity)
  have hd2pos : 0 < d2 := by rw [hd2]; exact div_pos hgap2 (by positivity)
  set delta : ℝ := min d1 d2 with hdelta
  have hdeltapos : 0 < delta := lt_min hd1pos hd2pos
  have hnonempty : (Set.range (fun coef : Fin (n + 1) → ℝ => dualE s B coef)).Nonempty :=
    ⟨dualE s B (fun _ => 0), ⟨fun _ => 0, rfl⟩⟩
  have hlt : analyticE s n B < analyticE s n B + delta := by linarith
  obtain ⟨u, hu, hult⟩ := exists_lt_of_csInf_lt hnonempty hlt
  rcases hu with ⟨coef, rfl⟩
  -- both affine upper bounds are still strictly below the exponentials at `u`
  have hU1 : a * dualE s B coef + b <
      Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) := by
    have hmul : a * dualE s B coef < a * (Rval + delta) := by
      have := mul_lt_mul_of_pos_left hult ha_pos
      linarith
    have hd1le : delta ≤ d1 := min_le_left _ _
    have had : a * delta ≤ (Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) -
        (a * Rval + b)) / 2 := by
      have hthis := mul_le_mul_of_nonneg_left hd1le ha_pos.le
      have heq : a * d1 = (Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) -
          (a * Rval + b)) / 2 := by
        rw [hd1]; field_simp [ha_pos.ne']
      linarith [hthis, heq]
    linarith [hmul, had, hgap1]
  have hU2 : (C3 / (epsBE B * gainNorm s)) * dualE s B coef + d <
      Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) := by
    have hmul : (C3 / (epsBE B * gainNorm s)) * dualE s B coef <
        (C3 / (epsBE B * gainNorm s)) * (Rval + delta) := by
      have := mul_lt_mul_of_pos_left hult hc_pos
      linarith
    have hd2le : delta ≤ d2 := min_le_right _ _
    have had : (C3 / (epsBE B * gainNorm s)) * delta ≤
        (Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
          ((C3 / (epsBE B * gainNorm s)) * Rval + d)) / 2 := by
      have hthis := mul_le_mul_of_nonneg_left hd2le hc_pos.le
      have heq : (C3 / (epsBE B * gainNorm s)) * d2 =
          (Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
            ((C3 / (epsBE B * gainNorm s)) * Rval + d)) / 2 := by
        rw [hd2]
        field_simp [hlam.ne', hc_pos.ne']
        rw [mul_div_cancel_left₀ _ hlam.ne']
      linarith [hthis, heq]
    linarith [hmul, had, hgap2]
  -- contradict the pointwise dichotomy at this coefficient vector
  have hco := hn B hB coef
  have hrew : C3 * (1 + dualE s B coef / (epsBE B * gainNorm s)) + C4 * ((n : ℝ) + 1) =
      (C3 / (epsBE B * gainNorm s)) * dualE s B coef + d := by
    rw [hd]
    field_simp [hlam.ne']
    ring
  rcases hco with hh | hh
  · have hh' : Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) <
        a * dualE s B coef + b := by
      simpa [a, b, epsr] using hh
    linarith
  · rw [hrew] at hh
    linarith

/-- `analyticE` version of the unconditional-model interface. -/
theorem analyticE_dichotomy_of_potentialNodeModel
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {c : ℝ} (hc1 : c < -1)
    {δ : ℝ} (hδ : 0 < δ)
    (hδI : δ < Iint (A s) c - Jint (A s) (R s) c)
    (model : PotentialNodeModel (A s) c (R s)) :
    ∃ C1 C2 C3 C4 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (B : ℕ), 1 ≤ B →
        (Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) ≤
            C1 * ((n : ℝ) + 2) * analyticE s n B +
              C2 * ((n : ℝ) + 2) *
                ((308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
                  (3072 / zScale s) *
                    ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
                      (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))))) ∨
        (Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) ≤
            C3 * (1 + analyticE s n B / (epsBE B * gainNorm s)) + C4 * ((n : ℝ) + 1)) :=
  analyticE_dichotomy_of_modelPoleApprox hs0 hs8 hc1
    (eventual_modelPole_lower_bound_of_potentialNodeModel model hδ hδI)

end CD005Envelope

#print axioms CD005Envelope.analyticE_dichotomy_of_modelPoleApprox
#print axioms CD005Envelope.analyticE_dichotomy_of_potentialNodeModel
