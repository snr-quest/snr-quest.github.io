import Probe11
import ModelPoleLowerBound
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope CD005Condenser

namespace CD005Envelope

lemma epsRes_nonneg {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) (n : ℕ) :
    0 ≤ (308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
      (3072 / zScale s) *
        ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
          (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))) := by
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  have hbm : 0 ≤ yBandMax s := by
    rw [yBandMax_eq hs0 hs8]
    linarith [Real.cos_le_one (π / 8 + π * s)]
  have h1 : 0 ≤ (308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) := by
    apply mul_nonneg (by norm_num)
    exact pow_nonneg (div_nonneg hbm (by norm_num)) _
  have h2 : 0 ≤ (3072 / zScale s) *
      ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
        (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))) := by
    have hzs : 0 < zScale s := zScale_pos hs0 hs8
    have hr : 0 ≤ poleRz (R s) := (poleRz_pos hR1).le
    have hsq : 0 < Real.sqrt ((R s) ^ 2 - 1) := sqrt_sq_sub_one_pos hR1
    have hR1' : 0 < R s - 1 := by linarith
    have hnum : 0 ≤ (poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) :=
      mul_nonneg (pow_nonneg hr _) (by linarith)
    have hden : 0 < Real.sqrt ((R s) ^ 2 - 1) * (R s - 1) := mul_pos hsq hR1'
    exact mul_nonneg (by positivity) (div_nonneg hnum hden.le)
  exact add_nonneg h1 h2

/-- The exact lower transport composed with any asymptotic model-pole bound.

For fixed `s`, condenser endpoint `c ∈ (A s, -1)` and margin `δ`, if
`ModelPoleApprox m (R s) (A s) c` satisfies the strict-gap dichotomy with
rates `Jint` and `Iint - Jint`, then eventually every coefficient vector
`coef` satisfies a dual-error dichotomy:
either the exponential `exp (-(n+2)(J+δ))` is dominated by the transported
band error bound, or `exp ((n+2)(I-J-δ))` is dominated by the transported
plate bound. -/
theorem dualE_dichotomy_of_modelPoleApprox
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {c : ℝ} (hc1 : c < -1)
    {δ : ℝ}
    (hmp : ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m (R s) (A s) c P ε M →
        Real.exp (-(m : ℝ) * (Jint (A s) (R s) c + δ)) < ε ∨
          Real.exp ((m : ℝ) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) < M) :
    ∃ C1 C2 C3 C4 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (B : ℕ), 1 ≤ B → ∀ (coef : Fin (n + 1) → ℝ),
        (Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) <
            C1 * ((n : ℝ) + 2) * dualE s B coef +
              C2 * ((n : ℝ) + 2) *
                ((308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
                  (3072 / zScale s) *
                    ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
                      (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1)))) ∨
         Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) <
            C3 * (1 + dualE s B coef / (epsBE B * gainNorm s)) + C4 * ((n : ℝ) + 1)) := by
  obtain ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hfamil⟩ :=
    exists_modelPoleApprox_of_dualE hs0 hs8
  refine ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, ?_⟩
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp hmp
  refine Filter.eventually_atTop.2 ⟨M0, fun n hn => ?_⟩
  intro B hB coef
  obtain ⟨P, hdeg, hband, hplate⟩ := hfamil hB coef
  set epsb : ℝ := C1 * ((n : ℝ) + 2) * dualE s B coef +
      C2 * ((n : ℝ) + 2) *
        ((308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
          (3072 / zScale s) *
            ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
              (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1)))) with hepsb
  set Mb : ℝ :=
      C3 * (1 + dualE s B coef / (epsBE B * gainNorm s)) + C4 * ((n : ℝ) + 1) with hMb
  have hU : 0 ≤ dualE s B coef := dualE_nonneg s B coef
  have hrem : 0 ≤ (308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
      (3072 / zScale s) *
        ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
          (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))) :=
    epsRes_nonneg hs0 hs8 n
  have hmb_nonneg : 0 ≤ dualE s B coef / (epsBE B * gainNorm s) := by
    apply div_nonneg hU
    exact (mul_pos (epsBE_pos hB) (gainNorm_pos hs0 hs8)).le
  have hepsb_nonneg : 0 ≤ epsb := by
    rw [hepsb]
    have hterm1 : 0 ≤ C1 * ((n : ℝ) + 2) * dualE s B coef :=
      mul_nonneg (mul_nonneg hC1.le (by positivity)) hU
    have hterm2 : 0 ≤ C2 * ((n : ℝ) + 2) * _ :=
      mul_nonneg (mul_nonneg hC2.le (by positivity)) hrem
    linarith
  have hMb_nonneg : 0 ≤ Mb := by
    rw [hMb]
    have hterm1 : 0 ≤ C3 * (1 + dualE s B coef / (epsBE B * gainNorm s)) :=
      mul_nonneg hC3.le (by linarith)
    have hterm2 : 0 ≤ C4 * ((n : ℝ) + 1) :=
      mul_nonneg hC4.le (by positivity)
    linarith
  have hmodel : ModelPoleApprox (n + 2) (R s) (A s) c P epsb Mb := by
    refine ⟨?_, hepsb_nonneg, hMb_nonneg, ?_, ?_⟩
    · omega
    · intro x hx
      exact hband x hx
    · intro x hx
      exact hplate x ⟨hx.1, by linarith [hx.2, hc1]⟩
  have hstep := hM0 (n + 2) (by omega) P epsb Mb hmodel
  have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hstep
  rcases hstep with h1 | h2
  · left
    have heq : -(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ)) =
        -((n : ℝ) + 2) * (Jint (A s) (R s) c + δ) := by ring
    rw [heq]
    simpa [hepsb] using h1
  · right
    simpa [hMb] using h2

/-- The same dichotomy from a checked `PotentialNodeModel` (the exact
hypothesis discharged unconditionally in the model-pole direction). -/
theorem dualE_dichotomy_of_potentialNodeModel
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {c : ℝ} (hc1 : c < -1)
    {δ : ℝ} (hδ : 0 < δ)
    (hδI : δ < Iint (A s) c - Jint (A s) (R s) c)
    (model : PotentialNodeModel (A s) c (R s)) :
    ∃ C1 C2 C3 C4 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (B : ℕ), 1 ≤ B → ∀ (coef : Fin (n + 1) → ℝ),
        (Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) <
            C1 * ((n : ℝ) + 2) * dualE s B coef +
              C2 * ((n : ℝ) + 2) *
                ((308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
                  (3072 / zScale s) *
                    ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
                      (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1)))) ∨
         Real.exp (((n : ℝ) + 2) * ((Iint (A s) c - Jint (A s) (R s) c) - δ)) <
            C3 * (1 + dualE s B coef / (epsBE B * gainNorm s)) + C4 * ((n : ℝ) + 1)) :=
  dualE_dichotomy_of_modelPoleApprox hs0 hs8 hc1
    (eventual_modelPole_lower_bound_of_potentialNodeModel model hδ hδI)

end CD005Envelope

#print axioms CD005Envelope.exists_modelPoleApprox_of_dualE
#print axioms CD005Envelope.sup_target_sub_Qfun_le
#print axioms CD005Envelope.dualE_dichotomy_of_modelPoleApprox
#print axioms CD005Envelope.dualE_dichotomy_of_potentialNodeModel
