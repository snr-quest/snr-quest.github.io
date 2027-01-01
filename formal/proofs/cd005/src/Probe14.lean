import Probe13
import CompactMinimax
import ModelPoleUnconditional
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope CD005Condenser

namespace CD005Envelope

lemma approxE_eq_approxErr (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) :
    approxE s c = CD005CompactMinimax.approxErr s c := by
  rfl

lemma quantE_eq_quantErr (s : ℝ) (B : ℕ) {n : ℕ} (c : Fin (n + 1) → ℝ) :
    quantE s B c = CD005CompactMinimax.quantErr s B c := by
  rfl

lemma dualE_eq_dualObj (s : ℝ) (B : ℕ) {n : ℕ} (c : Fin (n + 1) → ℝ) :
    dualE s B c = CD005CompactMinimax.dualObj s (Plan.mk n B) c := by
  rfl

lemma analyticE_eq_analyticRadius (s : ℝ) (n B : ℕ) :
    analyticE s n B = CD005CompactMinimax.analyticRadius s (Plan.mk n B) := by
  rfl

/-- Minimax lower bound (`CD-005-SL2` direction) in the `analyticE` language. -/
theorem analyticE_le_radius {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (n B : ℕ) (hB : 1 ≤ B) :
    analyticE s n B ≤ radius s (Plan.mk n B) := by
  rw [analyticE_eq_analyticRadius]
  exact CD005CompactMinimax.analyticRadius_le_radius hs0 hs8 n B hB

/-- Minimax upper bound (`CD-005-SL1` direction) in the `analyticE` language. -/
theorem radius_le_analyticE {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {n B : ℕ} (hB : 1 ≤ B) :
    radius s (Plan.mk n B) ≤ analyticE s n B := by
  rw [analyticE_eq_analyticRadius]
  exact CD005CompactMinimax.minimaxUpper s hs0 hs8 (Plan.mk n B) (by show 0 < B; omega)

/-- Unconditional `dualE` dichotomy: the `PotentialNodeModel` hypothesis is
discharged by m4's plate-constancy theorem. -/
theorem dualE_dichotomy_unconditional
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {c : ℝ} (hAc : A s < c) (hc1 : c < -1)
    {δ : ℝ} (hδ : 0 < δ)
    (hδI : δ < Iint (A s) c - Jint (A s) (R s) c) :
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
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  exact dualE_dichotomy_of_modelPoleApprox hs0 hs8 hc1
    (CD005Nodal.eventual_modelPole_lower_bound_unconditional hAc hc1 hR1 hδ hδI)

/-- Unconditional `analyticE` dichotomy. -/
theorem analyticE_dichotomy_unconditional
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {c : ℝ} (hAc : A s < c) (hc1 : c < -1)
    {δ : ℝ} (hδ : 0 < δ)
    (hδI : δ < Iint (A s) c - Jint (A s) (R s) c) :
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
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  exact analyticE_dichotomy_of_modelPoleApprox hs0 hs8 hc1
    (CD005Nodal.eventual_modelPole_lower_bound_unconditional hAc hc1 hR1 hδ hδI)

end CD005Envelope
