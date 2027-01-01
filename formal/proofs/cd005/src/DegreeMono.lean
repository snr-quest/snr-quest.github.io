import Probe16
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope CD005Condenser

namespace CD005Envelope

lemma polyE_snoc_zero {n : ℕ} (c : Fin (n + 1) → ℝ) (w : ℝ) :
    polyE (Fin.snoc c 0) w = polyE c w := by
  simp [polyE, Fin.sum_univ_castSucc]

lemma sum_abs_snoc_zero {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 2), |Fin.snoc c 0 k|) = ∑ k : Fin (n + 1), |c k| := by
  simp [Fin.sum_univ_castSucc]

lemma approxE_snoc_zero {n : ℕ} (s : ℝ) (c : Fin (n + 1) → ℝ) :
    approxE s (Fin.snoc c 0) = approxE s c := by
  unfold approxE
  congr 4
  funext w
  rw [polyE_snoc_zero]

lemma quantE_snoc_zero {n : ℕ} (s : ℝ) (B : ℕ) (c : Fin (n + 1) → ℝ) :
    quantE s B (Fin.snoc c 0) = quantE s B c := by
  unfold quantE
  rw [sum_abs_snoc_zero]

lemma dualE_snoc_zero {n : ℕ} (s : ℝ) (B : ℕ) (c : Fin (n + 1) → ℝ) :
    dualE s B (Fin.snoc c 0) = dualE s B c := by
  unfold dualE
  rw [approxE_snoc_zero, quantE_snoc_zero]

lemma analyticE_succ_le (s : ℝ) (n B : ℕ) :
    analyticE s (n + 1) B ≤ analyticE s n B := by
  apply le_analyticE
  intro c
  rw [← dualE_snoc_zero s B c]
  exact analyticE_le_dualE s (n + 1) B (Fin.snoc c 0)

lemma analyticE_le_of_le_degree {n N : ℕ} (h : n ≤ N) (s : ℝ) (B : ℕ) :
    analyticE s N B ≤ analyticE s n B := by
  induction N, h using Nat.le_induction with
  | base => exact le_rfl
  | succ N h ih => exact (analyticE_succ_le s N B).trans ih

end CD005Envelope

#print axioms CD005Envelope.analyticE_le_of_le_degree
