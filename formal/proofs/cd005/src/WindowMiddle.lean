import ConcreteWindowDichotomy
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar
open CD005ScalarEnvelope CD005Envelope CD005Condenser

namespace CD005Envelope

/-- The concrete compact-window lower bound expressed with the maximal
balanced scalar envelope `W`. -/
theorem exists_delta_W_log_lower_uniform_on_compact_window
    {s x₀ Xmax η : ℝ} {cLo cHi : ℝ}
    (hsW : s ∈ Set.Icc sLo sHi) (hle : cLo ≤ cHi)
    (hdomK : ∀ c ∈ Set.Icc cLo cHi, A s < c ∧ c < -1)
    (hPpos : ∀ c ∈ Set.Icc cLo cHi, 0 < Iint (A s) c - Jint (A s) (R s) c)
    (hI : ContinuousOn (fun c => Iint (A s) c) (Set.Icc cLo cHi))
    (hJ : ContinuousOn (fun c => Jint (A s) (R s) c) (Set.Icc cLo cHi))
    (hIeqJ_hi : Iint (A s) cHi = Jint (A s) (R s) cHi)
    (hη : 0 < η) (hx₀ : 0 < x₀) (hXmax : 0 < Xmax)
    (h1 : ¬ rhoOfX Xmax ≤ Jint (A s) (R s) cHi)
    (h2 : rhoOfX x₀ ≤ Iint (A s) cLo) :
    ∃ δ : ℝ, 0 < δ ∧ δ * Xmax / 2 ≤ η / 4 ∧
      ∃ N0 C0 : ℕ, 0 < C0 ∧
        ∀ n : ℕ, N0 ≤ n → ∀ B : ℕ, 1 ≤ B → ∀ C : ℕ, C0 ≤ C →
          allowed C (Plan.mk n B) → x₀ ≤ x C (Plan.mk n B) →
          x C (Plan.mk n B) ≤ Xmax →
          -Real.sqrt (C : ℝ) * W (fun c => Iint (A s) c)
              (fun c => Jint (A s) (R s) c) cLo cHi (x C (Plan.mk n B)) -
            η * Real.sqrt (C : ℝ) ≤
          Real.log (analyticE s n B) := by
  obtain ⟨δ, hδ, hδX, N0, C0, hC0, hbound⟩ :=
    exists_delta_analyticE_log_lower_uniform_on_compact_window
      hsW isCompact_Icc hdomK hPpos hI hJ hη hXmax
  refine ⟨δ, hδ, hδX, N0, C0, hC0, ?_⟩
  intro n hn B hB C hC hp hx0 hx
  have hCpos : 0 < C := hC0.trans_le hC
  have hxpos : 0 < x C (Plan.mk n B) := CD005Gap.x_pos hCpos _
  have hx2 : (x C (Plan.mk n B)) ^ 2 ≤ Xmax ^ 2 := by
    nlinarith [hxpos, hx, hXmax]
  have hrho : rhoOfX Xmax ≤ rhoOfX (x C (Plan.mk n B)) := by
    unfold rhoOfX
    rw [div_le_div_iff₀ (pow_pos hXmax 2) (pow_pos hxpos 2)]
    nlinarith [CD005ScalarEnvelope.log_two_pos]
  have h1x : ¬ rhoOfX (x C (Plan.mk n B)) ≤ Jint (A s) (R s) cHi := by
    intro hle1
    exact h1 (hrho.trans hle1)
  have hx0sq : x₀ ^ 2 ≤ (x C (Plan.mk n B)) ^ 2 := by
    nlinarith [hx0, hxpos, hx₀]
  have hrhoLo : rhoOfX (x C (Plan.mk n B)) ≤ rhoOfX x₀ := by
    unfold rhoOfX
    rw [div_le_div_iff₀ (pow_pos hxpos 2) (pow_pos hx₀ 2)]
    nlinarith [CD005ScalarEnvelope.log_two_pos]
  have h2x : rhoOfX (x C (Plan.mk n B)) ≤ Iint (A s) cLo := hrhoLo.trans h2
  have hIhi : Iint (A s) cHi ≤ rhoOfX (x C (Plan.mk n B)) := by
    rw [hIeqJ_hi]
    exact (lt_of_not_ge h1x).le
  have hex : ∃ c ∈ Set.Icc cLo cHi, Iint (A s) c = rhoOfX (x C (Plan.mk n B)) :=
    exists_I_eq_of_mem hle hI hIhi h2x
  have hdmem := cOfRho_mem (I := fun c => Iint (A s) c) hex
  have hb := hbound n hn B hB C hC hp hx _ hdmem
  rw [W_eq_maxRate_at_cOfRho hle hI hIeqJ_hi hxpos h1x h2x]
  exact hb

end CD005Envelope

#print axioms CD005Envelope.exists_delta_W_log_lower_uniform_on_compact_window
