import TriRegimeScalar
import WindowMiddle
import BudgetBounds
import QuantNear
import LowerBootstrap
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar
open CD005ScalarEnvelope CD005Envelope CD005Condenser

namespace CD005Envelope

lemma radius_pos_log_le_of_analyticE {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {C : ℕ} {p : Plan} (hp : allowed C p) :
    0 < radius s p ∧ Real.log (analyticE s p.n p.bits) ≤ Real.log (radius s p) := by
  have hB : 1 ≤ p.bits := by have := hp.1; omega
  have hAn : 0 < analyticE s p.n p.bits := analyticEPositive hs0 hs8 hB
  have hplan : Plan.mk p.n p.bits = p := by cases p; rfl
  have hge : analyticE s p.n p.bits ≤ radius s p := by
    have hge := analyticE_le_radius hs0 hs8 p.n p.bits hB
    rwa [hplan] at hge
  exact ⟨hAn.trans_le hge, Real.log_le_log hAn hge⟩

/-- Assemble the three-regime weak lower model and apply the sharp bootstrap.
Only the small-allocation lower estimate and upper competitor are external. -/
theorem pointwise_lower_of_tri
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {I J : ℝ → ℝ} {cLo cHi cb U : ℝ}
    (hle : cLo ≤ cHi) (hcbLo : cLo < cb) (hcbHi : cb ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hJcont : ContinuousOn J (Set.Icc cLo cHi))
    (hIstrict : StrictAntiOn I (Set.Icc cLo cHi))
    (hJanti : AntitoneOn J (Set.Icc cLo cHi))
    (hPanti : AntitoneOn (fun z => I z - J z) (Set.Icc cLo cHi))
    (hIeqJ_hi : I cHi = J cHi)
    (hIpos : ∀ c ∈ Set.Icc cLo cHi, 0 < I c)
    (hJpos : ∀ c ∈ Set.Icc cLo cHi, 0 < J c)
    (hstrictPhi : ∀ c ∈ Set.Icc cLo cHi, c ≠ cb →
      J c / Real.sqrt (I c) < J cb / Real.sqrt (I cb))
    (hU : 0 < U) (hsmall : U * branchX (I cLo) / 2 < branchPeak (I cb) (J cb))
    (hLowerSmall : ∀ η : ℝ, 0 < η → ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∀ p : Plan, optimal s C p → x C p < branchX (I cLo) →
      0 < radius s p ∧ -Real.sqrt C * (U * x C p / 2) - η * Real.sqrt C ≤
        Real.log (radius s p))
    (hLowerMid : ∀ η : ℝ, 0 < η → ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∀ p : Plan, optimal s C p → branchX (I cLo) ≤ x C p → x C p < branchX (I cHi) →
      0 < radius s p ∧
        -Real.sqrt C * W I J cLo cHi (x C p) - η * Real.sqrt C ≤
          Real.log (radius s p))
    (hUpper : ∀ η : ℝ, 0 < η → ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∃ v : Plan, allowed C v ∧ 0 < radius s v ∧
        Real.log (radius s v) ≤
          -Real.sqrt C * (branchPeak (I cb) (J cb) - η) + η * Real.sqrt C) :
    ∀ η : ℝ, 0 < η → ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∀ p : Plan, optimal s C p → 0 < radius s p ∧
        -Real.sqrt C * branchE (I cb) (J cb) (x C p) - η * Real.sqrt C ≤
          Real.log (radius s p) := by
  have hcHi : cHi ∈ Set.Icc cLo cHi := ⟨hle, le_rfl⟩
  have hcb : cb ∈ Set.Icc cLo cHi := ⟨hcbLo.le, hcbHi⟩
  have hPhi : ∀ c ∈ Set.Icc cLo cHi,
      J c / Real.sqrt (I c) ≤ J cb / Real.sqrt (I cb) := by
    intro c hc
    by_cases h : c = cb
    · subst c; exact le_rfl
    · exact (hstrictPhi c hc h).le
  have hx0b : branchX (I cLo) < branchX (I cHi) :=
    branchX_strictAnti (hIpos cHi hcHi) (hIstrict ⟨le_rfl, hle⟩ hcHi (hcbLo.trans_le hcbHi))
  let M : CD005LowerBootstrap.PointwiseWeakLowerModel s (I cb) (J cb)
      (branchX (I cb)) (branchPeak (I cb) (J cb))
      (triW U (branchX (I cLo)) (branchX (I cHi)) (W I J cLo cHi)) := {
    lower := by
      intro η hη
      obtain ⟨CS, hCS, hS⟩ := hLowerSmall η hη
      obtain ⟨CM, hCM, hM⟩ := hLowerMid η hη
      obtain ⟨CQ, hCQ, hQ⟩ := exists_budget_log_analyticE_ge_quant hs0 hs8 hη
      refine ⟨max CS (max CM CQ), hCS.trans_le (le_max_left _ _), ?_⟩
      intro C hC p hp
      have hCSC : CS ≤ C := (le_max_left CS (max CM CQ)).trans hC
      have hCMC : CM ≤ C :=
        (le_max_left CM CQ).trans ((le_max_right CS (max CM CQ)).trans hC)
      have hCQC : CQ ≤ C :=
        (le_max_right CM CQ).trans ((le_max_right CS (max CM CQ)).trans hC)
      by_cases hx0 : x C p < branchX (I cLo)
      · rw [triW_of_lt hx0]
        exact hS C hCSC p hp hx0
      · by_cases hxb : x C p < branchX (I cHi)
        · rw [triW_of_mid (le_of_not_gt hx0) hxb]
          exact hM C hCMC p hp (le_of_not_gt hx0) hxb
        · rw [triW_of_ge hx0b (le_of_not_gt hxb)]
          obtain ⟨hr, hlog⟩ := radius_pos_log_le_of_analyticE hs0 hs8 hp.1
          exact ⟨hr, (hQ C hCQC p hp.1).trans hlog⟩
    upper := hUpper
    gap := by
      intro d hd
      exact triW_gap_of_strictPhi hle hcbLo hcbHi hIcont hJcont hIstrict
        hJanti hPanti hIeqJ_hi hIpos hJpos hstrictPhi hU hsmall hd
    localAgree := by
      intro η hη
      exact triW_localAgree hle hcbLo hcbHi hIcont hIstrict hJanti hPanti
        hIeqJ_hi hIpos hJpos hPhi hη }
  exact CD005LowerBootstrap.pointwise_lower_of_weak M

/-- Near-uniform three-regime lower assembly.  The only non-analytic inputs
left are the uniform tri-regime gap/local fields and the upper competitor. -/
theorem near_lower_of_tri
    {t : RT5.Candidate} {left : Bool} {I J : ℝ → ℝ} {cLo cHi cb U : ℝ}
    (hx0b : branchX (I cLo) < branchX (I cHi))
    (hSmall : RT5.near t left (fun η s C => ∀ p : Plan, optimal s C p →
      x C p < branchX (I cLo) → 0 < radius s p ∧
        -Real.sqrt C * (U * x C p / 2) - η * Real.sqrt C ≤ Real.log (radius s p)))
    (hMid : RT5.near t left (fun η s C => ∀ p : Plan, optimal s C p →
      branchX (I cLo) ≤ x C p → x C p < branchX (I cHi) →
      0 < radius s p ∧ -Real.sqrt C * W I J cLo cHi (x C p) - η * Real.sqrt C ≤
        Real.log (radius s p)))
    (hUpper : GlobalUpperModel t left (I cb) (J cb))
    (hGap : ∀ d : ℝ, 0 < d → ∃ g : ℝ, 0 < g ∧ ∀ _s x : ℝ, 0 < x →
      d ≤ |x - branchX (I cb)| →
      triW U (branchX (I cLo)) (branchX (I cHi)) (W I J cLo cHi) x ≤
        branchPeak (I cb) (J cb) - g)
    (hLocal : ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ ∀ _s x : ℝ, 0 < x →
      |x - branchX (I cb)| < d →
      triW U (branchX (I cLo)) (branchX (I cHi)) (W I J cLo cHi) x ≤
        branchE (I cb) (J cb) x + η) :
    GlobalLowerModel t left (I cb) (J cb) := by
  let M : CD005LowerBootstrap.NearWeakLowerModel t left (I cb) (J cb)
      (fun _ => triW U (branchX (I cLo)) (branchX (I cHi)) (W I J cLo cHi))
      (fun _ => branchX (I cb)) := {
    upper := hUpper
    lower := by
      apply CD005NearUniformity.near_mono
        (CD005NearUniformity.near_and (CD005NearUniformity.near_and hSmall hMid)
          (near_optimal_radius_ge_quant t left))
      intro η s C h p hp
      obtain ⟨⟨hS, hM⟩, hQ⟩ := h
      by_cases hx0 : x C p < branchX (I cLo)
      · rw [triW_of_lt hx0]
        exact hS p hp hx0
      · by_cases hxb : x C p < branchX (I cHi)
        · rw [triW_of_mid (le_of_not_gt hx0) hxb]
          exact hM p hp (le_of_not_gt hx0) hxb
        · rw [triW_of_ge hx0b (le_of_not_gt hxb)]
          exact hQ p hp
    gap := by
      intro d hd
      obtain ⟨g, hg, h⟩ := hGap d hd
      exact ⟨g, hg, fun s x hx hdist => h s x hx hdist⟩
    localAgree := by
      intro η hη
      obtain ⟨d, hd, h⟩ := hLocal η hη
      exact ⟨d, hd, fun s x hx hdist => h s x hx hdist⟩ }
  exact CD005LowerBootstrap.near_lower_of_weak M

end CD005Envelope

#print axioms CD005Envelope.pointwise_lower_of_tri
#print axioms CD005Envelope.near_lower_of_tri
