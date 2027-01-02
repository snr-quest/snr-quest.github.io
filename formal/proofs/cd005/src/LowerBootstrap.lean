import GlobalLogInterface
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Scalar

namespace CD005LowerBootstrap

/-- One optimal plan satisfies the sharp tent lower bound if a weaker rate
model and a sharp competitor are available at a sufficiently small tolerance.
The scalar hypotheses say that the weak rate has a strict gap away from `X`
and agrees with the tent to within `η / 2` near `X`. -/
lemma lower_at_of_weak_rate_at
    {s I J X P : ℝ} {W : ℝ → ℝ} {C : ℕ} {p v : Plan}
    {η ζ d g : ℝ} (hC : 0 < C) (hp : optimal s C p)
    (hζη : ζ ≤ η / 2) (hζg : 3 * ζ < g)
    (hlocal : 0 < x C p → |x C p - X| < d →
      W (x C p) ≤ branchE I J (x C p) + η / 2)
    (hgap : 0 < x C p → d ≤ |x C p - X| → W (x C p) ≤ P - g)
    (hlow : 0 < radius s p ∧
      -Real.sqrt C * W (x C p) - ζ * Real.sqrt C ≤ Real.log (radius s p))
    (hv : allowed C v) (_hvpos : 0 < radius s v)
    (hvlog : Real.log (radius s v) ≤
      -Real.sqrt C * (P - ζ) + ζ * Real.sqrt C) :
    0 < radius s p ∧
      -Real.sqrt C * branchE I J (x C p) - η * Real.sqrt C ≤
        Real.log (radius s p) := by
  obtain ⟨hpos, hlow'⟩ := hlow
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hsqrt : 0 < Real.sqrt (C : ℝ) := Real.sqrt_pos.mpr hCpos
  have hlogopt : Real.log (radius s p) ≤ Real.log (radius s v) :=
    Real.log_le_log hpos (hp.2 v hv)
  have hchain : -Real.sqrt C * W (x C p) - ζ * Real.sqrt C ≤
      -Real.sqrt C * (P - ζ) + ζ * Real.sqrt C :=
    hlow'.trans (hlogopt.trans hvlog)
  have hchain' : Real.sqrt C * (P - 3 * ζ) ≤ Real.sqrt C * W (x C p) := by
    nlinarith [hchain]
  have hrate : P - 3 * ζ ≤ W (x C p) :=
    (mul_le_mul_iff_of_pos_left hsqrt).mp hchain'
  have hxpos : 0 < x C p := CD005Gap.x_pos hC p
  have hxclose : |x C p - X| < d := by
    by_contra hnot
    have hdist : d ≤ |x C p - X| := le_of_not_gt hnot
    have hweak := hgap hxpos hdist
    linarith
  have hWle := hlocal hxpos hxclose
  have hmulW := mul_le_mul_of_nonneg_left hWle hsqrt.le
  have hmulζ := mul_le_mul_of_nonneg_left hζη hsqrt.le
  refine ⟨hpos, ?_⟩
  have hfinal : -Real.sqrt C * branchE I J (x C p) - η * Real.sqrt C ≤
      -Real.sqrt C * W (x C p) - ζ * Real.sqrt C := by
    nlinarith [hmulW, hmulζ]
  exact hfinal.trans hlow'

lemma lower_at_of_weak_rate
    {s I J X P : ℝ} {W : ℝ → ℝ} {C : ℕ} {p v : Plan}
    {η ζ d g : ℝ} (hC : 0 < C) (hp : optimal s C p)
    (hζη : ζ ≤ η / 2) (hζg : 3 * ζ < g)
    (hlocal : ∀ x : ℝ, 0 < x → |x - X| < d →
      W x ≤ branchE I J x + η / 2)
    (hgap : ∀ x : ℝ, 0 < x → d ≤ |x - X| → W x ≤ P - g)
    (hlow : 0 < radius s p ∧
      -Real.sqrt C * W (x C p) - ζ * Real.sqrt C ≤ Real.log (radius s p))
    (hv : allowed C v) (_hvpos : 0 < radius s v)
    (hvlog : Real.log (radius s v) ≤
      -Real.sqrt C * (P - ζ) + ζ * Real.sqrt C) :
    0 < radius s p ∧
      -Real.sqrt C * branchE I J (x C p) - η * Real.sqrt C ≤
        Real.log (radius s p) := by
  exact lower_at_of_weak_rate_at hC hp hζη hζg
    (hlocal (x C p)) (hgap (x C p)) hlow hv _hvpos hvlog

/-- Fixed-`s` package for the weak lower envelope, sharp upper competitor,
and the two scalar comparison hypotheses. -/
structure PointwiseWeakLowerModel (s I J X P : ℝ) (W : ℝ → ℝ) where
  lower : ∀ η : ℝ, 0 < η → ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
    ∀ p : Plan, optimal s C p → 0 < radius s p ∧
      -Real.sqrt C * W (x C p) - η * Real.sqrt C ≤ Real.log (radius s p)
  upper : ∀ η : ℝ, 0 < η → ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
    ∃ v : Plan, allowed C v ∧ 0 < radius s v ∧
      Real.log (radius s v) ≤ -Real.sqrt C * (P - η) + η * Real.sqrt C
  gap : ∀ d : ℝ, 0 < d → ∃ g : ℝ, 0 < g ∧
    ∀ x : ℝ, 0 < x → d ≤ |x - X| → W x ≤ P - g
  localAgree : ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧
    ∀ x : ℝ, 0 < x → |x - X| < d → W x ≤ branchE I J x + η

/-- A weak lower envelope bootstraps to the sharp `branchE` lower model.
The upper competitor is used only to exclude allocations outside the small
neighborhood on which the weak and sharp rates agree. -/
theorem pointwise_lower_of_weak
    {s I J X P : ℝ} {W : ℝ → ℝ} (M : PointwiseWeakLowerModel s I J X P W) :
    ∀ η : ℝ, 0 < η → ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∀ p : Plan, optimal s C p → 0 < radius s p ∧
        -Real.sqrt C * branchE I J (x C p) - η * Real.sqrt C ≤
          Real.log (radius s p) := by
  intro η hη
  obtain ⟨d, hd, hlocal⟩ := M.localAgree (η / 2) (by linarith)
  obtain ⟨g, hg, hgap⟩ := M.gap d hd
  let ζ : ℝ := min (η / 2) (g / 4)
  have hζ : 0 < ζ := lt_min (by linarith) (by linarith)
  have hζη : ζ ≤ η / 2 := min_le_left _ _
  have hζg : 3 * ζ < g := by
    have h := min_le_right (η / 2) (g / 4)
    dsimp [ζ] at h ⊢
    nlinarith
  obtain ⟨CL, hCL, hlower⟩ := M.lower ζ hζ
  obtain ⟨CU, hCU, hupper⟩ := M.upper ζ hζ
  refine ⟨max CL CU, hCL.trans_le (le_max_left _ _), ?_⟩
  intro C hC p hp
  have hCLC : CL ≤ C := (le_max_left _ _).trans hC
  have hCUC : CU ≤ C := (le_max_right _ _).trans hC
  have hCpos : 0 < C := hCL.trans_le hCLC
  obtain ⟨v, hv, hvpos, hvlog⟩ := hupper C hCUC
  exact lower_at_of_weak_rate hCpos hp hζη hζg
    (fun x hx hxx => hlocal x hx hxx) (fun x hx hxx => hgap x hx hxx)
    (hlower C hCLC p hp) hv hvpos hvlog

/-- Near-uniform weak model.  The scalar `gap` and `localAgree` fields are uniform
in `s`; this is essential because `ζ` must be chosen before the `near` delta. -/
structure NearWeakLowerModel (t : RT5.Candidate) (left : Bool) (I J : ℝ)
    (W : ℝ → ℝ → ℝ) (X : ℝ → ℝ) where
  upper : GlobalUpperModel t left I J
  lower : RT5.near t left (fun η s C =>
    ∀ p : Plan, optimal s C p → 0 < radius s p ∧
      -Real.sqrt C * W s (x C p) - η * Real.sqrt C ≤ Real.log (radius s p))
  gap : ∀ d : ℝ, 0 < d → ∃ g : ℝ, 0 < g ∧
    ∀ s x : ℝ, 0 < x → d ≤ |x - X s| → W s x ≤ branchPeak I J - g
  localAgree : ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧
    ∀ s x : ℝ, 0 < x → |x - X s| < d → W s x ≤ branchE I J x + η

/-- Lift the bootstrap to the exact `GlobalLowerModel` interface.  No uniform
budget cutoff in `s` is added: each cutoff still depends on `s`, as `near`
permits. -/
theorem near_lower_of_weak
    {t : RT5.Candidate} {left : Bool} {I J : ℝ} {W : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    (M : NearWeakLowerModel t left I J W X) : GlobalLowerModel t left I J := by
  intro η hη
  obtain ⟨d, hd, hlocal⟩ := M.localAgree (η / 2) (by linarith)
  obtain ⟨g, hg, hgap⟩ := M.gap d hd
  let ζ : ℝ := min (η / 2) (g / 4)
  have hζ : 0 < ζ := lt_min (by linarith) (by linarith)
  have hζη : ζ ≤ η / 2 := min_le_left _ _
  have hζg : 3 * ζ < g := by
    have h := min_le_right (η / 2) (g / 4)
    dsimp [ζ] at h ⊢
    nlinarith
  obtain ⟨δL, hδL, hL⟩ := M.lower ζ hζ
  obtain ⟨δU, hδU, hU⟩ := M.upper ζ hζ
  refine ⟨min δL δU, lt_min hδL hδU, ?_⟩
  intro s hs0 hs8 hside hdist
  have hdistL : |s - t.s₀| < δL := hdist.trans_le (min_le_left _ _)
  have hdistU : |s - t.s₀| < δU := hdist.trans_le (min_le_right _ _)
  obtain ⟨CL, hCL, hLC⟩ := hL s hs0 hs8 hside hdistL
  obtain ⟨CU, hCU, hUC⟩ := hU s hs0 hs8 hside hdistU
  refine ⟨max CL CU, hCL.trans_le (le_max_left _ _), ?_⟩
  intro C hC p hp
  have hCLC : CL ≤ C := (le_max_left _ _).trans hC
  have hCUC : CU ≤ C := (le_max_right _ _).trans hC
  have hCpos : 0 < C := hCL.trans_le hCLC
  obtain ⟨v, hv, hvpos, hvlog⟩ := hUC C hCUC
  exact lower_at_of_weak_rate hCpos hp hζη hζg
    (fun x hx hxx => hlocal s x hx hxx) (fun x hx hxx => hgap s x hx hxx)
    (hLC C hCLC p hp) hv hvpos hvlog

end CD005LowerBootstrap

#print axioms CD005LowerBootstrap.lower_at_of_weak_rate_at
#print axioms CD005LowerBootstrap.lower_at_of_weak_rate
#print axioms CD005LowerBootstrap.pointwise_lower_of_weak
#print axioms CD005LowerBootstrap.near_lower_of_weak
