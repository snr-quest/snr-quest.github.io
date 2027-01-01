import ConcreteMiddle
import WindowReduction
import TriRegimeLower
set_option linter.all false

set_option maxHeartbeats 4000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope

namespace CD005Concrete

/-- Strict `Phi` maximization at a chosen condenser `cb` on the concrete window
`[Abar s, c0Fun s]`.  This is the scalar one-sided branch-selection datum used
by the analytic lower-bound interface. -/
def StrictPhiMax (s cb : ℝ) : Prop :=
  ∀ c ∈ Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s), c ≠ cb →
    CD005Scalar.Js c s / Real.sqrt (CD005Scalar.Is c s) <
      CD005Scalar.Js cb s / Real.sqrt (CD005Scalar.Is cb s)

/-- Left one-sided branch sign: if `HOf > 0`, `Phi` is strictly maximized at
`branchStar`. -/
lemma strictPhiMax_branchStar_of_Hpos {s : ℝ}
    (hU : CD005Scalar.UniformNSigns) (hs : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi)
    (hH : 0 < CD005Scalar.HOf CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.c0Fun s) :
    StrictPhiMax s (CD005Scalar.branchStar s) := by
  intro c hc hne
  exact CD005Scalar.strictMax_branchStar_of_Hpos hU hs hH c hc hne

/-- Right one-sided branch sign: if `HOf < 0`, `Phi` is strictly maximized at
`c0Fun`. -/
lemma strictPhiMax_c0_of_Hneg {s : ℝ}
    (hU : CD005Scalar.UniformNSigns) (hs : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi)
    (hH : CD005Scalar.HOf CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.c0Fun s < 0) :
    StrictPhiMax s (CD005Scalar.c0Fun s) := by
  intro c hc hne
  exact CD005Scalar.strictMax_c0_of_Hneg hU hs hH c hc hne

lemma HOf_eq_peak_sub {s : ℝ} (hs : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi) :
    CD005Scalar.HOf CD005Scalar.Is CD005Scalar.Js
        CD005Scalar.branchStar CD005Scalar.c0Fun s =
      (branchPeak (CD005Scalar.Is (CD005Scalar.branchStar s) s)
          (CD005Scalar.Js (CD005Scalar.branchStar s) s) -
        branchPeak (CD005Scalar.Is (CD005Scalar.c0Fun s) s)
          (CD005Scalar.Js (CD005Scalar.c0Fun s) s)) /
        Real.sqrt (Real.log 2 / 2) := by
  have hord := CD005Scalar.branch_order hs
  have hIstar : 0 < CD005Scalar.Is (CD005Scalar.branchStar s) s :=
    CD005Scalar.Is_pos_Icc_Abar_c0 hs _ ⟨hord.1.le,
      (hord.2.1.trans hord.2.2).le⟩
  have hI0 : 0 < CD005Scalar.Is (CD005Scalar.c0Fun s) s :=
    CD005Scalar.Is_pos_Icc_Abar_c0 hs _ ⟨hord.1.le.trans (hord.2.1.trans hord.2.2).le, le_rfl⟩
  have hc : Real.sqrt (Real.log 2 / 2) ≠ 0 := by
    have : 0 < Real.log 2 / 2 := by
      have := CD005ScalarEnvelope.log_two_pos
      positivity
    exact (Real.sqrt_pos.mpr this).ne'
  unfold CD005Scalar.HOf CD005Scalar.PhiOf
  rw [branchPeak_eq_const_mul_phi hIstar, branchPeak_eq_const_mul_phi hI0]
  field_simp [hc]

/-- Exact right-branch tent: at the zero-growth condenser `Is = Js`, so the
branch envelope is the simple tent `min (Ib * x / 2) (log 2 / x)`. -/
lemma branchE_c0_eq_min {s : ℝ} (hs : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi) (x : ℝ) :
    branchE (CD005Scalar.Is (CD005Scalar.c0Fun s) s)
        (CD005Scalar.Js (CD005Scalar.c0Fun s) s) x =
      min (CD005Scalar.Is (CD005Scalar.c0Fun s) s * x / 2) (Real.log 2 / x) := by
  have hEq : CD005Scalar.Is (CD005Scalar.c0Fun s) s = CD005Scalar.Js (CD005Scalar.c0Fun s) s :=
    CD005Scalar.Is_c0Fun_eq_Js hs
  unfold branchE
  rw [← hEq]
  ring_nf

lemma branchPeak_c0_eq_log_div_branchX {s : ℝ}
    (hs : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi) :
    branchPeak (CD005Scalar.Is (CD005Scalar.c0Fun s) s)
        (CD005Scalar.Js (CD005Scalar.c0Fun s) s) =
      Real.log 2 / branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s) := by
  have hEq : CD005Scalar.Is (CD005Scalar.c0Fun s) s = CD005Scalar.Js (CD005Scalar.c0Fun s) s :=
    CD005Scalar.Is_c0Fun_eq_Js hs
  have hI : 0 < CD005Scalar.Is (CD005Scalar.c0Fun s) s := by
    have hord := CD005Scalar.branch_order hs
    exact CD005Scalar.Is_pos_Icc_Abar_c0 hs _ ⟨hord.1.le.trans (hord.2.1.trans hord.2.2).le, le_rfl⟩
  have hX : 0 < branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s) := branchX_pos hI
  rw [← hEq]
  have hsq : CD005Scalar.Is (CD005Scalar.c0Fun s) s *
      (branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s)) ^ 2 = 2 * Real.log 2 := by
    rw [branchX_sq hI]
    field_simp [hI.ne']
  calc branchPeak (CD005Scalar.Is (CD005Scalar.c0Fun s) s)
        (CD005Scalar.Is (CD005Scalar.c0Fun s) s)
      = (CD005Scalar.Is (CD005Scalar.c0Fun s) s *
          (branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s)) ^ 2) /
          (2 * branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s)) := by
        unfold branchPeak
        field_simp [hX.ne']
    _ = Real.log 2 / branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s) := by
        rw [hsq]
        field_simp [hX.ne']

/-- Concrete `triW` strict-gap field from the strict scalar branch sign. -/
lemma triW_gap_concrete {s cb U : ℝ}
    (hs : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi)
    (hcb : cb ∈ Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s))
    (hcbLo : CD005Scalar.Abar s < cb)
    (hstrict : StrictPhiMax s cb)
    (hU : 0 < U)
    (hsmall : U * branchX (CD005Scalar.Is (CD005Scalar.Abar s) s) / 2 <
      branchPeak (CD005Scalar.Is cb s) (CD005Scalar.Js cb s))
    {d : ℝ} (hd : 0 < d) :
    ∃ g : ℝ, 0 < g ∧ ∀ x : ℝ, 0 < x →
      d ≤ |x - branchX (CD005Scalar.Is cb s)| →
      triW U
          (branchX (CD005Scalar.Is (CD005Scalar.Abar s) s))
          (branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s))
          (W (fun c => CD005Scalar.Is c s) (fun c => CD005Scalar.Js c s)
            (CD005Scalar.Abar s) (CD005Scalar.c0Fun s)) x ≤
        branchPeak (CD005Scalar.Is cb s) (CD005Scalar.Js cb s) - g := by
  have hord := CD005Scalar.branch_order hs
  have hle : CD005Scalar.Abar s ≤ CD005Scalar.c0Fun s := hord.1.le.trans (hord.2.1.trans hord.2.2).le
  have hcbHi : cb ≤ CD005Scalar.c0Fun s := hcb.2
  have hIcont := CD005Scalar.continuousOn_Is_Icc_Abar_c0 hs
  have hJcont := CD005Scalar.continuousOn_Js_Icc_Abar_c0 hs
  have hIstrict := CD005Scalar.Is_strictAnti_Icc_Abar_c0 hs
  have hJstrict := CD005Scalar.Js_strictAnti_Icc_Abar_c0 hs
  have hJanti : AntitoneOn (fun c => CD005Scalar.Js c s)
      (Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s)) := by
    intro c1 h1 c2 h2 hle'
    rcases eq_or_lt_of_le hle' with rfl | hlt
    · exact le_rfl
    · exact (hJstrict h1 h2 hlt).le
  have hPanti : AntitoneOn
      (fun z => CD005Scalar.Is z s - CD005Scalar.Js z s)
      (Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s)) := by
    intro c1 h1 c2 h2 hle'
    rcases eq_or_lt_of_le hle' with rfl | hlt
    · exact le_rfl
    · exact (CD005Scalar.Pval_strictAnti_Icc_Abar_c0 hs h1 h2 hlt).le
  have hIeqJ := CD005Scalar.Is_c0Fun_eq_Js hs
  have hIpos := CD005Scalar.Is_pos_Icc_Abar_c0 hs
  have hJpos := CD005Scalar.Js_pos_Icc_Abar_c0 hs
  exact triW_gap_of_strictPhi (I := fun c => CD005Scalar.Is c s)
    (J := fun c => CD005Scalar.Js c s) (cLo := CD005Scalar.Abar s)
    (cHi := CD005Scalar.c0Fun s) (cb := cb) (U := U)
    hle hcbLo hcbHi hIcont hJcont hIstrict hJanti hPanti hIeqJ
    hIpos hJpos hstrict hU hsmall hd

/-- Concrete `triW` local-agreement field from the strict scalar branch sign. -/
lemma triW_localAgree_concrete {s cb U : ℝ}
    (hs : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi)
    (hcb : cb ∈ Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s))
    (hcbLo : CD005Scalar.Abar s < cb)
    (hstrict : StrictPhiMax s cb)
    {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x →
      |x - branchX (CD005Scalar.Is cb s)| < d →
      triW U
          (branchX (CD005Scalar.Is (CD005Scalar.Abar s) s))
          (branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s))
          (W (fun c => CD005Scalar.Is c s) (fun c => CD005Scalar.Js c s)
            (CD005Scalar.Abar s) (CD005Scalar.c0Fun s)) x ≤
        branchE (CD005Scalar.Is cb s) (CD005Scalar.Js cb s) x + η := by
  have hord := CD005Scalar.branch_order hs
  have hle : CD005Scalar.Abar s ≤ CD005Scalar.c0Fun s := hord.1.le.trans (hord.2.1.trans hord.2.2).le
  have hcbHi : cb ≤ CD005Scalar.c0Fun s := hcb.2
  have hIcont := CD005Scalar.continuousOn_Is_Icc_Abar_c0 hs
  have hJstrict := CD005Scalar.Js_strictAnti_Icc_Abar_c0 hs
  have hIstrict := CD005Scalar.Is_strictAnti_Icc_Abar_c0 hs
  have hJanti : AntitoneOn (fun c => CD005Scalar.Js c s)
      (Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s)) := by
    intro c1 h1 c2 h2 hle'
    rcases eq_or_lt_of_le hle' with rfl | hlt
    · exact le_rfl
    · exact (hJstrict h1 h2 hlt).le
  have hPanti : AntitoneOn
      (fun z => CD005Scalar.Is z s - CD005Scalar.Js z s)
      (Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s)) := by
    intro c1 h1 c2 h2 hle'
    rcases eq_or_lt_of_le hle' with rfl | hlt
    · exact le_rfl
    · exact (CD005Scalar.Pval_strictAnti_Icc_Abar_c0 hs h1 h2 hlt).le
  have hIeqJ := CD005Scalar.Is_c0Fun_eq_Js hs
  have hIpos := CD005Scalar.Is_pos_Icc_Abar_c0 hs
  have hJpos := CD005Scalar.Js_pos_Icc_Abar_c0 hs
  have hPhi : ∀ c ∈ Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s),
      CD005Scalar.Js c s / Real.sqrt (CD005Scalar.Is c s) ≤
        CD005Scalar.Js cb s / Real.sqrt (CD005Scalar.Is cb s) := by
    intro c hc
    by_cases h : c = cb
    · subst c; exact le_rfl
    · exact (hstrict c hc h).le
  exact triW_localAgree (I := fun c => CD005Scalar.Is c s)
    (J := fun c => CD005Scalar.Js c s) (cLo := CD005Scalar.Abar s)
    (cHi := CD005Scalar.c0Fun s) (cb := cb) (U := U) (η := η)
    hle hcbLo hcbHi hIcont hIstrict hJanti hPanti hIeqJ hIpos hJpos hPhi hη

/-! ### Radius form of the concrete weak lower bound -/

/-- Near-uniform radius lower bound with the piecewise concrete weak rate.
The fixed parameter `cHi` must lie strictly between `Abar t.s₀ + 1/100` and
`c0Fun t.s₀`; the `near` delta is chosen from the continuity of `Abar` and
`c0Fun` on the window. -/
theorem near_optimal_radius_ge_weak_concrete
    {t : RT5.Candidate} {left : Bool} {cHi : ℝ}
    (hs0mem : t.s₀ ∈ Set.Ioo CD005Scalar.sLo CD005Scalar.sHi)
    (hcLo : CD005Scalar.Abar t.s₀ + 1 / 100 < cHi)
    (hcHi : cHi < CD005Scalar.c0Fun t.s₀) :
    RT5.near t left (fun η s C => ∀ p : Plan, optimal s C p →
      0 < radius s p ∧
        -Real.sqrt (C : ℝ) * concreteWeakRate s cHi (x C p) - η * Real.sqrt (C : ℝ) ≤
          Real.log (radius s p)) := by
  intro η hη
  have hs0Icc : t.s₀ ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi :=
    ⟨hs0mem.1.le, hs0mem.2.le⟩
  have hAcont : ContinuousWithinAt CD005Scalar.Abar
      (Set.Icc CD005Scalar.sLo CD005Scalar.sHi) t.s₀ :=
    CD005Scalar.continuousOn_Abar_window.continuousWithinAt hs0Icc
  have hCcont : ContinuousWithinAt CD005Scalar.c0Fun
      (Set.Icc CD005Scalar.sLo CD005Scalar.sHi) t.s₀ :=
    CD005Scalar.continuousWithinAt_c0Fun hs0Icc
  have hεA : 0 < cHi - (CD005Scalar.Abar t.s₀ + 1 / 100) := by linarith
  have hεC : 0 < CD005Scalar.c0Fun t.s₀ - cHi := by linarith
  obtain ⟨δA, hδA, hδAprop⟩ := Metric.continuousWithinAt_iff.mp hAcont _ hεA
  obtain ⟨δC, hδC, hδCprop⟩ := Metric.continuousWithinAt_iff.mp hCcont _ hεC
  let δ : ℝ := min (min (t.s₀ - CD005Scalar.sLo) (CD005Scalar.sHi - t.s₀))
    (min δA δC)
  have hδ : 0 < δ := by
    apply lt_min
    · exact lt_min (by linarith [hs0mem.1]) (by linarith [hs0mem.2])
    · exact lt_min hδA hδC
  refine ⟨δ, hδ, ?_⟩
  intro s hs0 hs8 hside hdist
  have hdistA : |s - t.s₀| < δA := by
    have h := hdist.trans_le (min_le_right _ _)
    exact lt_of_lt_of_le h (min_le_left _ _)
  have hdistC : |s - t.s₀| < δC := by
    have h := hdist.trans_le (min_le_right _ _)
    exact lt_of_lt_of_le h (min_le_right _ _)
  have hs_window : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi := by
    have hd0 : |s - t.s₀| < min (t.s₀ - CD005Scalar.sLo) (CD005Scalar.sHi - t.s₀) :=
      lt_of_lt_of_le hdist (min_le_left _ _)
    have habs := abs_sub_lt_iff.mp hd0
    have hlo : t.s₀ - s < t.s₀ - CD005Scalar.sLo :=
      lt_of_lt_of_le habs.2 (min_le_left _ _)
    have hhi : s - t.s₀ < CD005Scalar.sHi - t.s₀ :=
      lt_of_lt_of_le habs.1 (min_le_right _ _)
    constructor <;> linarith
  have hAclose : |CD005Scalar.Abar s - CD005Scalar.Abar t.s₀| <
      cHi - (CD005Scalar.Abar t.s₀ + 1 / 100) := by
    have := hδAprop hs_window (by rw [Real.dist_eq]; exact hdistA)
    rwa [Real.dist_eq] at this
  have hCclose : |CD005Scalar.c0Fun s - CD005Scalar.c0Fun t.s₀| <
      CD005Scalar.c0Fun t.s₀ - cHi := by
    have := hδCprop hs_window (by rw [Real.dist_eq]; exact hdistC)
    rwa [Real.dist_eq] at this
  have hAcHi : CD005Scalar.Abar s + 1 / 100 < cHi := by
    have := abs_sub_lt_iff.mp hAclose
    linarith [this.1]
  have hcHiC : cHi < CD005Scalar.c0Fun s := by
    have := abs_sub_lt_iff.mp hCclose
    linarith [this.2]
  obtain ⟨C₀, hC₀, hb⟩ :=
    exists_budget_log_analyticE_ge_weak_concrete (s := s) hs_window hAcHi hcHiC hη
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC p hp
  have hAn := hb C hC p hp.1
  have hposlog := radius_pos_log_le_of_analyticE hs0 hs8 hp.1
  exact ⟨hposlog.1, hAn.trans hposlog.2⟩

end CD005Concrete
