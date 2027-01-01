import Concrete
import Branch
set_option linter.all false

/-!
Interface audit for the transition from the scalar window certificate
(`WindowData`) to the hypotheses required by the analytic branch assembly
(`switch_localize_of_branchLower_competitor`).

The abstract `WindowData` structure does not mention `Js` at the crossing root
except through `PhiOf`/`HOf`, and does not require `c0` to be the zero-growth
branch.  Consequently a consumer that only eliminates
`ConcreteWindow : ∃ cstar cmin c0, WindowData Is Js cstar cmin c0` cannot
extract the branch positivity hypotheses `0 < Js`, `Js <= Is` on both
branches.

This module proves that the intended concrete choice
`cstar = branchStar`, `cmin = branchMin`, `c0 = c0Fun` repairs the gap:
`Is > 0` at a root forces `c < -1` (because `Is = 0` for `c >= -1`), hence
`Js > 0` by `Js_pos`, and `Pval_strictAnti` together with
`branchStar < c0Fun` and `Pval (c0Fun) = 0` gives `Js (branchStar) < Is
(branchStar)`; for `c0Fun`, `Pval = 0` gives `Is = Js` directly.
-/

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005WindowAudit
open CD005Scalar

/-- The concrete left period `Is` vanishes outside the admissible interval
`c < -1` (for `c >= -1` both factors make the integrand identically zero on
the oriented interval). -/
theorem Is_eq_zero_of_ge_neg_one (c s : ℝ) (hc : -1 ≤ c) : Is c s = 0 := by
  unfold Is
  rw [intervalIntegral.integral_symm]
  have hu : Set.uIcc (-1 : ℝ) c = Set.Icc (-1) c := Set.uIcc_of_le hc
  have hzero : ∫ t in (-1 : ℝ)..c,
      Real.sqrt (t - c) / Real.sqrt ((t - Abar s) * (t ^ 2 - 1)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [hu] at ht
      have htc : t - c ≤ 0 := by linarith [ht.2]
      change Real.sqrt (t - c) / Real.sqrt ((t - Abar s) * (t ^ 2 - 1)) = 0
      rw [Real.sqrt_eq_zero'.mpr htc, zero_div]
  rw [hzero]
  ring

/-- Positivity of `Is` forces the strict admissibility inequality `c < -1`. -/
theorem lt_neg_one_of_Is_pos {c s : ℝ} (h : 0 < Is c s) : c < -1 := by
  by_contra hnot
  have hc : -1 ≤ c := le_of_not_gt hnot
  have hz : Is c s = 0 := Is_eq_zero_of_ge_neg_one c s hc
  linarith

/-- At a window crossing root, the concrete branch choice
`branchStar/branchMin/c0Fun` yields all branch positivity and `I >= J`
hypotheses needed by the analytic assembly. -/
theorem window_root_branch_data
    (h : WindowData Is Js branchStar branchMin c0Fun)
    {s0 : ℝ} (hs0 : s0 ∈ Set.Icc sLo sHi)
    (hroot : HOf Is Js branchStar c0Fun s0 = 0) :
    0 < Is (branchStar s0) s0 ∧
    0 < Js (branchStar s0) s0 ∧
    Js (branchStar s0) s0 ≤ Is (branchStar s0) s0 ∧
    0 < Is (c0Fun s0) s0 ∧
    0 < Js (c0Fun s0) s0 ∧
    Js (c0Fun s0) s0 = Is (c0Fun s0) s0 := by
  have hrat := h.hratio s0 hs0 hroot
  obtain ⟨hl1, hu1, hl0, hu0⟩ := hrat
  have hIstar : 0 < Is (branchStar s0) s0 := by linarith
  have hIzero : 0 < Is (c0Fun s0) s0 := by linarith
  have hdom := h.hdom s0 hs0
  obtain ⟨hAstar, hstarMin, hmin0⟩ := hdom
  have hopen := window_mem_open hs0
  have hR : 1 < Rbar s0 := one_lt_Rbar hopen.1 hopen.2
  have hcstar_lt : branchStar s0 < -1 := lt_neg_one_of_Is_pos hIstar
  have hc0_lt : c0Fun s0 < -1 := (c0Fun_spec hs0).2.1
  have hJstar : 0 < Js (branchStar s0) s0 := Js_pos hAstar hcstar_lt hR
  have hJ0 : 0 < Js (c0Fun s0) s0 := Js_pos (c0Fun_spec hs0).1 hc0_lt hR
  have hstarc0 : branchStar s0 < c0Fun s0 := lt_trans hstarMin hmin0
  have hP := Pval_strictAnti s0 hs0 hAstar hc0_lt hstarc0
  have hPc0 : Pval (c0Fun s0) s0 = 0 := (c0Fun_spec hs0).2.2
  have hPstar : 0 < Pval (branchStar s0) s0 := by
    unfold Pval at hP hPc0 ⊢
    linarith
  have hJle : Js (branchStar s0) s0 ≤ Is (branchStar s0) s0 := by
    unfold Pval at hPstar
    linarith
  have hJeq : Js (c0Fun s0) s0 = Is (c0Fun s0) s0 := by
    unfold Pval at hPc0
    linarith
  exact ⟨hIstar, hJstar, hJle, hIzero, hJ0, hJeq⟩

/-- The candidate determined by a crossing root `s0`:
`t = (s0, branchX (Is (branchStar s0) s0), branchX (Is (c0Fun s0) s0))`. -/
def candOf (s0 : ℝ) : RT5.Candidate :=
  ⟨s0, branchX (Is (branchStar s0) s0), branchX (Is (c0Fun s0) s0)⟩

/-- From the concrete `WindowData` certificate for
`branchStar/branchMin/c0Fun`, extract the crossing root and the full scalar
candidate bundle: validity, `branchX` identities, and the branch positivity
and ordering facts needed by the analytic assembly. -/
theorem exists_candidate_data_of_windowData
    (hW : WindowData Is Js branchStar branchMin c0Fun) :
    ∃ s0 : ℝ, sLo < s0 ∧ s0 < sHi ∧
      HOf Is Js branchStar c0Fun s0 = 0 ∧
      RT5.valid (candOf s0) ∧
      branchX (Is (branchStar s0) s0) = (candOf s0).a ∧
      branchX (Is (c0Fun s0) s0) = (candOf s0).b ∧
      0 < Is (branchStar s0) s0 ∧
      0 < Js (branchStar s0) s0 ∧
      Js (branchStar s0) s0 ≤ Is (branchStar s0) s0 ∧
      0 < Is (c0Fun s0) s0 ∧
      0 < Js (c0Fun s0) s0 ∧
      Js (c0Fun s0) s0 = Is (c0Fun s0) s0 := by
  obtain ⟨s0, hs0lo, hs0hi, hroot, _hmaxs, _hmax0, hX1, hX0, hrat, _hconv⟩ :=
    window_main Is Js branchStar branchMin c0Fun hW
  have hs0v : (2650 : ℝ) / 100000 < s0 := by simpa [sLo] using hs0lo
  have hs0v' : s0 < (2651 : ℝ) / 100000 := by simpa [sHi] using hs0hi
  have hv : RT5.valid (candOf s0) := by
    refine ⟨hs0v, hs0v', ?_, ?_, ?_, ?_⟩
    · simpa [candOf] using hX1
    · simpa [candOf] using hX0
    · simpa [candOf] using hrat.1
    · simpa [candOf] using hrat.2
  have hbranch := window_root_branch_data hW ⟨hs0lo.le, hs0hi.le⟩ hroot
  refine ⟨s0, hs0lo, hs0hi, hroot, hv, rfl, rfl, ?_⟩
  exact hbranch

end CD005WindowAudit

#print axioms CD005WindowAudit.Is_eq_zero_of_ge_neg_one
#print axioms CD005WindowAudit.lt_neg_one_of_Is_pos
#print axioms CD005WindowAudit.window_root_branch_data
#print axioms CD005WindowAudit.exists_candidate_data_of_windowData
