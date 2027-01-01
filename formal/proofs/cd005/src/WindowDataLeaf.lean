import WindowFrozenTransfer
import UpperInstantiate
set_option linter.all false

set_option maxHeartbeats 1200000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope
open CD005Concrete

namespace CD005Concrete

/-- A `WindowData` certificate for the concrete periods and branches yields a
valid candidate with both `Switch` and `Localize`, together with the two global
log models certified by the lower and upper branch estimates. -/
theorem windowData_switch_localize
    (hW : CD005Scalar.WindowData CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.branchMin CD005Scalar.c0Fun) :
    ∃ s0 : ℝ, CD005Scalar.sLo < s0 ∧ s0 < CD005Scalar.sHi ∧
      CD005Scalar.HOf CD005Scalar.Is CD005Scalar.Js
        CD005Scalar.branchStar CD005Scalar.c0Fun s0 = 0 ∧
      let t : RT5.Candidate :=
        ⟨s0, branchX (CD005Scalar.Is (CD005Scalar.branchStar s0) s0),
          branchX (CD005Scalar.Is (CD005Scalar.c0Fun s0) s0)⟩
      RT5.valid t ∧ RT5.Switch t ∧ RT5.Localize t ∧
      CD005Scalar.GlobalLogModel t true
        (CD005Scalar.Is (CD005Scalar.branchStar s0) s0)
        (CD005Scalar.Js (CD005Scalar.branchStar s0) s0) ∧
      CD005Scalar.GlobalLogModel t false
        (CD005Scalar.Is (CD005Scalar.c0Fun s0) s0)
        (CD005Scalar.Js (CD005Scalar.c0Fun s0) s0) := by
  obtain ⟨s0, hs0lo, hs0hi, hroot, hLa, hLb⟩ :=
    exists_crossing_branchLower_of_windowData hW
  refine ⟨s0, hs0lo, hs0hi, hroot, ?_⟩
  set Ia : ℝ := CD005Scalar.Is (CD005Scalar.branchStar s0) s0 with hIadef
  set Ja : ℝ := CD005Scalar.Js (CD005Scalar.branchStar s0) s0 with hJadef
  set Ib : ℝ := CD005Scalar.Is (CD005Scalar.c0Fun s0) s0 with hIbdef
  set Jb : ℝ := CD005Scalar.Js (CD005Scalar.c0Fun s0) s0 with hJbdef
  let t : RT5.Candidate := ⟨s0, branchX Ia, branchX Ib⟩
  have hs0mem : s0 ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi := ⟨hs0lo.le, hs0hi.le⟩
  have hdom := hW.hdom s0 hs0mem
  have hstar_lt_c0 : CD005Scalar.branchStar s0 < CD005Scalar.c0Fun s0 :=
    lt_trans hdom.2.1 hdom.2.2
  have hratio := hW.hratio s0 hs0mem hroot
  obtain ⟨hl1, hu1, hl0, hu0⟩ := hratio
  have hIa_pos : 0 < Ia := by dsimp [Ia]; linarith
  have hIb_pos : 0 < Ib := by dsimp [Ib]; linarith
  have hmemStar : CD005Scalar.branchStar s0 ∈
      Set.Icc (CD005Scalar.Abar s0) (CD005Scalar.c0Fun s0) :=
    ⟨hdom.1.le, hstar_lt_c0.le⟩
  have hmemc0 : CD005Scalar.c0Fun s0 ∈
      Set.Icc (CD005Scalar.Abar s0) (CD005Scalar.c0Fun s0) :=
    ⟨(hdom.1.trans hstar_lt_c0).le, le_rfl⟩
  have hPanti := CD005Scalar.Pval_strictAnti_Icc_Abar_c0 hs0mem
  have hPval_lt := hPanti hmemStar hmemc0 hstar_lt_c0
  have hPc0 : CD005Scalar.Pval (CD005Scalar.c0Fun s0) s0 = 0 :=
    (CD005Scalar.c0Fun_spec hs0mem).2.2
  have hγa : 0 ≤ Ia - Ja := by
    dsimp [Ia, Ja]
    unfold CD005Scalar.Pval at hPval_lt hPc0
    linarith
  have hIeqJ0 : CD005Scalar.Is (CD005Scalar.c0Fun s0) s0 =
      CD005Scalar.Js (CD005Scalar.c0Fun s0) s0 :=
    CD005Scalar.Is_c0Fun_eq_Js hs0mem
  have hγb : 0 ≤ Ib - Jb := by
    dsimp [Ib, Jb]
    linarith
  have hopen := CD005Scalar.window_mem_open hs0mem
  have hR1 : 1 < CD005Scalar.Rbar s0 := CD005Scalar.one_lt_Rbar hopen.1 hopen.2
  have hstar_mem := (CD005Scalar.branchStar_spec hs0mem).1
  have hstar_neg : CD005Scalar.branchStar s0 < -1 := by
    have h2 : CD005Scalar.branchStar s0 ≤ (-566 : ℝ) / 10 := by
      have h := hstar_mem.2
      norm_num [CD005Scalar.ratio] at h ⊢
      exact h
    linarith
  have hJa_pos : 0 < Ja := by
    dsimp [Ja]
    exact CD005Scalar.Js_pos hdom.1 hstar_neg hR1
  have hJb_pos : 0 < Jb := by
    dsimp [Jb]
    have hneg : CD005Scalar.c0Fun s0 < -1 := (CD005Scalar.c0Fun_spec hs0mem).2.1
    exact CD005Scalar.Js_pos (hdom.1.trans hstar_lt_c0) hneg hR1
  have hvalid : RT5.valid t := by
    have hrat := CD005Scalar.sqrt_ratio_window hl1 hu1 hl0 hu0
    have hdiv := CD005Scalar.branchX_div_branchX (I0 := Ib) (I1 := Ia) hIb_pos hIa_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hs0lo
    · exact hs0hi
    · simpa [t] using branchX_pos hIa_pos
    · simpa [t] using branchX_pos hIb_pos
    · dsimp [t]
      rw [hdiv]
      exact hrat.1
    · dsimp [t]
      rw [hdiv]
      exact hrat.2
  -- upper competitors in scalar `Is`/`Js` form
  have hs0loE : CD005Envelope.sLo < t.s₀ := by
    have h : CD005Scalar.sLo < s0 := hs0lo
    simpa [t, CD005Concrete.sLo_eq] using h
  have hs0hiE : t.s₀ < CD005Envelope.sHi := by
    have h : s0 < CD005Scalar.sHi := hs0hi
    simpa [t, CD005Concrete.sHi_eq] using h
  have hUa_raw := CD005Upper.branchPeakCompetitor_branchStar (t := t) hs0loE hs0hiE
  have hUb_raw := CD005Upper.branchPeakCompetitor_c0Fun (t := t) hs0loE hs0hiE
  have hUa : CD005Scalar.BranchPeakCompetitor t true Ia Ja := by
    simpa [t, Ia, Ja, CD005Upper.Iint_branchStar_eq s0,
      CD005Upper.Jint_branchStar_eq s0] using hUa_raw
  have hUb : CD005Scalar.BranchPeakCompetitor t false Ib Jb := by
    simpa [t, Ib, Jb, CD005Upper.Iint_c0Fun_eq s0,
      CD005Upper.Jint_c0Fun_eq s0] using hUb_raw
  have hLa' : CD005Envelope.BranchLowerFromAnalyticE t true Ia Ja := by
    simpa [t, Ia, Ja] using hLa
  have hLb' : CD005Envelope.BranchLowerFromAnalyticE t false Ib Jb := by
    simpa [t, Ib, Jb] using hLb
  have hMa : CD005Scalar.GlobalLogModel t true Ia Ja :=
    CD005Scalar.globalLogModel_of_branchLower_competitor hLa' hUa
  have hMb : CD005Scalar.GlobalLogModel t false Ib Jb :=
    CD005Scalar.globalLogModel_of_branchLower_competitor hLb' hUb
  have hSL := CD005Scalar.switch_localize_of_globalLogModels hvalid
    hIa_pos hJa_pos hγa hIb_pos hJb_pos hγb rfl rfl hMa hMb
  refine ⟨hvalid, hSL.1, hSL.2, ?_, ?_⟩
  · simpa [t, Ia, Ja] using hMa
  · simpa [t, Ib, Jb] using hMb

/-- Reduction of the concrete `branchStar/branchMin/c0Fun` window certificate
to `Switch` and `Localize` for a valid candidate. -/
theorem branchWindowData_switch_localize
    (hW : CD005Scalar.WindowData CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.branchMin CD005Scalar.c0Fun) :
    ∃ t : RT5.Candidate, RT5.valid t ∧ RT5.Switch t ∧ RT5.Localize t := by
  obtain ⟨s0, hs0lo, hs0hi, hroot, hvalid, hS, hL, _hMa, _hMb⟩ :=
    windowData_switch_localize hW
  exact ⟨_, hvalid, hS, hL⟩

end CD005Concrete

#print axioms CD005Concrete.windowData_switch_localize
#print axioms CD005Concrete.branchWindowData_switch_localize
