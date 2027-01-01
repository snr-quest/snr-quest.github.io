import WindowScalarHelpers
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope
open CD005Concrete

namespace CD005Concrete

/-! ### Pointwise lower bound at the left (`branchStar`) branch -/

/-- At a fixed `s` in the window where `HOf > 0`, every optimal plan at large
budget satisfies the sharp branch tent lower bound at the actual
`branchStar s` branch parameters, and its allocation is localized near the
branch peak. -/
theorem pointwise_branchLower_left
    {s η : ℝ} (hsW : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi)
    (hη : 0 < η)
    (hH : 0 < CD005Scalar.HOf CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.c0Fun s)
    (hU : CD005Scalar.UniformNSigns) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∃ d : ℝ, 0 < d ∧
      d ≤ branchX (CD005Scalar.Is (CD005Scalar.branchStar s) s) / 2 ∧
      ∀ C : ℕ, C₀ ≤ C → ∀ p : Plan, optimal s C p →
        |x C p - branchX (CD005Scalar.Is (CD005Scalar.branchStar s) s)| < d ∧
        -Real.sqrt (C : ℝ) *
            branchE (CD005Scalar.Is (CD005Scalar.branchStar s) s)
              (CD005Scalar.Js (CD005Scalar.branchStar s) s) (x C p) -
          η * Real.sqrt (C : ℝ) ≤
        Real.log (analyticE s p.n p.bits) := by
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [CD005Scalar.sLo]) hsW.1
  have hs8 : s < 1 / 8 := by
    have h := hsW.2; norm_num [CD005Scalar.sHi] at h; linarith
  set a : ℝ := CD005Scalar.Abar s with ha
  set cb : ℝ := CD005Scalar.branchStar s with hcb
  set c0 : ℝ := CD005Scalar.c0Fun s with hc0
  have hord := CD005Scalar.branch_order hsW
  have hAcb : a < cb := hord.1
  have hcbc0 : cb < c0 := lt_trans hord.2.1 hord.2.2
  have hc0neg : c0 < -1 := (CD005Scalar.c0Fun_spec hsW).2.1
  have hIcont0 := CD005Scalar.continuousOn_Is_Icc_Abar_c0 hsW
  have hJcont0 := CD005Scalar.continuousOn_Js_Icc_Abar_c0 hsW
  have hIpos0 := CD005Scalar.Is_pos_Icc_Abar_c0 hsW
  have hJpos0 := CD005Scalar.Js_pos_Icc_Abar_c0 hsW
  have hIstrict := CD005Scalar.Is_strictAnti_Icc_Abar_c0 hsW
  have hJstrict := CD005Scalar.Js_strictAnti_Icc_Abar_c0 hsW
  have hPstrict := CD005Scalar.Pval_strictAnti_Icc_Abar_c0 hsW
  have hPc0 : CD005Scalar.Pval c0 s = 0 := (CD005Scalar.c0Fun_spec hsW).2.2
  have hIcb_pos : 0 < CD005Scalar.Is cb s := hIpos0 cb ⟨hAcb.le, hcbc0.le⟩
  have hJcb_pos : 0 < CD005Scalar.Js cb s := hJpos0 cb ⟨hAcb.le, hcbc0.le⟩
  have hIcb_le : CD005Scalar.Js cb s ≤ CD005Scalar.Is cb s := by
    have hmem1 : cb ∈ Set.Icc a c0 := ⟨hAcb.le, hcbc0.le⟩
    have hmem0 : c0 ∈ Set.Icc a c0 := ⟨(hAcb.trans hcbc0).le, le_rfl⟩
    have h := hPstrict hmem1 hmem0 hcbc0
    have hP0 : CD005Scalar.Is c0 s - CD005Scalar.Js c0 s = 0 := by
      simpa [CD005Scalar.Pval] using hPc0
    change CD005Scalar.Is c0 s - CD005Scalar.Js c0 s <
      CD005Scalar.Is cb s - CD005Scalar.Js cb s at h
    rw [hP0] at h
    linarith
  set Icb : ℝ := CD005Scalar.Is cb s with hIcbdef
  set Jcb : ℝ := CD005Scalar.Js cb s with hJcbdef
  set Xs : ℝ := branchX Icb with hXsdef
  set Ps : ℝ := branchPeak Icb Jcb with hPsdef
  have hXs_pos : 0 < Xs := branchX_pos hIcb_pos
  -- strict maximization
  have hstrict : ∀ c ∈ Set.Icc a c0, c ≠ cb →
      CD005Scalar.Js c s / Real.sqrt (CD005Scalar.Is c s) < Jcb / Real.sqrt Icb := by
    intro c hc hne
    have h := CD005Scalar.strictMax_branchStar_of_Hpos hU hsW hH c hc hne
    simpa [CD005Scalar.PhiOf, Icb, Jcb, hcb] using h
  -- left endpoint choice `cLo`
  have hLpos : 0 < CD005Scalar.Js a s := hJpos0 a ⟨le_rfl, (hAcb.trans hcbc0).le⟩
  have hIA_pos : 0 < CD005Scalar.Is a s := hIpos0 a ⟨le_rfl, (hAcb.trans hcbc0).le⟩
  let fLo : ℝ → ℝ := fun c => CD005Scalar.Js a s * branchX (CD005Scalar.Is c s) / 2
  have hfLo_cont : ContinuousOn fLo (Set.Icc a cb) := by
    have hsub : Set.Icc a cb ⊆ Set.Icc a c0 := by
      intro c hc; exact ⟨hc.1, hc.2.trans hcbc0.le⟩
    have hIcont' : ContinuousOn (fun c => CD005Scalar.Is c s) (Set.Icc a cb) :=
      hIcont0.mono hsub
    have hIpos' : ∀ c ∈ Set.Icc a cb, 0 < CD005Scalar.Is c s :=
      fun c hc => hIpos0 c (hsub hc)
    have hXcont := continuousOn_branchX_comp hIcont' hIpos'
    exact (continuousOn_const.mul hXcont).div_const 2
  have hfLo_Abar_lt : fLo a < Ps := by
    have hphi := hstrict a ⟨le_rfl, (hAcb.trans hcbc0).le⟩ (ne_of_lt hAcb)
    have hpeak := branchPeak_lt_of_phi_lt hIA_pos hIcb_pos hphi
    have hf_eq : fLo a = branchPeak (CD005Scalar.Is a s) (CD005Scalar.Js a s) := by
      unfold fLo branchPeak; ring
    simpa [Ps, Icb, Jcb] using hf_eq.symm ▸ hpeak
  have hcont_at_A : ContinuousWithinAt fLo (Set.Icc a cb) a :=
    hfLo_cont.continuousWithinAt ⟨le_rfl, hAcb.le⟩
  obtain ⟨cLo, hAcLo, hcLocb, hfLo_lt⟩ :=
    exists_interior_lt_of_continuousWithinAt_left hAcb hcont_at_A hfLo_Abar_lt
  -- right endpoint choice `cHi`
  let fHi : ℝ → ℝ := fun c => Real.log 2 / branchX (CD005Scalar.Is c s)
  have hfHi_cont : ContinuousOn fHi (Set.Icc cb c0) := by
    have hsub : Set.Icc cb c0 ⊆ Set.Icc a c0 := by
      intro c hc; exact ⟨hAcb.le.trans hc.1, hc.2⟩
    have hIcont' : ContinuousOn (fun c => CD005Scalar.Is c s) (Set.Icc cb c0) :=
      hIcont0.mono hsub
    have hIpos' : ∀ c ∈ Set.Icc cb c0, 0 < CD005Scalar.Is c s :=
      fun c hc => hIpos0 c (hsub hc)
    have hXcont := continuousOn_branchX_comp hIcont' hIpos'
    exact continuousOn_const.div hXcont
      (fun c hc => ne_of_gt (branchX_pos (hIpos' c hc)))
  have hI0_pos : 0 < CD005Scalar.Is c0 s := hIpos0 c0 ⟨(hAcb.trans hcbc0).le, le_rfl⟩
  have hI0_eq_J0 : CD005Scalar.Is c0 s = CD005Scalar.Js c0 s :=
    CD005Scalar.Is_c0Fun_eq_Js hsW
  have hfHi_c0_eq : fHi c0 = branchPeak (CD005Scalar.Is c0 s) (CD005Scalar.Js c0 s) := by
    unfold fHi
    rw [CD005ScalarEnvelope.log_two_div_branchX_eq_branchPeak hI0_pos hI0_eq_J0.symm]
  have hfHi_c0_lt : fHi c0 < Ps := by
    rw [hfHi_c0_eq]
    have hphi := hstrict c0 ⟨(hAcb.trans hcbc0).le, le_rfl⟩ (ne_of_gt hcbc0)
    have hpeak := branchPeak_lt_of_phi_lt hI0_pos hIcb_pos hphi
    simpa [Ps, Icb, Jcb] using hpeak
  have hcont_at_c0 : ContinuousWithinAt fHi (Set.Icc cb c0) c0 :=
    hfHi_cont.continuousWithinAt ⟨hcbc0.le, le_rfl⟩
  obtain ⟨cHi, hcbcHi, hcHic0, hfHi_lt⟩ :=
    exists_interior_lt_of_continuousWithinAt_right hcbc0 hcont_at_c0 hfHi_c0_lt
  have hcLo_cHi : cLo ≤ cHi := hcLocb.le.trans hcbcHi.le
  have hcHi0 : cHi < c0 := hcHic0
  -- `weakB` lower bound (will be instantiated at tolerance `ζ` below)
  -- structural facts on `[cLo,cHi]`
  have hsubK : Set.Icc cLo cHi ⊆ Set.Icc a c0 := by
    intro c hc
    exact ⟨hAcLo.le.trans hc.1, hc.2.trans hcHi0.le⟩
  have hIposK : ∀ c ∈ Set.Icc cLo cHi, 0 < CD005Scalar.Is c s :=
    fun c hc => hIpos0 c (hsubK hc)
  have hJposK : ∀ c ∈ Set.Icc cLo cHi, 0 < CD005Scalar.Js c s :=
    fun c hc => hJpos0 c (hsubK hc)
  have hIcontK : ContinuousOn (fun c => CD005Scalar.Is c s) (Set.Icc cLo cHi) :=
    hIcont0.mono hsubK
  have hJcontK : ContinuousOn (fun c => CD005Scalar.Js c s) (Set.Icc cLo cHi) :=
    hJcont0.mono hsubK
  have hPposK : ∀ c ∈ Set.Icc cLo cHi,
      0 < CD005Scalar.Is c s - CD005Scalar.Js c s := by
    intro c hc
    have hcmem : c ∈ Set.Icc a c0 := hsubK hc
    have hlt : c < c0 := lt_of_le_of_lt hc.2 hcHi0
    have h := hPstrict hcmem ⟨(hAcb.trans hcbc0).le, le_rfl⟩ hlt
    have hP0 : CD005Scalar.Is c0 s - CD005Scalar.Js c0 s = 0 := by
      simpa [CD005Scalar.Pval] using hPc0
    change CD005Scalar.Is c0 s - CD005Scalar.Js c0 s <
      CD005Scalar.Is c s - CD005Scalar.Js c s at h
    rw [hP0] at h
    exact h
  have hcHiJ : (fun c => CD005Scalar.Js c s) cHi < (fun c => CD005Scalar.Is c s) cHi := by
    have h := hPposK cHi ⟨hcLo_cHi, le_rfl⟩
    show CD005Scalar.Js cHi s < CD005Scalar.Is cHi s
    linarith
  have hcb_memK : cb ∈ Set.Icc cLo cHi := ⟨hcLocb.le, hcbcHi.le⟩
  -- peak gap away from `cb`
  let L0 : ℝ := max (Jcb / 2) ((2 * Icb + (Icb - Jcb)) / 2)
  have hL0pos : 0 < L0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hL01 : Jcb / 2 ≤ L0 := le_max_left _ _
  have hL02 : (2 * Icb + (Icb - Jcb)) / 2 ≤ L0 := le_max_right _ _
  let d : ℝ := min (Xs / 2) (η / (2 * L0))
  have hdpos : 0 < d := lt_min (by positivity) (by positivity)
  have hdX : d ≤ Xs / 2 := min_le_left _ _
  have hdη : d ≤ η / (2 * L0) := min_le_right _ _
  -- gap on `K`
  let T : Set ℝ := Set.Icc cLo cHi ∩
    (fun c => |branchX (CD005Scalar.Is c s) - Xs|) ⁻¹' Set.Ici d
  have hXcontK : ContinuousOn (fun c => branchX (CD005Scalar.Is c s))
      (Set.Icc cLo cHi) := continuousOn_branchX_comp hIcontK hIposK
  have hfTcont : ContinuousOn (fun c => |branchX (CD005Scalar.Is c s) - Xs|)
      (Set.Icc cLo cHi) := (hXcontK.sub continuousOn_const).abs
  have hTclosed : IsClosed T := by
    simpa only [T] using
      (hfTcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hTcomp : IsCompact T :=
    isCompact_Icc.of_isClosed_subset hTclosed (by intro c hc; exact hc.1)
  have hcbT : cb ∉ T := by
    intro h
    have hdist : d ≤ |branchX (CD005Scalar.Is cb s) - Xs| := h.2
    have hzero : |branchX (CD005Scalar.Is cb s) - Xs| = 0 := by
      simp [Xs, Icb]
    linarith
  have hstrictPhiK : ∀ c ∈ Set.Icc cLo cHi, c ≠ cb →
      CD005Scalar.Js c s / Real.sqrt (CD005Scalar.Is c s) <
        CD005Scalar.Js cb s / Real.sqrt (CD005Scalar.Is cb s) :=
    fun c hc hne => hstrict c (hsubK hc) hne
  obtain ⟨gmid, hgmid_pos, hgmid_bound⟩ :=
    CD005ScalarEnvelope.peak_gap_of_compact
      (I := fun c => CD005Scalar.Is c s) (J := fun c => CD005Scalar.Js c s)
      (cLo := cLo) (cHi := cHi) (cb := cb)
      hIcontK hJcontK hIposK hJposK hcb_memK hstrictPhiK
      (T := T) (by intro c hc; exact hc.1) hTcomp hcbT
  let g0 : ℝ := Ps - fLo cLo
  let ghi : ℝ := Ps - fHi cHi
  have hg0pos : 0 < g0 := by dsimp [g0, Ps]; linarith
  have hghi_pos : 0 < ghi := by dsimp [ghi, Ps]; linarith
  let g : ℝ := min g0 (min gmid ghi)
  have hgpos : 0 < g := lt_min hg0pos (lt_min hgmid_pos hghi_pos)
  -- helper: weakB is at most the actual peak on the whole positive line
  have hweakB_le_peak : ∀ x : ℝ, 0 < x → weakB s cLo cHi x ≤ Ps := by
    intro x hx
    unfold weakB
    by_cases hxLo : x ≤ branchX (CD005Scalar.Is cLo s)
    · simp only [hxLo, ↓reduceIte]
      have hle : CD005Scalar.Js a s * x / 2 ≤ fLo cLo := by
        unfold fLo
        have hJpos : 0 ≤ CD005Scalar.Js a s := hLpos.le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxLo hJpos) (by norm_num)
      exact (lt_of_le_of_lt hle hfLo_lt).le
    · simp only [hxLo, ↓reduceIte]
      have hxgeLo : branchX (CD005Scalar.Is cLo s) ≤ x := (not_le.mp hxLo).le
      by_cases hxHi : x ≤ branchX (CD005Scalar.Is cHi s)
      · simp only [hxHi, ↓reduceIte]
        have hWeq := W_eq_branchPeak_middle
          (I := fun c => CD005Scalar.Is c s) (J := fun c => CD005Scalar.Js c s)
          (cLo := cLo) (cHi := cHi) (x := x)
          hcLo_cHi hIcontK hIposK hcHiJ hx hxgeLo hxHi
        let cstar := cOfRho (fun c => CD005Scalar.Is c s) cLo cHi (rhoOfX x)
        have hcstar_mem : cstar ∈ Set.Icc cLo cHi := by
          have hex : ∃ c ∈ Set.Icc cLo cHi,
              CD005Scalar.Is c s = rhoOfX x := by
            have hrho_le : rhoOfX x ≤ CD005Scalar.Is cLo s :=
              rhoOfX_le_of_branchX_le (hIposK cLo ⟨le_rfl, hcLo_cHi⟩) hx hxgeLo
            have hrho_ge : CD005Scalar.Is cHi s ≤ rhoOfX x :=
              rhoOfX_ge_of_le_branchX (hIposK cHi ⟨hcLo_cHi, le_rfl⟩) hx hxHi
            exact exists_I_eq_of_mem hcLo_cHi hIcontK hrho_ge hrho_le
          simpa [cstar] using cOfRho_mem hex
        have hIstar : CD005Scalar.Is cstar s = rhoOfX x := by
          have hex : ∃ c ∈ Set.Icc cLo cHi,
              CD005Scalar.Is c s = rhoOfX x := by
            have hrho_le : rhoOfX x ≤ CD005Scalar.Is cLo s :=
              rhoOfX_le_of_branchX_le (hIposK cLo ⟨le_rfl, hcLo_cHi⟩) hx hxgeLo
            have hrho_ge : CD005Scalar.Is cHi s ≤ rhoOfX x :=
              rhoOfX_ge_of_le_branchX (hIposK cHi ⟨hcLo_cHi, le_rfl⟩) hx hxHi
            exact exists_I_eq_of_mem hcLo_cHi hIcontK hrho_ge hrho_le
          simpa [cstar] using I_cOfRho hex
        have hXstar : branchX (CD005Scalar.Is cstar s) = x :=
          branchX_of_rho_eq hx hIstar
        -- convert W to branchPeak at cstar
        have hWeq' : W (fun c => CD005Scalar.Is c s)
            (fun c => CD005Scalar.Js c s) cLo cHi x =
            branchPeak (CD005Scalar.Is cstar s) (CD005Scalar.Js cstar s) := by
          rw [hWeq]
          unfold branchPeak
          rw [hXstar]
        rw [hWeq']
        have hIstar_pos : 0 < CD005Scalar.Is cstar s := hIposK cstar hcstar_mem
        have hmemc0 : cstar ∈ Set.Icc a c0 := hsubK hcstar_mem
        by_cases hcstar_eq : cstar = cb
        · have hPeq : branchPeak (CD005Scalar.Is cb s) (CD005Scalar.Js cb s) = Ps := by
            rw [hPsdef, hIcbdef, hJcbdef]
          refine le_of_eq ?_
          calc branchPeak (CD005Scalar.Is cstar s) (CD005Scalar.Js cstar s)
              = branchPeak (CD005Scalar.Is cb s) (CD005Scalar.Js cb s) := by rw [hcstar_eq]
            _ = Ps := hPeq
        · have hphi := hstrict cstar hmemc0 hcstar_eq
          have hltPeak := branchPeak_lt_of_phi_lt hIstar_pos hIcb_pos hphi
          have : branchPeak (CD005Scalar.Is cstar s) (CD005Scalar.Js cstar s) <
              branchPeak (CD005Scalar.Is cb s) (CD005Scalar.Js cb s) := by
            simpa [Icb, Jcb] using hltPeak
          exact this.le
      · simp only [hxHi, ↓reduceIte]
        have hxgeHi : branchX (CD005Scalar.Is cHi s) ≤ x := (not_le.mp hxHi).le
        have hle' : Real.log 2 / x ≤ Real.log 2 / branchX (CD005Scalar.Is cHi s) := by
          apply div_le_div_of_nonneg_left (CD005ScalarEnvelope.log_two_pos).le
            (branchX_pos (hIposK cHi ⟨hcLo_cHi, le_rfl⟩)) hxgeHi
        have hlt : Real.log 2 / branchX (CD005Scalar.Is cHi s) = fHi cHi := rfl
        rw [hlt] at hle'
        exact (lt_of_le_of_lt hle' hfHi_lt).le
  -- gap bound for weakB away from `Xs`
  have hgap : ∀ x : ℝ, 0 < x → d ≤ |x - Xs| → weakB s cLo cHi x ≤ Ps - g := by
    intro x hx hdist
    have hlePeak := hweakB_le_peak x hx
    by_cases hxLo : x ≤ branchX (CD005Scalar.Is cLo s)
    · have hxle : weakB s cLo cHi x =
          CD005Scalar.Js a s * x / 2 := by
          unfold weakB; rw [ite_eq_left hxLo, ha]
      rw [hxle]
      have hle : CD005Scalar.Js a s * x / 2 ≤ fLo cLo := by
        unfold fLo
        have hJpos : 0 ≤ CD005Scalar.Js a s := hLpos.le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxLo hJpos) (by norm_num)
      have hg0le : g ≤ g0 := min_le_left _ _
      dsimp [g0, Ps] at hg0le ⊢
      linarith
    · have hxgeLo : branchX (CD005Scalar.Is cLo s) ≤ x := (not_le.mp hxLo).le
      by_cases hxHi : x ≤ branchX (CD005Scalar.Is cHi s)
      · have hxle : weakB s cLo cHi x =
            W (fun c => CD005Scalar.Is c s) (fun c => CD005Scalar.Js c s)
              cLo cHi x := by
          unfold weakB; rw [ite_eq_right hxLo, ite_eq_left hxHi]
        rw [hxle]
        have hWeq := W_eq_branchPeak_middle
          (I := fun c => CD005Scalar.Is c s) (J := fun c => CD005Scalar.Js c s)
          (cLo := cLo) (cHi := cHi) (x := x)
          hcLo_cHi hIcontK hIposK hcHiJ hx hxgeLo hxHi
        let cstar := cOfRho (fun c => CD005Scalar.Is c s) cLo cHi (rhoOfX x)
        have hex : ∃ c ∈ Set.Icc cLo cHi, CD005Scalar.Is c s = rhoOfX x := by
          have hrho_le : rhoOfX x ≤ CD005Scalar.Is cLo s :=
            rhoOfX_le_of_branchX_le (hIposK cLo ⟨le_rfl, hcLo_cHi⟩) hx hxgeLo
          have hrho_ge : CD005Scalar.Is cHi s ≤ rhoOfX x :=
            rhoOfX_ge_of_le_branchX (hIposK cHi ⟨hcLo_cHi, le_rfl⟩) hx hxHi
          exact exists_I_eq_of_mem hcLo_cHi hIcontK hrho_ge hrho_le
        have hcstar_mem : cstar ∈ Set.Icc cLo cHi := by simpa [cstar] using cOfRho_mem hex
        have hIstar : CD005Scalar.Is cstar s = rhoOfX x := by
          simpa [cstar] using I_cOfRho hex
        have hXstar : branchX (CD005Scalar.Is cstar s) = x :=
          branchX_of_rho_eq hx hIstar
        have hWeq' : W (fun c => CD005Scalar.Is c s)
            (fun c => CD005Scalar.Js c s) cLo cHi x =
            branchPeak (CD005Scalar.Is cstar s) (CD005Scalar.Js cstar s) := by
          rw [hWeq]; unfold branchPeak; rw [hXstar]
        rw [hWeq']
        have hcstarT : cstar ∈ T := by
          refine ⟨hcstar_mem, ?_⟩
          change d ≤ |branchX (CD005Scalar.Is cstar s) - Xs|
          rw [hXstar]
          exact hdist
        have hbound := hgmid_bound cstar hcstarT
        have hbound2 : branchPeak (CD005Scalar.Is cstar s) (CD005Scalar.Js cstar s) ≤
            Ps - gmid := by simpa [Ps, Icb, Jcb] using hbound
        have hgle : g ≤ gmid := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      · have hxle : weakB s cLo cHi x = Real.log 2 / x := by
          simp [weakB, hxLo, hxHi]
        rw [hxle]
        have hxgeHi : branchX (CD005Scalar.Is cHi s) ≤ x := (not_le.mp hxHi).le
        have hle' : Real.log 2 / x ≤ Real.log 2 / branchX (CD005Scalar.Is cHi s) := by
          apply div_le_div_of_nonneg_left (CD005ScalarEnvelope.log_two_pos).le
            (branchX_pos (hIposK cHi ⟨hcLo_cHi, le_rfl⟩)) hxgeHi
        have hgle : g ≤ ghi := (min_le_right _ _).trans (min_le_right _ _)
        dsimp [ghi, Ps] at hgle ⊢
        have hlt : Real.log 2 / branchX (CD005Scalar.Is cHi s) = fHi cHi := rfl
        rw [hlt] at hle'
        linarith
  -- local agreement for weakB vs the actual branch tent near `Xs`
  have hlocal : ∀ x : ℝ, 0 < x → |x - Xs| < d →
      weakB s cLo cHi x ≤ branchE Icb Jcb x + η / 2 := by
    intro x hx hxdist
    have hdXs : |x - Xs| < Xs / 2 := hxdist.trans_le hdX
    have hWle := hweakB_le_peak x hx
    have hEge : branchPeak Icb Jcb - L0 * |x - Xs| ≤ branchE Icb Jcb x :=
      CD005ScalarEnvelope.branchE_ge_peak_sub hIcb_pos hJcb_pos hIcb_le hx hL01 hL02 hdXs
    have hLdist : L0 * |x - Xs| ≤ η / 2 := by
      have hlt : L0 * |x - Xs| < L0 * d := by
        apply mul_lt_mul_of_pos_left hxdist hL0pos
      have hle : L0 * d ≤ L0 * (η / (2 * L0)) :=
        mul_le_mul_of_nonneg_left hdη hL0pos.le
      have heq : L0 * (η / (2 * L0)) = η / 2 := by
        field_simp [hL0pos.ne']
      linarith
    dsimp [Ps] at hWle hEge
    linarith
  -- bootstrap tolerance
  let ζ : ℝ := min (η / 2) (g / 4)
  have hζpos : 0 < ζ := lt_min (by linarith) (by linarith)
  have hζη : ζ ≤ η / 2 := min_le_left _ _
  have hζg : 3 * ζ < g := by
    have h := min_le_right (η / 2) (g / 4)
    dsimp [ζ] at h ⊢
    nlinarith
  -- weak lower bound with tolerance `ζ`
  obtain ⟨Cw, hCw, hwbound⟩ :=
    exists_budget_log_analyticE_ge_weakB (s := s) (cLo := cLo) (cHi := cHi)
      (η := ζ) hsW hAcLo hcLo_cHi hcHi0 hζpos
  -- upper competitor with tolerance `ζ`
  have hA_cb : CD005Envelope.A s < cb := by
    rw [← CD005Concrete.Abar_eq_A s]; exact hAcb
  have hcbcneg : cb < -1 := lt_trans hcbc0 hc0neg
  have hJcb_log : Jcb < Real.log 6 := by
    have hA' : CD005Envelope.A s < cb := hA_cb
    have hR1 : (1 : ℝ) < CD005Envelope.R s := by
      have h := CD005Scalar.Rbar_window_lower hsW
      rw [CD005Concrete.Rbar_eq_R s] at h
      linarith
    have hR5 : CD005Envelope.R s ≤ (5 : ℝ) / 2 := by
      have h := CD005Scalar.Rbar_window_coarse hsW
      rw [CD005Concrete.Rbar_eq_R s] at h
      exact h.le
    have h := CD005Upper.Jint_lt_log_six hA' hcbcneg hR1 hR5
    rw [CD005Concrete.Jint_eq_Js] at h
    simpa [Jcb, hJcbdef] using h
  obtain ⟨Cu, hCu, hupper⟩ :=
    exists_dual_plan_near_peak (s := s) (c := cb) (I := Icb) (J := Jcb) (ζ := ζ)
      hsW hAcb hcbcneg rfl rfl (by simpa [Icb, Jcb] using hIcb_le)
      (by simpa [Icb] using hIcb_pos) (by simpa [Jcb] using hJcb_pos)
      hJcb_log hζpos
  have hd_le_Xs : d ≤ branchX (CD005Scalar.Is (CD005Scalar.branchStar s) s) / 2 := by
    have : Xs = branchX (CD005Scalar.Is (CD005Scalar.branchStar s) s) := by
      simp [Xs, Icb, cb]
    rw [← this]
    exact hdX
  refine ⟨max Cw Cu, lt_of_lt_of_le hCw (le_max_left _ _), d, hdpos, hd_le_Xs, ?_⟩
  intro C hC p hp
  have hCwC : Cw ≤ C := (le_max_left _ _).trans hC
  have hCuC : Cu ≤ C := (le_max_right _ _).trans hC
  have hCpos : 0 < C := hCw.trans_le hCwC
  have hradpos : 0 < radius s p := radius_pos_of_allowed hs0 hs8 hp.1
  have hlowE := hwbound C hCwC p hp.1
  have hlowLog : Real.log (analyticE s p.n p.bits) =
      Real.log (radius s p) := log_analyticE_eq_log_radius hs0 hs8 hp.1
  have hlow : 0 < radius s p ∧
      -Real.sqrt (C : ℝ) * weakB s cLo cHi (x C p) - ζ * Real.sqrt (C : ℝ) ≤
        Real.log (radius s p) := by
    refine ⟨hradpos, ?_⟩
    rw [← hlowLog]
    exact hlowE
  obtain ⟨v, hv, hvpos, hvlog⟩ := hupper C hCuC
  obtain ⟨hpos, hxclose, hbound⟩ :=
    lower_at_of_weak_rate_local (s := s) (I := Icb) (J := Jcb) (X := Xs) (P := Ps)
      (W := fun x => weakB s cLo cHi x) (C := C) (p := p) (v := v)
      (η := η) (ζ := ζ) (d := d) (g := g)
      hCpos hp hζη hζg hlocal hgap hlow hv hvpos hvlog
  refine ⟨?_, ?_⟩
  · simpa [Xs, Icb] using hxclose
  · have := hbound
    rw [hlowLog]
    simpa [Icb, Jcb] using this

#print axioms CD005Concrete.pointwise_branchLower_left
