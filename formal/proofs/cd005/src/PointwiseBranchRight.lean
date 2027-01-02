import PointwiseBranchLower
set_option linter.all false

set_option maxHeartbeats 1200000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope
open CD005Concrete

namespace CD005Concrete

/-- At the zero-growth `I = J` branch, `branchE I I x = I*x/2` below the peak. -/
lemma branchE_self_eq_half_of_le_branchX {I x : ℝ} (hI : 0 < I) (hx : 0 < x)
    (hle : x ≤ branchX I) : branchE I I x = I * x / 2 := by
  rw [CD005ScalarEnvelope.branchE_eq_half_mul_min hx]
  have hXpos : 0 < branchX I := branchX_pos hI
  have hsq : x ^ 2 ≤ (branchX I) ^ 2 := by nlinarith
  have hXsq := branchX_sq hI
  have hprod : I * x ^ 2 ≤ 2 * Real.log 2 := by
    have h' : I * x ^ 2 ≤ I * (2 * Real.log 2 / I) := by
      apply mul_le_mul_of_nonneg_left _ hI.le
      rw [hXsq] at hsq; exact hsq
    have hcancel : I * (2 * Real.log 2 / I) = 2 * Real.log 2 := by
      field_simp [hI.ne']
    linarith
  have hrho : I ≤ 2 * Real.log 2 / x ^ 2 := by
    rw [le_div_iff₀ (by positivity : 0 < x ^ 2)]
    nlinarith
  have hmin : min I (2 * Real.log 2 / x ^ 2 - (I - I)) = I := by
    rw [sub_self, sub_zero]
    exact min_eq_left hrho
  rw [hmin]
  ring

/-- Two functions continuous at the right endpoint of an interval can be
forced strictly below two thresholds simultaneously at an interior point. -/
lemma exists_interior_two_lt_of_continuousWithinAt_right
    {f g : ℝ → ℝ} {a b C1 C2 : ℝ} (hab : a < b)
    (hf : ContinuousWithinAt f (Set.Icc a b) b) (hg : ContinuousWithinAt g (Set.Icc a b) b)
    (h1 : f b < C1) (h2 : g b < C2) :
    ∃ c, a < c ∧ c < b ∧ f c < C1 ∧ g c < C2 := by
  obtain ⟨δ1, hδ1pos, hδ1⟩ :=
    Metric.continuousWithinAt_iff.mp hf (C1 - f b) (by linarith)
  obtain ⟨δ2, hδ2pos, hδ2⟩ :=
    Metric.continuousWithinAt_iff.mp hg (C2 - g b) (by linarith)
  set ε : ℝ := min (min (δ1 / 2) (δ2 / 2)) ((b - a) / 2)
  have hεpos : 0 < ε :=
    lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have hε1 : ε < δ1 := by
    have h := (min_le_left (min (δ1 / 2) (δ2 / 2)) ((b - a) / 2)).trans
      (min_le_left (δ1 / 2) (δ2 / 2))
    dsimp [ε] at h ⊢; linarith
  have hε2 : ε < δ2 := by
    have h := (min_le_left (min (δ1 / 2) (δ2 / 2)) ((b - a) / 2)).trans
      (min_le_right (δ1 / 2) (δ2 / 2))
    dsimp [ε] at h ⊢; linarith
  have hεb : ε < b - a := by
    have h := min_le_right (min (δ1 / 2) (δ2 / 2)) ((b - a) / 2)
    dsimp [ε] at h ⊢; linarith
  refine ⟨b - ε, by linarith, by linarith, ?_, ?_⟩
  · have hmem : b - ε ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hdist : dist (b - ε) b < δ1 := by
      rw [Real.dist_eq]
      have : b - ε - b = -ε := by ring
      rw [this, abs_neg, abs_of_pos hεpos]
      exact hε1
    have hclose := hδ1 (x := b - ε) hmem hdist
    rw [Real.dist_eq] at hclose
    have h := (abs_lt.mp hclose).2
    linarith
  · have hmem : b - ε ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hdist : dist (b - ε) b < δ2 := by
      rw [Real.dist_eq]
      have : b - ε - b = -ε := by ring
      rw [this, abs_neg, abs_of_pos hεpos]
      exact hε2
    have hclose := hδ2 (x := b - ε) hmem hdist
    rw [Real.dist_eq] at hclose
    have h := (abs_lt.mp hclose).2
    linarith

/-- Two absolute-continuity bounds at the right endpoint can be achieved
simultaneously at one interior point. -/
lemma exists_interior_two_abs_lt_of_continuousWithinAt_right
    {f g : ℝ → ℝ} {a b ε1 ε2 : ℝ} (hab : a < b)
    (hε1 : 0 < ε1) (hε2 : 0 < ε2)
    (hf : ContinuousWithinAt f (Set.Icc a b) b)
    (hg : ContinuousWithinAt g (Set.Icc a b) b) :
    ∃ c, a < c ∧ c < b ∧ |f c - f b| < ε1 ∧ |g c - g b| < ε2 := by
  obtain ⟨δ1, hδ1pos, hδ1⟩ :=
    Metric.continuousWithinAt_iff.mp hf ε1 hε1
  obtain ⟨δ2, hδ2pos, hδ2⟩ :=
    Metric.continuousWithinAt_iff.mp hg ε2 hε2
  set η : ℝ := min (min (δ1 / 2) (δ2 / 2)) ((b - a) / 2)
  have hηpos : 0 < η :=
    lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have hη1 : η < δ1 := by
    have h := (min_le_left (min (δ1 / 2) (δ2 / 2)) ((b - a) / 2)).trans
      (min_le_left (δ1 / 2) (δ2 / 2))
    dsimp [η] at h ⊢; linarith
  have hη2 : η < δ2 := by
    have h := (min_le_left (min (δ1 / 2) (δ2 / 2)) ((b - a) / 2)).trans
      (min_le_right (δ1 / 2) (δ2 / 2))
    dsimp [η] at h ⊢; linarith
  have hηb : η < b - a := by
    have h := min_le_right (min (δ1 / 2) (δ2 / 2)) ((b - a) / 2)
    dsimp [η] at h ⊢; linarith
  refine ⟨b - η, by linarith, by linarith, ?_, ?_⟩
  · have hmem : b - η ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hdist : dist (b - η) b < δ1 := by
      rw [Real.dist_eq]
      have : b - η - b = -η := by ring
      rw [this, abs_neg, abs_of_pos hηpos]
      exact hη1
    have hclose := hδ1 (x := b - η) hmem hdist
    rwa [Real.dist_eq] at hclose
  · have hmem : b - η ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hdist : dist (b - η) b < δ2 := by
      rw [Real.dist_eq]
      have : b - η - b = -η := by ring
      rw [this, abs_neg, abs_of_pos hηpos]
      exact hη2
    have hclose := hδ2 (x := b - η) hmem hdist
    rwa [Real.dist_eq] at hclose

/-! ### Pointwise lower bound at the right (`c0Fun`) branch -/

theorem pointwise_branchLower_right
    {s η : ℝ} (hsW : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi)
    (hη : 0 < η)
    (hH : CD005Scalar.HOf CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.c0Fun s < 0)
    (hU : CD005Scalar.UniformNSigns) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∃ d : ℝ, 0 < d ∧
      d ≤ branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s) / 2 ∧
      ∀ C : ℕ, C₀ ≤ C → ∀ p : Plan, optimal s C p →
        |x C p - branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s)| < d ∧
        -Real.sqrt (C : ℝ) *
            branchE (CD005Scalar.Is (CD005Scalar.c0Fun s) s)
              (CD005Scalar.Js (CD005Scalar.c0Fun s) s) (x C p) -
          η * Real.sqrt (C : ℝ) ≤
        Real.log (analyticE s p.n p.bits) := by
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [CD005Scalar.sLo]) hsW.1
  have hs8 : s < 1 / 8 := by
    have h := hsW.2; norm_num [CD005Scalar.sHi] at h; linarith
  set a : ℝ := CD005Scalar.Abar s with ha
  set cb : ℝ := CD005Scalar.c0Fun s with hcb
  have hAcb : a < cb := (CD005Scalar.c0Fun_spec hsW).1
  have hcbneg : cb < -1 := (CD005Scalar.c0Fun_spec hsW).2.1
  have hPcb : CD005Scalar.Pval cb s = 0 := (CD005Scalar.c0Fun_spec hsW).2.2
  have hIcont0 := CD005Scalar.continuousOn_Is_Icc_Abar_c0 hsW
  have hJcont0 := CD005Scalar.continuousOn_Js_Icc_Abar_c0 hsW
  have hIpos0 := CD005Scalar.Is_pos_Icc_Abar_c0 hsW
  have hJpos0 := CD005Scalar.Js_pos_Icc_Abar_c0 hsW
  have hIstrict := CD005Scalar.Is_strictAnti_Icc_Abar_c0 hsW
  have hPstrict := CD005Scalar.Pval_strictAnti_Icc_Abar_c0 hsW
  have hI0_pos : 0 < CD005Scalar.Is cb s := hIpos0 cb ⟨hAcb.le, le_rfl⟩
  have hI0_eq_J0 : CD005Scalar.Is cb s = CD005Scalar.Js cb s :=
    CD005Scalar.Is_c0Fun_eq_Js hsW
  set I0 : ℝ := CD005Scalar.Is cb s with hI0def
  have hJ0_eq_I0 : CD005Scalar.Js cb s = I0 := by simpa [I0] using hI0_eq_J0.symm
  set Xs : ℝ := branchX I0 with hXsdef
  have hXs_pos : 0 < Xs := branchX_pos hI0_pos
  set Ps : ℝ := branchPeak I0 I0 with hPsdef
  have hPeak_cb : branchPeak (CD005Scalar.Is cb s) (CD005Scalar.Js cb s) = Ps := by
    dsimp [Ps]
    rw [← hI0def, hI0_eq_J0]
  have hXeq_cb : branchX (CD005Scalar.Is cb s) = Xs := by
    simp [Xs, hI0def]
  have hPs_eq : Ps = Real.log 2 / Xs := by
    have h := branchPeak_c0_eq_log_div_branchX hsW
    have h1 : branchPeak (CD005Scalar.Is cb s) (CD005Scalar.Js cb s) =
        Real.log 2 / branchX (CD005Scalar.Is cb s) := by
      simpa [hcb] using h
    rw [← hPeak_cb, h1, hXeq_cb]
  -- strict maximization at `cb = c0Fun s`
  have hstrict : ∀ c ∈ Set.Icc a cb, c ≠ cb →
      CD005Scalar.Js c s / Real.sqrt (CD005Scalar.Is c s) <
        CD005Scalar.Js cb s / Real.sqrt (CD005Scalar.Is cb s) := by
    intro c hc hne
    have h := CD005Scalar.strictMax_c0_of_Hneg hU hsW hH c hc hne
    simpa [CD005Scalar.PhiOf, hcb] using h
  -- left endpoint choice `cLo` near `Abar`
  have hLpos : 0 < CD005Scalar.Js a s := hJpos0 a ⟨le_rfl, hAcb.le⟩
  have hIA_pos : 0 < CD005Scalar.Is a s := hIpos0 a ⟨le_rfl, hAcb.le⟩
  let fLo : ℝ → ℝ := fun c => CD005Scalar.Js a s * branchX (CD005Scalar.Is c s) / 2
  have hfLo_cont : ContinuousOn fLo (Set.Icc a cb) := by
    have hIcont' : ContinuousOn (fun c => CD005Scalar.Is c s) (Set.Icc a cb) :=
      hIcont0
    have hIpos' : ∀ c ∈ Set.Icc a cb, 0 < CD005Scalar.Is c s :=
      fun c hc => hIpos0 c hc
    have hXcont := continuousOn_branchX_comp hIcont' hIpos'
    exact (continuousOn_const.mul hXcont).div_const 2
  have hfLo_Abar_lt : fLo a < Ps := by
    have hphi := hstrict a ⟨le_rfl, hAcb.le⟩ (ne_of_lt hAcb)
    have hpeak := branchPeak_lt_of_phi_lt hIA_pos hI0_pos hphi
    have hf_eq : fLo a = branchPeak (CD005Scalar.Is a s) (CD005Scalar.Js a s) := by
      unfold fLo branchPeak; ring
    have hpeak' : branchPeak (CD005Scalar.Is a s) (CD005Scalar.Js a s) <
        branchPeak (CD005Scalar.Is cb s) (CD005Scalar.Js cb s) := by
      simpa [hcb] using hpeak
    rw [hf_eq, ← hPeak_cb]
    exact hpeak'
  have hcont_at_A : ContinuousWithinAt fLo (Set.Icc a cb) a :=
    hfLo_cont.continuousWithinAt ⟨le_rfl, hAcb.le⟩
  obtain ⟨cLo, hAcLo, hcLocb, hfLo_lt⟩ :=
    exists_interior_lt_of_continuousWithinAt_left hAcb hcont_at_A hfLo_Abar_lt
  -- right endpoint choice `cHi` close to `cb = c0`
  let εX : ℝ := min (Xs / 4) (η / (8 * I0))
  have hεXpos : 0 < εX := lt_min (by positivity) (by positivity)
  have hεX_Xs : εX ≤ Xs / 4 := min_le_left _ _
  have hεX_η : εX ≤ η / (8 * I0) := min_le_right _ _
  let σJ : ℝ := η / (4 * Xs)
  have hσJpos : 0 < σJ := by positivity
  have hfJ_cont : ContinuousWithinAt (fun c => CD005Scalar.Js c s) (Set.Icc cLo cb) cb := by
    have hcont : ContinuousOn (fun c => CD005Scalar.Js c s) (Set.Icc cLo cb) :=
      hJcont0.mono (by intro c hc; exact ⟨hAcLo.le.trans hc.1, hc.2⟩)
    exact hcont.continuousWithinAt ⟨hcLocb.le, le_rfl⟩
  have hfX_cont : ContinuousWithinAt
      (fun c => branchX (CD005Scalar.Is c s)) (Set.Icc cLo cb) cb := by
    have hcont : ContinuousOn (fun c => CD005Scalar.Is c s) (Set.Icc cLo cb) :=
      hIcont0.mono (by intro c hc; exact ⟨hAcLo.le.trans hc.1, hc.2⟩)
    have hpos : ∀ c ∈ Set.Icc cLo cb, 0 < CD005Scalar.Is c s :=
      fun c hc => hIpos0 c ⟨hAcLo.le.trans hc.1, hc.2⟩
    have hXcont := continuousOn_branchX_comp hcont hpos
    exact hXcont.continuousWithinAt ⟨hcLocb.le, le_rfl⟩
  have hcbX : branchX (CD005Scalar.Is cb s) = Xs := by
    simp [Xs, I0, hcb]
  obtain ⟨cHi, hcLoHi, hcHicb, hAbsJ, hAbsX⟩ :=
    exists_interior_two_abs_lt_of_continuousWithinAt_right
      (f := fun c => CD005Scalar.Js c s)
      (g := fun c => branchX (CD005Scalar.Is c s))
      (a := cLo) (b := cb) (ε1 := σJ) (ε2 := εX)
      hcLocb hσJpos hεXpos hfJ_cont hfX_cont
  have hJsHi_lt : CD005Scalar.Js cHi s < I0 + σJ := by
    have hJcb : CD005Scalar.Js cb s = I0 := by simpa [hcb] using hJ0_eq_I0
    have h := (abs_lt.mp hAbsJ).2
    rw [hJcb] at h
    linarith
  have hJsHi_le : CD005Scalar.Js cHi s ≤ I0 + σJ := hJsHi_lt.le
  have hXHi_close : |branchX (CD005Scalar.Is cHi s) - Xs| < εX := by
    have hXcb : branchX (CD005Scalar.Is cb s) = Xs := hcbX
    rwa [hXcb] at hAbsX
  have hIlt : CD005Scalar.Is cb s < CD005Scalar.Is cHi s := by
    have hmem1 : cHi ∈ Set.Icc a cb :=
      ⟨hAcLo.le.trans hcLoHi.le, hcHicb.le⟩
    have hmem2 : cb ∈ Set.Icc a cb := ⟨hAcLo.le.trans hcLocb.le, le_rfl⟩
    exact hIstrict hmem1 hmem2 hcHicb
  have hXlt : branchX (CD005Scalar.Is cHi s) < Xs := by
    have := branchX_strictAnti hI0_pos (by simpa [I0, hcb] using hIlt)
    simpa [Xs, I0, hcb] using this
  let d : ℝ := Xs - branchX (CD005Scalar.Is cHi s)
  have hdpos : 0 < d := by dsimp [d]; linarith
  have hdε : d < εX := by
    have h := (abs_lt.mp hXHi_close).1
    dsimp [d]; linarith
  have hdXs : d < Xs / 2 := by
    have h1 : d < Xs / 4 := lt_of_lt_of_le hdε hεX_Xs
    linarith
  have hdη : d ≤ η / (8 * I0) := (le_of_lt hdε).trans hεX_η
  -- structural facts on `K = [cLo, cHi]`
  have hsubK : Set.Icc cLo cHi ⊆ Set.Icc a cb := by
    intro c hc; exact ⟨hAcLo.le.trans hc.1, hc.2.trans hcHicb.le⟩
  have hIposK : ∀ c ∈ Set.Icc cLo cHi, 0 < CD005Scalar.Is c s :=
    fun c hc => hIpos0 c (hsubK hc)
  have hJposK : ∀ c ∈ Set.Icc cLo cHi, 0 < CD005Scalar.Js c s :=
    fun c hc => hJpos0 c (hsubK hc)
  have hIcontK : ContinuousOn (fun c => CD005Scalar.Is c s) (Set.Icc cLo cHi) :=
    hIcont0.mono (by intro c hc; exact hsubK hc)
  have hJcontK : ContinuousOn (fun c => CD005Scalar.Js c s) (Set.Icc cLo cHi) :=
    hJcont0.mono (by intro c hc; exact hsubK hc)
  have hPposK : ∀ c ∈ Set.Icc cLo cHi,
      0 < CD005Scalar.Is c s - CD005Scalar.Js c s := by
    intro c hc
    have hcmem : c ∈ Set.Icc a cb := hsubK hc
    have hlt : c < cb := lt_of_le_of_lt hc.2 hcHicb
    have h := hPstrict hcmem ⟨hAcb.le, le_rfl⟩ hlt
    have hP0 : CD005Scalar.Is cb s - CD005Scalar.Js cb s = 0 := by
      simpa [CD005Scalar.Pval] using hPcb
    change CD005Scalar.Is cb s - CD005Scalar.Js cb s <
      CD005Scalar.Is c s - CD005Scalar.Js c s at h
    rw [hP0] at h
    exact h
  have hcHiJ : (fun c => CD005Scalar.Js c s) cHi < (fun c => CD005Scalar.Is c s) cHi := by
    have h := hPposK cHi ⟨hcLoHi.le, le_rfl⟩
    show CD005Scalar.Js cHi s < CD005Scalar.Is cHi s
    linarith
  -- peak gap on `K` using the larger domain `[cLo, cb]`
  let T0 : Set ℝ := Set.Icc cLo cHi
  have hIposBig : ∀ c ∈ Set.Icc cLo cb, 0 < CD005Scalar.Is c s :=
    fun c hc => hIpos0 c ⟨hAcLo.le.trans hc.1, hc.2⟩
  have hJposBig : ∀ c ∈ Set.Icc cLo cb, 0 < CD005Scalar.Js c s :=
    fun c hc => hJpos0 c ⟨hAcLo.le.trans hc.1, hc.2⟩
  have hIcontBig : ContinuousOn (fun c => CD005Scalar.Is c s) (Set.Icc cLo cb) :=
    hIcont0.mono (by intro c hc; exact ⟨hAcLo.le.trans hc.1, hc.2⟩)
  have hJcontBig : ContinuousOn (fun c => CD005Scalar.Js c s) (Set.Icc cLo cb) :=
    hJcont0.mono (by intro c hc; exact ⟨hAcLo.le.trans hc.1, hc.2⟩)
  have hcbBig : cb ∈ Set.Icc cLo cb := ⟨hcLocb.le, le_rfl⟩
  have hstrictBig : ∀ c ∈ Set.Icc cLo cb, c ≠ cb →
      CD005Scalar.Js c s / Real.sqrt (CD005Scalar.Is c s) <
        CD005Scalar.Js cb s / Real.sqrt (CD005Scalar.Is cb s) := by
    intro c hc hne
    exact hstrict c ⟨hAcLo.le.trans hc.1, hc.2⟩ hne
  have hT0sub : T0 ⊆ Set.Icc cLo cb := by
    intro c hc; exact ⟨hc.1, hc.2.trans hcHicb.le⟩
  have hT0comp : IsCompact T0 := isCompact_Icc
  have hcbT0 : cb ∉ T0 := by
    intro h; have := h.2; linarith [hcHicb]
  obtain ⟨gmid, hgmid_pos, hgmid_bound⟩ :=
    CD005ScalarEnvelope.peak_gap_of_compact
      (I := fun c => CD005Scalar.Is c s) (J := fun c => CD005Scalar.Js c s)
      (cLo := cLo) (cHi := cb) (cb := cb)
      hIcontBig hJcontBig hIposBig hJposBig hcbBig hstrictBig
      (T := T0) hT0sub hT0comp hcbT0
  let g0 : ℝ := Ps - fLo cLo
  let gq : ℝ := Ps - Real.log 2 / (Xs + d)
  have hg0pos : 0 < g0 := by dsimp [g0, Ps]; linarith
  have hgqpos : 0 < gq := by
    dsimp [gq]
    rw [hPs_eq]
    have hlt : Real.log 2 / (Xs + d) < Real.log 2 / Xs :=
      div_lt_div_of_pos_left CD005ScalarEnvelope.log_two_pos hXs_pos (by linarith)
    linarith
  let g : ℝ := min g0 (min gmid gq)
  have hgpos : 0 < g := lt_min hg0pos (lt_min hgmid_pos hgqpos)
  -- gap bound for weakB away from `Xs`
  have hgap : ∀ x : ℝ, 0 < x → d ≤ |x - Xs| → weakB s cLo cHi x ≤ Ps - g := by
    intro x hx hdist
    by_cases hxLo : x ≤ branchX (CD005Scalar.Is cLo s)
    · have hxle : weakB s cLo cHi x = CD005Scalar.Js a s * x / 2 := by
        unfold weakB; rw [ite_eq_left hxLo, ha]
      rw [hxle]
      have hle : CD005Scalar.Js a s * x / 2 ≤ fLo cLo := by
        unfold fLo
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxLo hLpos.le) (by norm_num)
      have hg0le : g ≤ g0 := min_le_left _ _
      have hf_lt : fLo cLo < Ps := hfLo_lt
      have hg0val : g0 = Ps - fLo cLo := rfl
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
          hcLoHi.le hIcontK hIposK hcHiJ hx hxgeLo hxHi
        let cstar := cOfRho (fun c => CD005Scalar.Is c s) cLo cHi (rhoOfX x)
        have hex : ∃ c ∈ Set.Icc cLo cHi, CD005Scalar.Is c s = rhoOfX x := by
          exact exists_I_eq_of_mem hcLoHi.le hIcontK
            (rhoOfX_ge_of_le_branchX (hIposK cHi ⟨hcLoHi.le, le_rfl⟩) hx hxHi)
            (rhoOfX_le_of_branchX_le (hIposK cLo ⟨le_rfl, hcLoHi.le⟩) hx hxgeLo)
        have hcstar_mem : cstar ∈ Set.Icc cLo cHi := by simpa [cstar] using cOfRho_mem hex
        have hIstar : CD005Scalar.Is cstar s = rhoOfX x := by
          simpa [cstar] using I_cOfRho hex
        have hXstar : branchX (CD005Scalar.Is cstar s) = x := branchX_of_rho_eq hx hIstar
        have hWeq' : W (fun c => CD005Scalar.Is c s)
            (fun c => CD005Scalar.Js c s) cLo cHi x =
            branchPeak (CD005Scalar.Is cstar s) (CD005Scalar.Js cstar s) := by
          rw [hWeq]; unfold branchPeak; rw [hXstar]
        rw [hWeq']
        have hbound := hgmid_bound cstar hcstar_mem
        have hbound2 : branchPeak (CD005Scalar.Is cstar s) (CD005Scalar.Js cstar s) ≤
            Ps - gmid := by
          rwa [hPeak_cb] at hbound
        have hgle : g ≤ gmid := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      · have hxgeHi : branchX (CD005Scalar.Is cHi s) ≤ x := (not_le.mp hxHi).le
        have hxgt : Xs - d ≤ x := by
          have hddef : d = Xs - branchX (CD005Scalar.Is cHi s) := rfl
          linarith
        have hx_s : Xs + d ≤ x := by
          by_contra hnot
          have hxlt : x < Xs + d := lt_of_not_ge hnot
          have habs : |x - Xs| < d := by
            rw [abs_lt]
            constructor <;> linarith
          linarith
        have hxle : weakB s cLo cHi x = Real.log 2 / x := by
          unfold weakB; rw [ite_eq_right hxLo, ite_eq_right hxHi]
        rw [hxle]
        have hle' : Real.log 2 / x ≤ Real.log 2 / (Xs + d) := by
          apply div_le_div_of_nonneg_left (CD005ScalarEnvelope.log_two_pos).le
            (by positivity) hx_s
        have hgle : g ≤ gq := (min_le_right _ _).trans (min_le_right _ _)
        have hgqval : gq = Ps - Real.log 2 / (Xs + d) := rfl
        linarith
  -- local agreement near `Xs`
  have hlocal : ∀ x : ℝ, 0 < x → |x - Xs| < d →
      weakB s cLo cHi x ≤ branchE I0 I0 x + η / 2 := by
    intro x hx hxdist
    by_cases hxge : Xs ≤ x
    · have hxHi : ¬ x ≤ branchX (CD005Scalar.Is cHi s) := by
        have hlt : branchX (CD005Scalar.Is cHi s) < Xs := hXlt
        linarith
      have hxLo : ¬ x ≤ branchX (CD005Scalar.Is cLo s) := by
        have hlt : branchX (CD005Scalar.Is cLo s) < branchX (CD005Scalar.Is cHi s) := by
          have hIlt2 : CD005Scalar.Is cHi s < CD005Scalar.Is cLo s := by
            have hmem1 : cLo ∈ Set.Icc a cb := ⟨hAcLo.le, hcLocb.le⟩
            have hmem2 : cHi ∈ Set.Icc a cb := ⟨hAcLo.le.trans hcLoHi.le, hcHicb.le⟩
            exact hIstrict hmem1 hmem2 hcLoHi
          have := branchX_strictAnti (hIposK cHi ⟨hcLoHi.le, le_rfl⟩) hIlt2
          simpa using this
        linarith
      have hxle : weakB s cLo cHi x = Real.log 2 / x := by
        unfold weakB; rw [ite_eq_right hxLo, ite_eq_right hxHi]
      rw [hxle]
      have hE : branchE I0 I0 x = Real.log 2 / x :=
        CD005ScalarEnvelope.branchE_I_self_of_branchX_le hI0_pos hx
          (by simpa [Xs] using hxge)
      rw [hE]
      linarith
    · have hxlt : x < Xs := lt_of_not_ge hxge
      have hxgt : Xs - d < x := by
        have := (abs_lt.mp hxdist).1
        linarith
      have hXeq : branchX (CD005Scalar.Is cHi s) = Xs - d := by
        dsimp [d]; ring
      have hxHi : ¬ x ≤ branchX (CD005Scalar.Is cHi s) := by
        rw [hXeq]; linarith
      have hxLo : ¬ x ≤ branchX (CD005Scalar.Is cLo s) := by
        have hlt : branchX (CD005Scalar.Is cLo s) < branchX (CD005Scalar.Is cHi s) := by
          have hIlt2 : CD005Scalar.Is cHi s < CD005Scalar.Is cLo s := by
            have hmem1 : cLo ∈ Set.Icc a cb := ⟨hAcLo.le, hcLocb.le⟩
            have hmem2 : cHi ∈ Set.Icc a cb := ⟨hAcLo.le.trans hcLoHi.le, hcHicb.le⟩
            exact hIstrict hmem1 hmem2 hcLoHi
          have := branchX_strictAnti (hIposK cHi ⟨hcLoHi.le, le_rfl⟩) hIlt2
          simpa using this
        have hXeq' : branchX (CD005Scalar.Is cHi s) = Xs - d := hXeq
        linarith
      have hxle : weakB s cLo cHi x = Real.log 2 / x := by
        unfold weakB; rw [ite_eq_right hxLo, ite_eq_right hxHi]
      rw [hxle]
      have hE : branchE I0 I0 x = I0 * x / 2 :=
        branchE_self_eq_half_of_le_branchX hI0_pos hx (by simpa [Xs] using hxlt.le)
      rw [hE]
      -- difference estimate
      have hxhalf : Xs / 2 < x := by linarith [hdXs]
      have hlogeq : Real.log 2 = I0 * Xs ^ 2 / 2 := by
        have h := log_two_eq hI0_pos
        simpa [Xs] using h
      have hdiff : Real.log 2 / x - I0 * x / 2 =
          I0 / 2 * ((Xs - x) * (Xs + x) / x) := by
        rw [hlogeq]
        field_simp [hx.ne']
        ring
      have hbound : Real.log 2 / x - I0 * x / 2 ≤ η / 2 := by
        rw [hdiff]
        have h1 : 0 < Xs - x := by linarith
        have hratio : (Xs + x) / x ≤ 3 := by
          rw [div_le_iff₀ hx]
          nlinarith
        have hxle_d : Xs - x ≤ d := by
          have h := (abs_lt.mp hxdist).1
          linarith
        have hprod : (Xs - x) * (Xs + x) / x ≤ 3 * d := by
          have hstep1 := mul_le_mul_of_nonneg_right hxle_d (by positivity : 0 ≤ (Xs + x) / x)
          have hstep2 : d * ((Xs + x) / x) ≤ d * 3 :=
            mul_le_mul_of_nonneg_left hratio hdpos.le
          have hle : (Xs - x) * ((Xs + x) / x) ≤ 3 * d := by
            calc (Xs - x) * ((Xs + x) / x) ≤ d * ((Xs + x) / x) := hstep1
              _ ≤ d * 3 := hstep2
              _ = 3 * d := by ring
          calc (Xs - x) * (Xs + x) / x = (Xs - x) * ((Xs + x) / x) := by ring
            _ ≤ 3 * d := hle
        have hIpos' : 0 ≤ I0 / 2 := by positivity
        have hstep := mul_le_mul_of_nonneg_left hprod hIpos'
        have hlast : I0 / 2 * (3 * d) ≤ η / 2 := by
          have hd' : d ≤ η / (4 * I0) := by
            calc d ≤ η / (8 * I0) := hdη
              _ ≤ η / (4 * I0) := by
                apply div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          have hmul := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (3 * I0) / 2)
          have heq : (3 * I0) / 2 * (η / (4 * I0)) = 3 * η / 8 := by
            field_simp [hI0_pos.ne']; ring
          have h3 : I0 / 2 * (3 * d) = (3 * I0) / 2 * d := by ring
          rw [h3]
          linarith
        linarith
      linarith
  -- bootstrap
  let ζ : ℝ := min (η / 2) (g / 4)
  have hζpos : 0 < ζ := lt_min (by linarith) (by linarith)
  have hζη : ζ ≤ η / 2 := min_le_left _ _
  have hζg : 3 * ζ < g := by
    have h := min_le_right (η / 2) (g / 4)
    dsimp [ζ] at h ⊢
    nlinarith
  obtain ⟨Cw, hCw, hwbound⟩ :=
    exists_budget_log_analyticE_ge_weakB (s := s) (cLo := cLo) (cHi := cHi)
      (η := ζ) hsW hAcLo hcLoHi.le hcHicb hζpos
  have hJ0_log : I0 < Real.log 6 := by
    have hA' : CD005Envelope.A s < cb := by
      rw [← CD005Concrete.Abar_eq_A s]; exact hAcb
    have hR1 : (1 : ℝ) < CD005Envelope.R s := by
      have h := CD005Scalar.Rbar_window_lower hsW
      rw [CD005Concrete.Rbar_eq_R s] at h
      linarith
    have hR5 : CD005Envelope.R s ≤ (5 : ℝ) / 2 := by
      have h := CD005Scalar.Rbar_window_coarse hsW
      rw [CD005Concrete.Rbar_eq_R s] at h
      exact h.le
    have h := CD005Upper.Jint_lt_log_six hA' hcbneg hR1 hR5
    rw [CD005Concrete.Jint_eq_Js] at h
    have hJs : CD005Scalar.Js cb s = I0 := hJ0_eq_I0
    rwa [hJs] at h
  have hIJ0 : CD005Scalar.Js cb s ≤ CD005Scalar.Is cb s := by
    rw [hJ0_eq_I0, ← hI0def]
  obtain ⟨Cu, hCu, hupper⟩ :=
    exists_dual_plan_near_peak (s := s) (c := cb) (I := I0) (J := I0) (ζ := ζ)
      hsW hAcb hcbneg hI0def hJ0_eq_I0.symm hIJ0
      (by simpa [I0] using hI0_pos) (by simpa [I0] using hI0_pos)
      hJ0_log hζpos
  have hd_le_Xs : d ≤ branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s) / 2 := by
    have : Xs = branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s) := by
      simp [Xs, I0, hcb]
    rw [← this]
    exact hdXs.le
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
    lower_at_of_weak_rate_local (s := s) (I := I0) (J := I0) (X := Xs) (P := Ps)
      (W := fun x => weakB s cLo cHi x) (C := C) (p := p) (v := v)
      (η := η) (ζ := ζ) (d := d) (g := g)
      hCpos hp hζη hζg hlocal hgap hlow hv hvpos hvlog
  refine ⟨?_, ?_⟩
  · simpa [Xs, I0, hcb] using hxclose
  · have hIs : CD005Scalar.Is (CD005Scalar.c0Fun s) s = I0 := by
      rw [← hcb, ← hI0def]
    have hJs : CD005Scalar.Js (CD005Scalar.c0Fun s) s = I0 := by
      rw [← hcb, hJ0_eq_I0]
    have hEq : branchE (CD005Scalar.Is (CD005Scalar.c0Fun s) s)
        (CD005Scalar.Js (CD005Scalar.c0Fun s) s) (x C p) =
        branchE I0 I0 (x C p) := by
      rw [hIs, hJs]
    rw [hlowLog]
    rw [hEq]
    exact hbound

#print axioms CD005Concrete.pointwise_branchLower_right
