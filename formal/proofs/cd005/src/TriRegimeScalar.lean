import ScalarEnvelope
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar

namespace CD005ScalarEnvelope

/-- Small allocations use the unconstrained rate, the compact middle uses the
maximal condenser envelope, and large allocations use quantization. -/
noncomputable def triW (U x₀ b : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < x₀ then U * x / 2 else if x < b then W x else Real.log 2 / x

lemma triW_of_lt {U x₀ b : ℝ} {W : ℝ → ℝ} {x : ℝ} (hx : x < x₀) :
    triW U x₀ b W x = U * x / 2 := by simp [triW, hx]

lemma triW_of_mid {U x₀ b : ℝ} {W : ℝ → ℝ} {x : ℝ}
    (hx₀ : x₀ ≤ x) (hxb : x < b) : triW U x₀ b W x = W x := by
  simp [triW, not_lt.mpr hx₀, hxb]

lemma triW_of_ge {U x₀ b : ℝ} {W : ℝ → ℝ} {x : ℝ} (hx₀b : x₀ < b)
    (hxb : b ≤ x) : triW U x₀ b W x = Real.log 2 / x := by
  simp [triW, show ¬ x < x₀ by linarith, not_lt.mpr hxb]

lemma branchX_strictAnti {I₁ I₂ : ℝ} (hI₂ : 0 < I₂) (h : I₂ < I₁) :
    branchX I₁ < branchX I₂ := by
  have hlog : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hI₁ : 0 < I₁ := hI₂.trans h
  unfold branchX
  exact Real.sqrt_lt_sqrt (div_nonneg hlog.le hI₁.le)
    (div_lt_div_of_pos_left hlog hI₂ h)

lemma branchE_I_self_of_branchX_le {I x : ℝ} (hI : 0 < I) (hx : 0 < x)
    (hbx : branchX I ≤ x) : branchE I I x = Real.log 2 / x := by
  have hb2 : (branchX I) ^ 2 ≤ x ^ 2 := by
    nlinarith [hbx, hx, branchX_pos hI]
  have hIX := log_two_eq hI
  have hρ : 2 * Real.log 2 / x ^ 2 ≤ I := by
    rw [div_le_iff₀ (pow_pos hx 2)]
    nlinarith
  rw [branchE_eq_half_mul_min hx]
  have hmin : min I (2 * Real.log 2 / x ^ 2 - (I - I)) =
      2 * Real.log 2 / x ^ 2 := by
    rw [sub_self, sub_zero]
    exact min_eq_right hρ
  rw [hmin]
  field_simp [hx.ne']

/-- Peak bound for the three-regime envelope. -/
lemma triW_le_peak {I J : ℝ → ℝ} {cLo cHi cb U : ℝ}
    (hle : cLo ≤ cHi) (hcbLo : cLo < cb) (hcbHi : cb ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hIstrict : StrictAntiOn I (Set.Icc cLo cHi))
    (hJanti : AntitoneOn J (Set.Icc cLo cHi))
    (hPanti : AntitoneOn (fun z => I z - J z) (Set.Icc cLo cHi))
    (hIeqJ_hi : I cHi = J cHi)
    (hIpos : ∀ c ∈ Set.Icc cLo cHi, 0 < I c)
    (hJpos : ∀ c ∈ Set.Icc cLo cHi, 0 < J c)
    (hstrictPhi : ∀ c ∈ Set.Icc cLo cHi, c ≠ cb →
      J c / Real.sqrt (I c) < J cb / Real.sqrt (I cb))
    (hU : 0 < U) (hsmall : U * branchX (I cLo) / 2 < branchPeak (I cb) (J cb))
    {x : ℝ} (hx : 0 < x) :
    triW U (branchX (I cLo)) (branchX (I cHi)) (W I J cLo cHi) x ≤
      branchPeak (I cb) (J cb) := by
  let P := branchPeak (I cb) (J cb)
  have hcHi : cHi ∈ Set.Icc cLo cHi := ⟨hle, le_rfl⟩
  have hcLo : cLo ∈ Set.Icc cLo cHi := ⟨le_rfl, hle⟩
  have hcb : cb ∈ Set.Icc cLo cHi := ⟨hcbLo.le, hcbHi⟩
  have hPhi : ∀ c ∈ Set.Icc cLo cHi,
      J c / Real.sqrt (I c) ≤ J cb / Real.sqrt (I cb) := by
    intro c hc
    by_cases h : c = cb
    · subst c; exact le_rfl
    · exact (hstrictPhi c hc h).le
  have hlogb : Real.log 2 / branchX (I cHi) ≤ P := by
    rw [log_two_div_branchX_eq_branchPeak (hIpos cHi hcHi) hIeqJ_hi.symm]
    exact branchPeak_mono_of_phi_le (hIpos cHi hcHi) (hIpos cb hcb) (hPhi cHi hcHi)
  have hx0b : branchX (I cLo) < branchX (I cHi) :=
    branchX_strictAnti (hIpos cHi hcHi) (hIstrict hcLo hcHi (hcbLo.trans_le hcbHi))
  by_cases hx0 : x < branchX (I cLo)
  · rw [triW_of_lt hx0]
    have hmul := mul_lt_mul_of_pos_left hx0 hU
    nlinarith [hmul, hsmall]
  · by_cases hxb : x < branchX (I cHi)
    · rw [triW_of_mid (le_of_not_gt hx0) hxb]
      exact W_le_branchPeak hle hIcont hIstrict hJanti hPanti hIeqJ_hi
        hIpos hJpos hcb hPhi hx
    · rw [triW_of_ge hx0b (le_of_not_gt hxb)]
      have hb : 0 < branchX (I cHi) := branchX_pos (hIpos cHi hcHi)
      have hx' : branchX (I cHi) ≤ x := le_of_not_gt hxb
      exact (div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le hb hx').trans hlogb

/-- Strict gap away from the selected branch. -/
lemma triW_gap_of_strictPhi {I J : ℝ → ℝ} {cLo cHi cb U : ℝ}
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
    {d : ℝ} (hd : 0 < d) :
    ∃ g : ℝ, 0 < g ∧ ∀ x : ℝ, 0 < x →
      d ≤ |x - branchX (I cb)| →
      triW U (branchX (I cLo)) (branchX (I cHi)) (W I J cLo cHi) x ≤
        branchPeak (I cb) (J cb) - g := by
  let P := branchPeak (I cb) (J cb)
  let X := branchX (I cb)
  let b := branchX (I cHi)
  have hcHi : cHi ∈ Set.Icc cLo cHi := ⟨hle, le_rfl⟩
  have hcb : cb ∈ Set.Icc cLo cHi := ⟨hcbLo.le, hcbHi⟩
  have hIcb : 0 < I cb := hIpos cb hcb
  have hIhi : 0 < I cHi := hIpos cHi hcHi
  have hb : 0 < b := branchX_pos hIhi
  have hPhi : ∀ c ∈ Set.Icc cLo cHi,
      J c / Real.sqrt (I c) ≤ J cb / Real.sqrt (I cb) := by
    intro c hc
    by_cases h : c = cb
    · subst c; exact le_rfl
    · exact (hstrictPhi c hc h).le
  obtain ⟨gM, hgM, hgapM⟩ := W_gap_of_strictPhi hle hIcont hIstrict hJcont
    hJanti hPanti hIeqJ_hi hIpos hJpos hcb hstrictPhi hd
  have hx0b : branchX (I cLo) < branchX (I cHi) :=
    branchX_strictAnti (hIpos cHi hcHi)
      (hIstrict ⟨le_rfl, hle⟩ hcHi (hcbLo.trans_le hcbHi))
  let g0 := P - U * branchX (I cLo) / 2
  have hg0 : 0 < g0 := by dsimp [g0, P]; linarith
  by_cases hcb0 : cb = cHi
  · subst cb
    let gL := Real.log 2 / b - Real.log 2 / (b + d)
    have hgL : 0 < gL := by
      apply sub_pos.mpr
      apply div_lt_div_of_pos_left (Real.log_pos (by norm_num)) hb (by linarith)
    let g := min g0 (min gM gL)
    have hg : 0 < g := lt_min hg0 (lt_min hgM hgL)
    refine ⟨g, hg, ?_⟩
    intro x hx hdist
    have hlogP : Real.log 2 / b = P := by
      dsimp [b, P]
      exact log_two_div_branchX_eq_branchPeak hIhi hIeqJ_hi.symm
    by_cases hx0 : x < branchX (I cLo)
    · rw [triW_of_lt hx0]
      have hmul := mul_lt_mul_of_pos_left hx0 hU
      have hmin : g ≤ g0 := min_le_left _ _
      dsimp [g0, P] at hmin ⊢
      linarith
    · by_cases hxb : x < b
      · rw [triW_of_mid (le_of_not_gt hx0) hxb]
        have hmg : g ≤ gM := by
          dsimp [g]
          exact (min_le_right _ _).trans (min_le_left _ _)
        have hw := hgapM x hx hdist
        linarith
      · rw [triW_of_ge hx0b (le_of_not_gt hxb)]
        have hxge : b + d ≤ x := by
          have hxb' : b ≤ x := le_of_not_gt hxb
          have habs : |x - b| = x - b := abs_of_nonneg (by linarith)
          rw [habs] at hdist
          linarith
        have hdiv : Real.log 2 / x ≤ Real.log 2 / (b + d) := by
          apply div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le
            (by positivity) hxge
        have hmin : g ≤ gL := (min_le_right _ _).trans (min_le_right _ _)
        change Real.log 2 / x ≤ P - g
        dsimp [g] at hmin
        rw [← hlogP]
        linarith
  · have hcbne : cHi ≠ cb := Ne.symm hcb0
    have hpeaklt : branchPeak (I cHi) (J cHi) < P := by
      have hlt := hstrictPhi cHi hcHi hcbne
      dsimp only [P]
      rw [branchPeak_eq_const_mul_phi hIhi, branchPeak_eq_const_mul_phi hIcb]
      exact mul_lt_mul_of_pos_left hlt (Real.sqrt_pos.mpr (by positivity))
    have hloglt : Real.log 2 / b < P := by
      rw [log_two_div_branchX_eq_branchPeak hIhi hIeqJ_hi.symm]
      exact hpeaklt
    let gL := P - Real.log 2 / b
    have hgL : 0 < gL := by dsimp [gL]; linarith
    let g := min g0 (min gM gL)
    have hg : 0 < g := lt_min hg0 (lt_min hgM hgL)
    refine ⟨g, hg, ?_⟩
    intro x hx hdist
    by_cases hx0 : x < branchX (I cLo)
    · rw [triW_of_lt hx0]
      have hmul := mul_lt_mul_of_pos_left hx0 hU
      have hmin : g ≤ g0 := min_le_left _ _
      dsimp [g0, P] at hmin ⊢
      linarith
    · by_cases hxb : x < b
      · rw [triW_of_mid (le_of_not_gt hx0) hxb]
        have hmg : g ≤ gM := by
          dsimp [g]
          exact (min_le_right _ _).trans (min_le_left _ _)
        have hw := hgapM x hx hdist
        linarith
      · rw [triW_of_ge hx0b (le_of_not_gt hxb)]
        have hxb' : b ≤ x := le_of_not_gt hxb
        have hdiv : Real.log 2 / x ≤ Real.log 2 / b := by
          apply div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le hb hxb'
        have hmin : g ≤ gL := (min_le_right _ _).trans (min_le_right _ _)
        change Real.log 2 / x ≤ P - g
        dsimp [g] at hmin
        linarith

/-- Local agreement with the selected tent. -/
lemma triW_localAgree {I J : ℝ → ℝ} {cLo cHi cb U η : ℝ}
    (hle : cLo ≤ cHi) (hcbLo : cLo < cb) (hcbHi : cb ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hIstrict : StrictAntiOn I (Set.Icc cLo cHi))
    (hJanti : AntitoneOn J (Set.Icc cLo cHi))
    (hPanti : AntitoneOn (fun z => I z - J z) (Set.Icc cLo cHi))
    (hIeqJ_hi : I cHi = J cHi)
    (hIpos : ∀ c ∈ Set.Icc cLo cHi, 0 < I c)
    (hJpos : ∀ c ∈ Set.Icc cLo cHi, 0 < J c)
    (hPhi : ∀ c ∈ Set.Icc cLo cHi,
      J c / Real.sqrt (I c) ≤ J cb / Real.sqrt (I cb))
    (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x →
      |x - branchX (I cb)| < d →
      triW U (branchX (I cLo)) (branchX (I cHi)) (W I J cLo cHi) x ≤
        branchE (I cb) (J cb) x + η := by
  have hcb : cb ∈ Set.Icc cLo cHi := ⟨hcbLo.le, hcbHi⟩
  obtain ⟨dM, hdM, hlocal⟩ := W_localAgree hle hIcont hIstrict hJanti hPanti
    hIeqJ_hi hIpos hJpos hcb hPhi hη
  by_cases hcb0 : cb = cHi
  · subst cb
    let d := min dM (branchX (I cHi) - branchX (I cLo))
    have hx0b : branchX (I cLo) < branchX (I cHi) := by
      apply branchX_strictAnti (hIpos cHi ⟨hle, le_rfl⟩)
      exact hIstrict ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hcbLo
    have hd : 0 < d := lt_min hdM (by linarith)
    refine ⟨d, hd, ?_⟩
    intro x hx hdist
    have hx0 : branchX (I cLo) < x := by
      have hlt : branchX (I cHi) - x < branchX (I cHi) - branchX (I cLo) := by
        have h1 := (abs_lt.mp hdist).1
        have h2 : branchX (I cHi) - x ≤ |x - branchX (I cHi)| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        have h3 : branchX (I cHi) - x < d := lt_of_le_of_lt h2 hdist
        exact h3.trans_le (min_le_right _ _)
      linarith
    by_cases hxb : x < branchX (I cHi)
    · rw [triW_of_mid hx0.le hxb]
      exact hlocal x hx (hdist.trans_le (min_le_left _ _))
    · rw [triW_of_ge hx0b (le_of_not_gt hxb)]
      rw [← hIeqJ_hi, branchE_I_self_of_branchX_le (hIpos cHi ⟨hle, le_rfl⟩) hx (le_of_not_gt hxb)]
      linarith
  · have hcbne : cb < cHi := lt_of_le_of_ne hcbHi hcb0
    let d := min dM (min (branchX (I cb) - branchX (I cLo))
      (branchX (I cHi) - branchX (I cb)))
    have hx0 : 0 < branchX (I cb) - branchX (I cLo) := by
      apply sub_pos.mpr
      apply branchX_strictAnti (hIpos cb hcb)
      exact hIstrict ⟨le_rfl, hle⟩ hcb hcbLo
    have hbX : 0 < branchX (I cHi) - branchX (I cb) := by
      apply sub_pos.mpr
      apply branchX_strictAnti (hIpos cHi ⟨hle, le_rfl⟩)
      exact hIstrict hcb ⟨hle, le_rfl⟩ hcbne
    have hd : 0 < d := lt_min hdM (lt_min hx0 hbX)
    refine ⟨d, hd, ?_⟩
    intro x hx hdist
    have hxlo : branchX (I cLo) < x := by
      have h1 := (abs_lt.mp hdist).1
      have h2 : branchX (I cb) - x ≤ |x - branchX (I cb)| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      have h3 : branchX (I cb) - x < d := lt_of_le_of_lt h2 hdist
      have h4 := h3.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hxhi : x < branchX (I cHi) := by
      have h1 := (abs_lt.mp hdist).2
      have h2 : x - branchX (I cb) ≤ |x - branchX (I cb)| := le_abs_self _
      have h3 : x - branchX (I cb) < d := lt_of_le_of_lt h2 hdist
      have h4 := h3.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    rw [triW_of_mid hxlo.le hxhi]
    exact hlocal x hx (hdist.trans_le (min_le_left _ _))

end CD005ScalarEnvelope
