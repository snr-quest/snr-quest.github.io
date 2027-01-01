import ConcreteMiddle
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope
open CD005Concrete

namespace CD005Concrete

/-! ### Value of the maximal envelope in the strict middle region -/

/-- On the strict middle range `x ∈ [branchX (I cLo), branchX (I cHi)]`, when
`I cHi > J cHi`, the maximal envelope `W` equals the balanced branch value
`J(c*) * x / 2` at the unique `c* ∈ [cLo,cHi]` with `I c* = rhoOfX x`. -/
lemma W_eq_branchPeak_middle {I J : ℝ → ℝ} {cLo cHi x : ℝ}
    (hle : cLo ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hIpos : ∀ c ∈ Set.Icc cLo cHi, 0 < I c)
    (hIhiJ : J cHi < I cHi)
    (hx : 0 < x)
    (hxLo : branchX (I cLo) ≤ x) (hxHi : x ≤ branchX (I cHi)) :
    W I J cLo cHi x =
      J (cOfRho I cLo cHi (rhoOfX x)) * x / 2 := by
  have hILo : 0 < I cLo := hIpos cLo ⟨le_rfl, hle⟩
  have hIHi : 0 < I cHi := hIpos cHi ⟨hle, le_rfl⟩
  have hrho_le : rhoOfX x ≤ I cLo :=
    rhoOfX_le_of_branchX_le hILo hx hxLo
  have hrho_ge : I cHi ≤ rhoOfX x :=
    rhoOfX_ge_of_le_branchX hIHi hx hxHi
  have hex : ∃ c ∈ Set.Icc cLo cHi, I c = rhoOfX x :=
    exists_I_eq_of_mem hle hIcont hrho_ge hrho_le
  let cstar := cOfRho I cLo cHi (rhoOfX x)
  have hcstar_mem : cstar ∈ Set.Icc cLo cHi := cOfRho_mem hex
  have hIcstar : I cstar = rhoOfX x := I_cOfRho hex
  have hnot1 : ¬ rhoOfX x ≤ J cHi := by
    intro hle'
    linarith [lt_of_lt_of_le hIhiJ hrho_ge]
  have h2 : rhoOfX x ≤ I cLo := hrho_le
  unfold W mstar
  simp only [hnot1, h2, ↓reduceIte]
  ring

/-- The same envelope value equals the branch envelope at the balanced
condenser. -/
lemma W_eq_branchE_middle {I J : ℝ → ℝ} {cLo cHi x : ℝ}
    (hle : cLo ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hIpos : ∀ c ∈ Set.Icc cLo cHi, 0 < I c)
    (hIhiJ : J cHi < I cHi)
    (hx : 0 < x)
    (hxLo : branchX (I cLo) ≤ x) (hxHi : x ≤ branchX (I cHi)) :
    W I J cLo cHi x =
      branchE (I (cOfRho I cLo cHi (rhoOfX x)))
        (J (cOfRho I cLo cHi (rhoOfX x))) x := by
  have hex : ∃ c ∈ Set.Icc cLo cHi, I c = rhoOfX x :=
    exists_I_eq_of_mem hle hIcont
      (rhoOfX_ge_of_le_branchX (hIpos cHi ⟨hle, le_rfl⟩) hx hxHi)
      (rhoOfX_le_of_branchX_le (hIpos cLo ⟨le_rfl, hle⟩) hx hxLo)
  have hIc : I (cOfRho I cLo cHi (rhoOfX x)) = rhoOfX x := I_cOfRho hex
  rw [W_eq_branchPeak_middle hle hIcont hIpos hIhiJ hx hxLo hxHi]
  exact (branchE_eq_J_mul_half_of_balanced hx hIc).symm

/-! ### A three-piece weak lower envelope with an interior right condenser -/

/-- Piecewise weak rate for the concrete window with an arbitrary interior
condenser `cHi`: the pole rate below `branchX (Is cLo)`, the maximal middle
envelope on `[cLo,cHi]`, and the quantization rate above `branchX (Is cHi)`. -/
noncomputable def weakB (s cLo cHi x : ℝ) : ℝ :=
  if x ≤ branchX (CD005Scalar.Is cLo s) then
    CD005Scalar.Js (CD005Scalar.Abar s) s * x / 2
  else if x ≤ branchX (CD005Scalar.Is cHi s) then
    W (fun c => CD005Scalar.Is c s) (fun c => CD005Scalar.Js c s) cLo cHi x
  else Real.log 2 / x

/-- Unconditional (eventually in the budget) lower bound with the three-piece
weak rate `weakB`, valid for every allowed plan. -/
theorem exists_budget_log_analyticE_ge_weakB
    {s cLo cHi η : ℝ} (hsW : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi)
    (hcLo : CD005Scalar.Abar s < cLo) (hcHi : cLo ≤ cHi)
    (hcHi0 : cHi < CD005Scalar.c0Fun s)
    (hη : 0 < η) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C → ∀ p : Plan, allowed C p →
      -Real.sqrt (C : ℝ) * weakB s cLo cHi (x C p) -
          η * Real.sqrt (C : ℝ) ≤ Real.log (analyticE s p.n p.bits) := by
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [CD005Scalar.sLo]) hsW.1
  have hs8 : s < 1 / 8 := by
    have h := hsW.2
    norm_num [CD005Scalar.sHi] at h
    linarith
  have hAc0 : CD005Scalar.Abar s < CD005Scalar.c0Fun s :=
    (CD005Scalar.c0Fun_spec hsW).1
  have hc0neg : CD005Scalar.c0Fun s < -1 := (CD005Scalar.c0Fun_spec hsW).2.1
  have hPc0 : CD005Scalar.Pval (CD005Scalar.c0Fun s) s = 0 :=
    (CD005Scalar.c0Fun_spec hsW).2.2
  set a : ℝ := CD005Scalar.Abar s with ha
  set c0 : ℝ := CD005Scalar.c0Fun s with hc0
  have hle_a_cHi : a ≤ cHi := hcLo.le.trans hcHi
  have hle_cHi_c0 : cHi ≤ c0 := hcHi0.le
  have hsubK : Set.Icc cLo cHi ⊆ Set.Icc a c0 := by
    intro c hc
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hIcont0 := CD005Scalar.continuousOn_Is_Icc_Abar_c0 hsW
  have hJcont0 := CD005Scalar.continuousOn_Js_Icc_Abar_c0 hsW
  have hPstrict := CD005Scalar.Pval_strictAnti_Icc_Abar_c0 hsW
  have hIpos0 := CD005Scalar.Is_pos_Icc_Abar_c0 hsW
  have hJpos0 := CD005Scalar.Js_pos_Icc_Abar_c0 hsW
  have hIstrict := CD005Scalar.Is_strictAnti_Icc_Abar_c0 hsW
  have hJstrict := CD005Scalar.Js_strictAnti_Icc_Abar_c0 hsW
  have hIcontK : ContinuousOn (fun c => CD005Scalar.Is c s) (Set.Icc cLo cHi) :=
    hIcont0.mono hsubK
  have hJcontK : ContinuousOn (fun c => CD005Scalar.Js c s) (Set.Icc cLo cHi) :=
    hJcont0.mono hsubK
  -- positivity of the growth gap on `[cLo,cHi]`
  have hPposK : ∀ c ∈ Set.Icc cLo cHi,
      0 < CD005Scalar.Is c s - CD005Scalar.Js c s := by
    intro c hc
    have hcmem : c ∈ Set.Icc a c0 := hsubK hc
    have hlt : c < c0 := lt_of_le_of_lt hc.2 hcHi0
    have h := hPstrict hcmem ⟨hle_a_cHi.trans hle_cHi_c0, le_rfl⟩ hlt
    have hP0 : CD005Scalar.Is c0 s - CD005Scalar.Js c0 s = 0 := by
      simpa [CD005Scalar.Pval] using hPc0
    change CD005Scalar.Is c0 s - CD005Scalar.Js c0 s <
      CD005Scalar.Is c s - CD005Scalar.Js c s at h
    rw [hP0] at h
    exact h
  -- small-`x` bound
  have hIlos_pos : 0 < CD005Scalar.Is cLo s := by
    have hmem : cLo ∈ Set.Icc a c0 := ⟨hcLo.le, hcHi.trans hcHi0.le⟩
    exact hIpos0 cLo hmem
  have hJlos_pos : 0 < CD005Scalar.Js a s := by
    exact hJpos0 a ⟨le_rfl, hAc0.le⟩
  have hL_eq : CD005Scalar.Js a s =
      Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) := by
    simpa [a, ha] using CD005Concrete.Js_Abar_eq_log_one_div_poleRz hsW
  have hsmall : ∃ Cs : ℕ, 0 < Cs ∧ ∀ C : ℕ, Cs ≤ C →
      ∀ p : Plan, allowed C p → x C p ≤ branchX (CD005Scalar.Is cLo s) →
      -Real.sqrt (C : ℝ) *
          (CD005Scalar.Js (CD005Scalar.Abar s) s * x C p / 2) -
        η * Real.sqrt (C : ℝ) ≤ Real.log (analyticE s p.n p.bits) := by
    obtain ⟨C0s, hC0s, hbnd⟩ :=
      small_x_log_analyticE_ge_window (s := s) (I := CD005Scalar.Is cLo s)
        (J := CD005Scalar.Js (CD005Scalar.Abar s) s)
        hsW hIlos_pos hJlos_pos hL_eq.ge hη
    refine ⟨C0s, hC0s, ?_⟩
    intro C hC p hp hx
    have hCposNat : 0 < C := hC0s.trans_le hC
    have hxpos : 0 < x C p := CD005Gap.x_pos hCposNat p
    have h := hbnd C hC p hp hx
    have hbr : branchE (CD005Scalar.Is cLo s)
        (CD005Scalar.Js (CD005Scalar.Abar s) s) (x C p) =
        CD005Scalar.Js (CD005Scalar.Abar s) s * x C p / 2 :=
      branchE_eq_J_mul_half_of_le_branchX hIlos_pos hxpos hx
    rwa [hbr] at h
  obtain ⟨Cs, hCs, hsmall⟩ := hsmall
  -- middle bound via the compact window dichotomy on `[cLo,cHi]`
  have hη2 : 0 < η / 2 := by linarith
  have hdomK : ∀ c ∈ Set.Icc cLo cHi,
      CD005Envelope.A s < c ∧ c < -1 := by
    intro c hc
    have hA : CD005Envelope.A s = a := (CD005Concrete.Abar_eq_A s).symm
    constructor
    · rw [hA]; linarith [hc.1, hcLo]
    · linarith [hc.2, hcHi0, hc0neg]
  have hPposK' : ∀ c ∈ Set.Icc cLo cHi,
      0 < CD005Condenser.Iint (CD005Envelope.A s) c -
        CD005Condenser.Jint (CD005Envelope.A s) (CD005Envelope.R s) c := by
    intro c hc
    rw [CD005Concrete.Iint_eq_Is, CD005Concrete.Jint_eq_Js]
    exact hPposK c hc
  have hIK : ContinuousOn (fun c => CD005Condenser.Iint (CD005Envelope.A s) c)
      (Set.Icc cLo cHi) :=
    hIcontK.congr (fun c _ => CD005Concrete.Iint_eq_Is)
  have hJK : ContinuousOn
      (fun c => CD005Condenser.Jint (CD005Envelope.A s) (CD005Envelope.R s) c)
      (Set.Icc cLo cHi) :=
    hJcontK.congr (fun c _ => CD005Concrete.Jint_eq_Js)
  have hXmax_pos : 0 < branchX (CD005Scalar.Is cHi s) := by
    have hmem : cHi ∈ Set.Icc a c0 := ⟨hcLo.le.trans hcHi, hcHi0.le⟩
    exact branchX_pos (hIpos0 cHi hmem)
  obtain ⟨δ, hδ, hδX, N0, Cm, hCm, hbound⟩ :=
    CD005Envelope.exists_delta_analyticE_log_lower_uniform_on_compact_window
      (s := s) (Xmax := branchX (CD005Scalar.Is cHi s)) (η := η / 2)
      (K := Set.Icc cLo cHi) hsW isCompact_Icc hdomK hPposK' hIK hJK hη2 hXmax_pos
  let Q : ℕ → ℕ → Prop := fun n B =>
    ∀ C : ℕ, Cm ≤ C → allowed C (Plan.mk n B) →
      x C (Plan.mk n B) ≤ branchX (CD005Scalar.Is cHi s) →
      ∀ c ∈ Set.Icc cLo cHi,
        -Real.sqrt (C : ℝ) *
            maxRate (CD005Scalar.Js c s)
              (CD005Scalar.Is c s - CD005Scalar.Js c s)
              (x C (Plan.mk n B)) -
          (η / 2) * Real.sqrt (C : ℝ) ≤ Real.log (analyticE s n B)
  have hQev : ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → Q n B := by
    apply Filter.eventually_atTop.2
    refine ⟨N0, ?_⟩
    intro n hn B hB C hC hal hx c hc
    have h := hbound n hn B hB C hC hal hx c hc
    simpa only [CD005Concrete.Iint_eq_Is, CD005Concrete.Jint_eq_Js] using h
  have hxLo_pos : 0 < branchX (CD005Scalar.Is cLo s) := branchX_pos hIlos_pos
  obtain ⟨Cd, hCd, hQ⟩ :=
    CD005NearUniformity.eventuallyDegree_to_budget (Q := Q)
      (x₀ := branchX (CD005Scalar.Is cLo s)) hxLo_pos hQev
  -- quantization bound
  obtain ⟨Cq, hCq, hquant⟩ :=
    CD005Envelope.exists_budget_log_analyticE_ge_quant hs0 hs8 hη
  refine ⟨Cs + Cm + Cd + Cq + 1, by omega, ?_⟩
  intro C hC p hp
  have hC1 : Cs ≤ C := by omega
  have hC2 : Cm ≤ C := by omega
  have hC3 : Cd ≤ C := by omega
  have hC4 : Cq ≤ C := by omega
  have hCposNat : 0 < C := lt_of_lt_of_le (by omega : 0 < Cs) hC1
  cases p with
  | mk n B =>
    have hxpos : 0 < x C (Plan.mk n B) := CD005Gap.x_pos hCposNat (Plan.mk n B)
    unfold weakB
    by_cases hxleLo : x C (Plan.mk n B) ≤ branchX (CD005Scalar.Is cLo s)
    · simp only [hxleLo, ↓reduceIte]
      exact hsmall C hC1 (Plan.mk n B) hp hxleLo
    · simp only [hxleLo, ↓reduceIte]
      have hxgeLo : branchX (CD005Scalar.Is cLo s) ≤ x C (Plan.mk n B) :=
        (not_le.mp hxleLo).le
      by_cases hxleHi : x C (Plan.mk n B) ≤ branchX (CD005Scalar.Is cHi s)
      · simp only [hxleHi, ↓reduceIte]
        -- choose the balanced condenser
        have hIpos_lo : 0 < CD005Scalar.Is cLo s := hIlos_pos
        have hIpos_hi : 0 < CD005Scalar.Is cHi s := by
          have hmem : cHi ∈ Set.Icc a c0 := ⟨hcLo.le.trans hcHi, hcHi0.le⟩
          exact hIpos0 cHi hmem
        have hrho_le : rhoOfX (x C (Plan.mk n B)) ≤ CD005Scalar.Is cLo s :=
          rhoOfX_le_of_branchX_le hIpos_lo hxpos hxgeLo
        have hrho_ge : CD005Scalar.Is cHi s ≤ rhoOfX (x C (Plan.mk n B)) :=
          rhoOfX_ge_of_le_branchX hIpos_hi hxpos hxleHi
        have hex : ∃ c ∈ Set.Icc cLo cHi,
            CD005Scalar.Is c s = rhoOfX (x C (Plan.mk n B)) :=
          exists_I_eq_of_mem hcHi hIcontK hrho_ge hrho_le
        let cb : ℝ := cOfRho (fun c => CD005Scalar.Is c s) cLo cHi
          (rhoOfX (x C (Plan.mk n B)))
        have hcb_mem : cb ∈ Set.Icc cLo cHi := by
          simpa [cb] using cOfRho_mem hex
        have hcb_I : CD005Scalar.Is cb s = rhoOfX (x C (Plan.mk n B)) := by
          simpa [cb] using I_cOfRho hex
        have hQp : Q n B := hQ C hC3 (Plan.mk n B) hp hxgeLo
        have hbnd := hQp C hC2 hp hxleHi cb hcb_mem
        have hmr : maxRate (CD005Scalar.Js cb s)
            (CD005Scalar.Is cb s - CD005Scalar.Js cb s) (x C (Plan.mk n B)) =
            CD005Scalar.Js cb s * x C (Plan.mk n B) / 2 :=
          maxRate_eq_J_mul_half_of_balanced hxpos hcb_I
        rw [hmr] at hbnd
        have hWeq : W (fun c => CD005Scalar.Is c s)
            (fun c => CD005Scalar.Js c s) cLo cHi (x C (Plan.mk n B)) =
            CD005Scalar.Js cb s * x C (Plan.mk n B) / 2 := by
          have hIposK : ∀ c ∈ Set.Icc cLo cHi, 0 < (fun c => CD005Scalar.Is c s) c := by
            intro c hc; exact hIpos0 c (hsubK hc)
          have hIhiJ : (fun c => CD005Scalar.Js c s) cHi <
              (fun c => CD005Scalar.Is c s) cHi := by
            have hpos := hPposK cHi ⟨hcHi, le_rfl⟩
            show CD005Scalar.Js cHi s < CD005Scalar.Is cHi s
            linarith
          have hIcontK' : ContinuousOn (fun c => CD005Scalar.Is c s) (Set.Icc cLo cHi) :=
            hIcontK
          exact W_eq_branchPeak_middle (I := fun c => CD005Scalar.Is c s)
            (J := fun c => CD005Scalar.Js c s) (cLo := cLo) (cHi := cHi)
            (x := x C (Plan.mk n B)) hcHi hIcontK' hIposK hIhiJ hxpos hxgeLo hxleHi
        rw [hWeq]
        have hstep : (η / 2) * Real.sqrt (C : ℝ) ≤ η * Real.sqrt (C : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        linarith
      · simp only [hxleHi, ↓reduceIte]
        have hxgeHi : branchX (CD005Scalar.Is cHi s) ≤ x C (Plan.mk n B) :=
          (not_le.mp hxleHi).le
        exact hquant C hC4 (Plan.mk n B) hp

end CD005Concrete

#print axioms CD005Concrete.W_eq_branchPeak_middle
#print axioms CD005Concrete.exists_budget_log_analyticE_ge_weakB
