import ConcreteWindowFacts
set_option linter.all false

set_option maxHeartbeats 800000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope

namespace CD005Concrete

/-! ### Elementary `maxRate` / envelope identities -/

lemma maxRate_eq_J_mul_half_of_balanced {I J x : ℝ} (hx : 0 < x)
    (hI : I = rhoOfX x) :
    maxRate J (I - J) x = J * x / 2 := by
  unfold maxRate
  have hrho : rhoOfX x = 2 * Real.log 2 / x ^ 2 := rfl
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hterm : Real.log 2 / x - (I - J) * x / 2 = J * x / 2 := by
    rw [hI, hrho]
    field_simp [hx.ne']
    ring
  rw [hterm, max_self]

lemma branchE_eq_J_mul_half_of_balanced {I J x : ℝ} (hx : 0 < x)
    (hI : I = rhoOfX x) :
    branchE I J x = J * x / 2 := by
  rw [branchE_eq_half_mul_min hx]
  have hrho : rhoOfX x = 2 * Real.log 2 / x ^ 2 := rfl
  have hmin : min J (2 * Real.log 2 / x ^ 2 - (I - J)) = J := by
    rw [hI, hrho]
    ring_nf
    simp
  rw [hmin]
  ring

lemma rhoOfX_ge_of_le_branchX {I x : ℝ} (hI : 0 < I) (hx : 0 < x)
    (hle : x ≤ branchX I) : I ≤ rhoOfX x := by
  have hXpos := branchX_pos hI
  have hsq : x ^ 2 ≤ (branchX I) ^ 2 := by nlinarith
  have hXsq := branchX_sq hI
  rw [hXsq] at hsq
  have hmul : I * x ^ 2 ≤ 2 * Real.log 2 := by
    have hle' : I * (2 * Real.log 2 / I) ≥ I * x ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hI.le
    have hcancel : I * (2 * Real.log 2 / I) = 2 * Real.log 2 := by
      field_simp [hI.ne']
    linarith
  unfold rhoOfX
  rw [le_div_iff₀ (by positivity : 0 < x ^ 2)]
  exact hmul

lemma rhoOfX_le_of_branchX_le {I x : ℝ} (hI : 0 < I) (hx : 0 < x)
    (hle : branchX I ≤ x) : rhoOfX x ≤ I := by
  have hXpos := branchX_pos hI
  have hsq : (branchX I) ^ 2 ≤ x ^ 2 := by nlinarith
  have hXsq := branchX_sq hI
  rw [hXsq] at hsq
  have hmul : 2 * Real.log 2 ≤ I * x ^ 2 := by
    have hle' : I * (2 * Real.log 2 / I) ≤ I * x ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hI.le
    have hcancel : I * (2 * Real.log 2 / I) = 2 * Real.log 2 := by
      field_simp [hI.ne']
    linarith
  unfold rhoOfX
  rw [div_le_iff₀ (by positivity : 0 < x ^ 2)]
  nlinarith

lemma maxRate_eq_J_mul_half_of_branchX_le {I J x : ℝ} (hI : 0 < I) (hx : 0 < x)
    (hle : branchX I ≤ x) :
    maxRate J (I - J) x = J * x / 2 := by
  have hXpos := branchX_pos hI
  have hsq : (branchX I) ^ 2 ≤ x ^ 2 := by nlinarith
  have hXsq := branchX_sq hI
  have hmul : I * x ^ 2 ≥ 2 * Real.log 2 := by
    rw [hXsq] at hsq
    have hle' : I * (2 * Real.log 2 / I) ≤ I * x ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hI.le
    have hcancel : I * (2 * Real.log 2 / I) = 2 * Real.log 2 := by
      field_simp [hI.ne']
    nlinarith
  unfold maxRate
  have hterm : Real.log 2 / x - (I - J) * x / 2 ≤ J * x / 2 := by
    have hsub : J * x / 2 - (Real.log 2 / x - (I - J) * x / 2) =
        (I * x ^ 2 - 2 * Real.log 2) / (2 * x) := by
      field_simp [hx.ne']
      ring
    have hnonneg : 0 ≤ (I * x ^ 2 - 2 * Real.log 2) / (2 * x) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  rw [max_eq_left hterm]

lemma W_eq_of_balanced {I J : ℝ → ℝ} {cLo cHi c x : ℝ}
    (hle : cLo ≤ cHi) (hIstrict : StrictAntiOn I (Set.Icc cLo cHi))
    (hJanti : AntitoneOn J (Set.Icc cLo cHi))
    (_hIeqJ_hi : I cHi = J cHi) (hc : c ∈ Set.Icc cLo cHi)
    (hρ : I c = rhoOfX x) (hP : 0 < I c - J c) (hx : 0 < x) :
    W I J cLo cHi x = branchE (I c) (J c) x := by
  have hcHi : cHi ∈ Set.Icc cLo cHi := ⟨hle, le_rfl⟩
  have hcLo : cLo ∈ Set.Icc cLo cHi := ⟨le_rfl, hle⟩
  have hJle : J cHi ≤ J c := hJanti hc hcHi hc.2
  have hnot1 : ¬ rhoOfX x ≤ J cHi := by
    rw [← hρ]
    linarith
  have hIle : I c ≤ I cLo := by
    rcases eq_or_lt_of_le hc.1 with heq | hlt
    · rw [heq]
    · exact (hIstrict hcLo hc hlt).le
  have h2 : rhoOfX x ≤ I cLo := by rwa [← hρ]
  have hex : ∃ d ∈ Set.Icc cLo cHi, I d = rhoOfX x := ⟨c, hc, hρ⟩
  have hcd : cOfRho I cLo cHi (rhoOfX x) = c := by
    apply eq_of_I_eq hIstrict (cOfRho_mem hex) hc
    rw [I_cOfRho hex, hρ]
  unfold W mstar
  simp only [hnot1, h2, ↓reduceIte]
  have hcd' : J (cOfRho I cLo cHi (rhoOfX x)) = J c := by rw [hcd]
  rw [hcd']
  rw [branchE_eq_J_mul_half_of_balanced hx hρ]
  ring

/-! ### The concrete weak lower bound on the scalar window -/

/-- The concrete piecewise weak rate proved for every fixed `s` in the window:
the small-`x` pole rate, then the maximal balanced envelope up to the balance
point of `Abar s + 1/2`, then the fixed-condenser `maxRate` up to the
zero-growth endpoint `branchX (Is (c0Fun s) s)`, then quantization. -/
noncomputable def concreteWeakRate (s cHi x : ℝ) : ℝ :=
  if x ≤ branchX (CD005Scalar.Is (CD005Scalar.Abar s + 1 / 100) s) then
    CD005Scalar.Js (CD005Scalar.Abar s) s * x / 2
  else if x ≤ branchX (CD005Scalar.Is cHi s) then
    W (fun c => CD005Scalar.Is c s) (fun c => CD005Scalar.Js c s)
      (CD005Scalar.Abar s) (CD005Scalar.c0Fun s) x
  else if x ≤ branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s) then
    maxRate (CD005Scalar.Js cHi s) (CD005Scalar.Is cHi s - CD005Scalar.Js cHi s) x
  else Real.log 2 / x

theorem exists_budget_log_analyticE_ge_weak_concrete
    {s : ℝ} (hs : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi)
    {cHi : ℝ} (hcLo_lt_cHi' : CD005Scalar.Abar s + 1 / 100 < cHi)
    (hcHi_lt_c0' : cHi < CD005Scalar.c0Fun s)
    {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∀ p : Plan, allowed C p →
        -Real.sqrt (C : ℝ) * concreteWeakRate s cHi (x C p) -
          η * Real.sqrt (C : ℝ) ≤ Real.log (analyticE s p.n p.bits) := by
  classical
  have hsW : s ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi := (mem_window_iff).1 hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [CD005Envelope.sLo]) hsW.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [CD005Envelope.sHi] using hsW.2) (by norm_num)
  set a : ℝ := CD005Scalar.Abar s with ha
  set c0 : ℝ := CD005Scalar.c0Fun s with hc0
  set cLo : ℝ := a + 1 / 100 with hcLo
  set L : ℝ := CD005Scalar.Js a s with hL
  set xLo : ℝ := branchX (CD005Scalar.Is cLo s) with hxLo
  set b : ℝ := branchX (CD005Scalar.Is c0 s) with hb
  have hAc0 : a < c0 := (CD005Scalar.c0Fun_spec hs).1
  have hc0neg : c0 < -1 := (CD005Scalar.c0Fun_spec hs).2.1
  have hPc0 : CD005Scalar.Pval c0 s = 0 := (CD005Scalar.c0Fun_spec hs).2.2
  have hAwin := CD005Scalar.Abar_window_coarse hs
  have hcLo_lt_cHi : cLo < cHi := by
    rw [hcLo, ha]
    exact hcLo_lt_cHi'
  have hcHi_lt_c0 : cHi < c0 := by
    rw [hc0]; exact hcHi_lt_c0'
  have hcLo_lt_c0 : cLo < c0 := hcLo_lt_cHi.trans hcHi_lt_c0
  have hle_a_c0 : a ≤ c0 := hAc0.le
  have hle_cLo_cHi : cLo ≤ cHi := hcLo_lt_cHi.le
  have hsubLo : Set.Icc cLo cHi ⊆ Set.Icc a c0 := by
    intro c hc; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hIcont : ContinuousOn (fun c => CD005Scalar.Is c s) (Set.Icc a c0) :=
    CD005Scalar.continuousOn_Is_Icc_Abar_c0 hs
  have hJcont : ContinuousOn (fun c => CD005Scalar.Js c s) (Set.Icc a c0) :=
    CD005Scalar.continuousOn_Js_Icc_Abar_c0 hs
  have hIstrict : StrictAntiOn (fun c => CD005Scalar.Is c s) (Set.Icc a c0) :=
    CD005Scalar.Is_strictAnti_Icc_Abar_c0 hs
  have hJstrict : StrictAntiOn (fun c => CD005Scalar.Js c s) (Set.Icc a c0) :=
    CD005Scalar.Js_strictAnti_Icc_Abar_c0 hs
  have hPstrict : StrictAntiOn (fun c => CD005Scalar.Is c s - CD005Scalar.Js c s)
      (Set.Icc a c0) := by
    simpa only [CD005Scalar.Pval] using CD005Scalar.Pval_strictAnti_Icc_Abar_c0 hs
  have hJanti : AntitoneOn (fun c => CD005Scalar.Js c s) (Set.Icc a c0) := by
    intro c1 h1 c2 h2 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (hJstrict h1 h2 hlt).le
  have hPanti : AntitoneOn (fun c => CD005Scalar.Is c s - CD005Scalar.Js c s)
      (Set.Icc a c0) := by
    intro c1 h1 c2 h2 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (hPstrict h1 h2 hlt).le
  have hIeqJ_hi : CD005Scalar.Is c0 s = CD005Scalar.Js c0 s :=
    CD005Scalar.Is_c0Fun_eq_Js hs
  have hIpos : ∀ c ∈ Set.Icc a c0, 0 < CD005Scalar.Is c s :=
    CD005Scalar.Is_pos_Icc_Abar_c0 hs
  have hJpos : ∀ c ∈ Set.Icc a c0, 0 < CD005Scalar.Js c s :=
    CD005Scalar.Js_pos_Icc_Abar_c0 hs
  have hIpos_c0 : 0 < CD005Scalar.Is c0 s := hIpos c0 ⟨hle_a_c0, le_rfl⟩
  have hIpos_cLo : 0 < CD005Scalar.Is cLo s := hIpos cLo ⟨by linarith, hcLo_lt_c0.le⟩
  have hIpos_a : 0 < CD005Scalar.Is a s := hIpos a ⟨le_rfl, hle_a_c0⟩
  have hIpos_cHi : 0 < CD005Scalar.Is cHi s := hIpos cHi ⟨by linarith, hcHi_lt_c0.le⟩
  have hbpos : 0 < b := branchX_pos hIpos_c0
  have hxLopos : 0 < xLo := branchX_pos hIpos_cLo
  have hxLo_lt_b : xLo < b := by
    have hmemLo : cLo ∈ Set.Icc a c0 := ⟨by linarith, hcLo_lt_c0.le⟩
    have hmemHi : c0 ∈ Set.Icc a c0 := ⟨hle_a_c0, le_rfl⟩
    have h := branchX_strictAnti hIpos_c0 (hIstrict hmemLo hmemHi hcLo_lt_c0)
    simpa [hxLo, hb] using h
  have hmemHi_cHi : cHi ∈ Set.Icc a c0 := ⟨by linarith, hcHi_lt_c0.le⟩
  have hmemHi_c0 : c0 ∈ Set.Icc a c0 := ⟨hle_a_c0, le_rfl⟩
  have hxHi_lt_b : branchX (CD005Scalar.Is cHi s) < b := by
    have h := branchX_strictAnti hIpos_c0 (hIstrict hmemHi_cHi hmemHi_c0 hcHi_lt_c0)
    simpa [hb] using h
  have hLpos : 0 < L := hJpos a ⟨le_rfl, hle_a_c0⟩
  have hL_eq : L = Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) :=
    Js_Abar_eq_log_one_div_poleRz hs
  -- small-`x` bound
  have hsmall : ∃ Cs : ℕ, 0 < Cs ∧ ∀ C : ℕ, Cs ≤ C → ∀ p : Plan, allowed C p →
      x C p ≤ xLo →
      -Real.sqrt (C : ℝ) * (L * x C p / 2) - η * Real.sqrt (C : ℝ) ≤
        Real.log (analyticE s p.n p.bits) := by
    obtain ⟨C0s, hC0s, hbnd⟩ :=
      small_x_log_analyticE_ge_window (s := s) (I := CD005Scalar.Is cLo s) (J := L)
        hsW hIpos_cLo hLpos (le_of_eq hL_eq.symm) hη
    refine ⟨C0s, hC0s, ?_⟩
    intro C hC p hp hx
    have hCposNat : 0 < C := hC0s.trans_le hC
    have hxpos : 0 < x C p := CD005Gap.x_pos hCposNat p
    have h := hbnd C hC p hp (by simpa [hxLo] using hx)
    have hbr : branchE (CD005Scalar.Is cLo s) L (x C p) = L * x C p / 2 :=
      branchE_eq_J_mul_half_of_le_branchX hIpos_cLo hxpos (by simpa [hxLo] using hx)
    rwa [hbr] at h
  obtain ⟨Cs, hCs, hsmall⟩ := hsmall
  -- compact middle bound on `[cLo, cHi]`
  have hη2 : 0 < η / 2 := by linarith
  have hdomK : ∀ c ∈ Set.Icc cLo cHi, CD005Envelope.A s < c ∧ c < -1 := by
    intro c hc
    have hA : CD005Envelope.A s = a := (Abar_eq_A s).symm
    constructor
    · rw [hA]; linarith [hc.1, hcLo]
    · have : c ≤ cHi := hc.2
      linarith [this, hcHi_lt_c0, hc0neg]
  have hPposK : ∀ c ∈ Set.Icc cLo cHi,
      0 < CD005Condenser.Iint (CD005Envelope.A s) c -
        CD005Condenser.Jint (CD005Envelope.A s) (CD005Envelope.R s) c := by
    intro c hc
    rw [Iint_eq_Is, Jint_eq_Js]
    have hcmem : c ∈ Set.Icc a c0 := hsubLo hc
    have hlt : c < c0 := lt_of_le_of_lt hc.2 hcHi_lt_c0
    have hc0_eq : CD005Scalar.Is c0 s - CD005Scalar.Js c0 s = 0 := by
      simpa [CD005Scalar.Pval] using hPc0
    have h := hPstrict hcmem hmemHi_c0 hlt
    change CD005Scalar.Is c0 s - CD005Scalar.Js c0 s <
      CD005Scalar.Is c s - CD005Scalar.Js c s at h
    rw [hc0_eq] at h
    exact h
  have hIK : ContinuousOn (fun c => CD005Condenser.Iint (CD005Envelope.A s) c)
      (Set.Icc cLo cHi) :=
    (hIcont.mono hsubLo).congr (fun c _ => Iint_eq_Is)
  have hJK : ContinuousOn
      (fun c => CD005Condenser.Jint (CD005Envelope.A s) (CD005Envelope.R s) c)
      (Set.Icc cLo cHi) :=
    (hJcont.mono hsubLo).congr (fun c _ => Jint_eq_Js)
  obtain ⟨δ, hδ, hδX, N0, Cm, hCm, hbound⟩ :=
    CD005Envelope.exists_delta_analyticE_log_lower_uniform_on_compact_window
      (s := s) (Xmax := b) (η := η / 2) (K := Set.Icc cLo cHi)
      hsW isCompact_Icc hdomK hPposK hIK hJK hη2 hbpos
  let Q : ℕ → ℕ → Prop := fun n B =>
    ∀ C : ℕ, Cm ≤ C → allowed C (Plan.mk n B) → x C (Plan.mk n B) ≤ b →
      ∀ c ∈ Set.Icc cLo cHi,
        -Real.sqrt (C : ℝ) *
            maxRate (CD005Scalar.Js c s) (CD005Scalar.Is c s - CD005Scalar.Js c s)
              (x C (Plan.mk n B)) -
          (η / 2) * Real.sqrt (C : ℝ) ≤ Real.log (analyticE s n B)
  have hQev : ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → Q n B := by
    apply Filter.eventually_atTop.2
    refine ⟨N0, ?_⟩
    intro n hn B hB C hC hal hx c hc
    have h := hbound n hn B hB C hC hal hx c hc
    simpa only [Iint_eq_Is, Jint_eq_Js] using h
  obtain ⟨Cd, hCd, hQ⟩ :=
    CD005NearUniformity.eventuallyDegree_to_budget (Q := Q) (x₀ := xLo) hxLopos hQev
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
    unfold concreteWeakRate
    by_cases hxleLo : x C (Plan.mk n B) ≤ branchX (CD005Scalar.Is (CD005Scalar.Abar s + 1 / 100) s)
    · simp only [hxleLo, ↓reduceIte]
      exact hsmall C hC1 (Plan.mk n B) hp
        (by simpa only [xLo, hxLo, cLo, hcLo, a, ha] using hxleLo)
    · simp only [hxleLo, ↓reduceIte]
      have hxge : xLo ≤ x C (Plan.mk n B) := by
        have h : branchX (CD005Scalar.Is (CD005Scalar.Abar s + 1 / 100) s) ≤ x C (Plan.mk n B) :=
          (not_le.mp hxleLo).le
        simpa only [xLo, hxLo, cLo, hcLo, a, ha] using h
      by_cases hxleHi : x C (Plan.mk n B) ≤ branchX (CD005Scalar.Is cHi s)
      · simp only [hxleHi, ↓reduceIte]
        have hxleb : x C (Plan.mk n B) ≤ b := by
          have hle : branchX (CD005Scalar.Is cHi s) ≤
              branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s) := by
            have h := hxHi_lt_b.le
            simpa only [b, hb, c0, hc0] using h
          exact hxleHi.trans hle
        have hxleHi_cHi : x C (Plan.mk n B) ≤ branchX (CD005Scalar.Is cHi s) := hxleHi
        have hx_a : branchX (CD005Scalar.Is a s) ≤ x C (Plan.mk n B) := by
          have hmem_a : a ∈ Set.Icc a c0 := ⟨le_rfl, hle_a_c0⟩
          have hmem_Lo : cLo ∈ Set.Icc a c0 := ⟨by linarith, hcLo_lt_c0.le⟩
          have hlt := branchX_strictAnti hIpos_cLo (hIstrict hmem_a hmem_Lo (by linarith : a < cLo))
          have hle' : branchX (CD005Scalar.Is a s) ≤ xLo := le_of_lt (by simpa [hxLo] using hlt)
          exact hle'.trans hxge
        have hrho_le : rhoOfX (x C (Plan.mk n B)) ≤ CD005Scalar.Is a s :=
          rhoOfX_le_of_branchX_le hIpos_a hxpos hx_a
        have hrho_ge : CD005Scalar.Is c0 s ≤ rhoOfX (x C (Plan.mk n B)) :=
          rhoOfX_ge_of_le_branchX hIpos_c0 hxpos hxleb
        have hex := exists_I_eq_of_mem (I := fun c => CD005Scalar.Is c s)
          hle_a_c0 hIcont hrho_ge hrho_le
        let cb : ℝ := CD005ScalarEnvelope.cOfRho (fun c => CD005Scalar.Is c s)
          a c0 (rhoOfX (x C (Plan.mk n B)))
        have hcb_mem : cb ∈ Set.Icc a c0 := cOfRho_mem hex
        have hcb_I : CD005Scalar.Is cb s = rhoOfX (x C (Plan.mk n B)) := I_cOfRho hex
        have hxltb : x C (Plan.mk n B) < b := by
          have hle : branchX (CD005Scalar.Is cHi s) ≤ b := hxHi_lt_b.le
          exact lt_of_le_of_lt hxleHi_cHi hxHi_lt_b
        have hcb_lt_c0 : cb < c0 := by
          have hrhob : CD005Scalar.Is c0 s < rhoOfX (x C (Plan.mk n B)) := by
            have h := rhoOfX_ge_of_le_branchX hIpos_c0 hxpos hxltb.le
            rcases lt_or_eq_of_le h with hlt | heq
            · exact hlt
            · exfalso
              have hb2 : b ^ 2 = 2 * Real.log 2 / CD005Scalar.Is c0 s := by
                rw [hb]; exact branchX_sq hIpos_c0
              have hprod : CD005Scalar.Is c0 s * (x C (Plan.mk n B)) ^ 2 = 2 * Real.log 2 := by
                unfold rhoOfX at heq
                rw [eq_div_iff (pow_ne_zero 2 hxpos.ne')] at heq
                linarith [heq]
              have hxsq : (x C (Plan.mk n B)) ^ 2 = 2 * Real.log 2 / CD005Scalar.Is c0 s := by
                rw [eq_div_iff hIpos_c0.ne']
                linarith [hprod]
              have hxeq : (x C (Plan.mk n B)) ^ 2 = b ^ 2 := by rw [hxsq, hb2]
              nlinarith [hxeq, hxpos, hbpos, hxltb]
          have hIlt : CD005Scalar.Is c0 s < CD005Scalar.Is cb s := by rw [hcb_I]; exact hrhob
          rcases lt_trichotomy cb c0 with hlt | heq | hgt
          · exact hlt
          · exfalso; rw [heq] at hIlt; exact lt_irrefl _ hIlt
          · exfalso
            have hlt2 := hIstrict hmemHi_c0 hcb_mem hgt
            exact (lt_irrefl _ (lt_trans hIlt hlt2)).elim
        have hcb_ge_cLo : cLo ≤ cb := by
          have hrho_leLo : rhoOfX (x C (Plan.mk n B)) ≤ CD005Scalar.Is cLo s :=
            rhoOfX_le_of_branchX_le hIpos_cLo hxpos (by simpa [xLo] using hxge)
          rcases lt_trichotomy cb cLo with hlt | heq | hgt
          · exfalso
            have hmem_Lo : cLo ∈ Set.Icc a c0 := ⟨by linarith, hcLo_lt_c0.le⟩
            have hIgt : CD005Scalar.Is cLo s < CD005Scalar.Is cb s :=
              hIstrict hcb_mem hmem_Lo hlt
            rw [hcb_I] at hIgt
            exact not_lt.mpr hrho_leLo hIgt
          · exact heq.symm.le
          · exact hgt.le
        have hcb_leHi : cb ≤ cHi := by
          have hrho_geHi : CD005Scalar.Is cHi s ≤ rhoOfX (x C (Plan.mk n B)) :=
            rhoOfX_ge_of_le_branchX hIpos_cHi hxpos hxleHi_cHi
          rcases lt_trichotomy cb cHi with hlt | heq | hgt
          · exact hlt.le
          · exact heq.le
          · exfalso
            have hIlt : CD005Scalar.Is cb s < CD005Scalar.Is cHi s :=
              hIstrict hmemHi_cHi hcb_mem hgt
            rw [hcb_I] at hIlt
            exact not_lt.mpr hrho_geHi hIlt
        have hcbK : cb ∈ Set.Icc cLo cHi := ⟨hcb_ge_cLo, hcb_leHi⟩
        have hQp : Q n B := hQ C hC3 (Plan.mk n B) hp hxge
        have hbnd := hQp C hC2 hp hxleb cb hcbK
        have hcb_Ppos : 0 < CD005Scalar.Is cb s - CD005Scalar.Js cb s := by
          have hc0_eq : CD005Scalar.Is c0 s - CD005Scalar.Js c0 s = 0 := by
            simpa [CD005Scalar.Pval] using hPc0
          have h := hPstrict hcb_mem hmemHi_c0 hcb_lt_c0
          change CD005Scalar.Is c0 s - CD005Scalar.Js c0 s <
            CD005Scalar.Is cb s - CD005Scalar.Js cb s at h
          rw [hc0_eq] at h
          exact h
        have hmr : maxRate (CD005Scalar.Js cb s)
            (CD005Scalar.Is cb s - CD005Scalar.Js cb s) (x C (Plan.mk n B)) =
            CD005Scalar.Js cb s * x C (Plan.mk n B) / 2 :=
          maxRate_eq_J_mul_half_of_balanced hxpos hcb_I
        have hWeq : W (fun c => CD005Scalar.Is c s) (fun c => CD005Scalar.Js c s)
            a c0 (x C (Plan.mk n B)) = CD005Scalar.Js cb s * x C (Plan.mk n B) / 2 := by
          rw [W_eq_of_balanced (I := fun c => CD005Scalar.Is c s)
            (J := fun c => CD005Scalar.Js c s) (cLo := a) (cHi := c0) (c := cb)
            hle_a_c0 hIstrict hJanti hIeqJ_hi hcb_mem hcb_I hcb_Ppos hxpos]
          exact branchE_eq_J_mul_half_of_balanced hxpos hcb_I
        rw [hmr] at hbnd
        -- rewrite the `W` expression in the goal to the same value
        have hgoalW : W (fun c => CD005Scalar.Is c s) (fun c => CD005Scalar.Js c s)
            (CD005Scalar.Abar s) (CD005Scalar.c0Fun s) (x C (Plan.mk n B)) =
            CD005Scalar.Js cb s * x C (Plan.mk n B) / 2 := by
          simpa only [a, ha, c0, hc0] using hWeq
        rw [hgoalW]
        have hstep : (η / 2) * Real.sqrt (C : ℝ) ≤ η * Real.sqrt (C : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        linarith
      · simp only [hxleHi, ↓reduceIte]
        by_cases hxleb : x C (Plan.mk n B) ≤ b
        · have hxleb' : x C (Plan.mk n B) ≤
              branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s) := by
            simpa only [b, hb, c0, hc0] using hxleb
          simp only [hxleb', ↓reduceIte]
          have hxgeHi : branchX (CD005Scalar.Is cHi s) ≤ x C (Plan.mk n B) :=
            (not_le.mp hxleHi).le
          have hcHiK : cHi ∈ Set.Icc cLo cHi := ⟨hcLo_lt_cHi.le, le_rfl⟩
          have hQp : Q n B := hQ C hC3 (Plan.mk n B) hp hxge
          have hbnd := hQp C hC2 hp hxleb cHi hcHiK
          have hmr : maxRate (CD005Scalar.Js cHi s)
              (CD005Scalar.Is cHi s - CD005Scalar.Js cHi s) (x C (Plan.mk n B)) =
              CD005Scalar.Js cHi s * x C (Plan.mk n B) / 2 :=
            maxRate_eq_J_mul_half_of_branchX_le hIpos_cHi hxpos hxgeHi
          rw [hmr] at hbnd
          rw [hmr]
          have hstep : (η / 2) * Real.sqrt (C : ℝ) ≤ η * Real.sqrt (C : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
          linarith
        · have hxleb' : ¬ x C (Plan.mk n B) ≤
              branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s) := by
            simpa only [b, hb, c0, hc0] using hxleb
          simp only [hxleb', ↓reduceIte]
          exact hquant C hC4 (Plan.mk n B) hp

end CD005Concrete
