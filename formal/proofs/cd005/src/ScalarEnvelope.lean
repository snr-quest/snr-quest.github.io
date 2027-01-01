import CD005AnalyticInterfaceMinimal
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar

namespace CD005ScalarEnvelope

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `branchE = (x/2) * min J (rho - (I-J))` with `rho = 2 log 2 / x^2`. -/
lemma branchE_eq_half_mul_min {I J x : ℝ} (hx : 0 < x) :
    branchE I J x = x / 2 * min J (2 * Real.log 2 / x ^ 2 - (I - J)) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hmul : x / 2 * min J (2 * Real.log 2 / x ^ 2 - (I - J)) =
      min (x / 2 * J) (x / 2 * (2 * Real.log 2 / x ^ 2 - (I - J))) :=
    mul_min_of_nonneg J (2 * Real.log 2 / x ^ 2 - (I - J)) (by positivity : 0 ≤ x / 2)
  rw [hmul]
  unfold branchE
  congr 1
  · ring
  · field_simp [hx.ne']

/-- `branchPeak I J = sqrt(log 2 / 2) * (J / sqrt I)` for `I > 0`. -/
lemma branchPeak_eq_const_mul_phi {I J : ℝ} (hI : 0 < I) :
    branchPeak I J = Real.sqrt (Real.log 2 / 2) * (J / Real.sqrt I) := by
  have hspos : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  unfold branchPeak branchX
  have hsqrt : Real.sqrt (2 * Real.log 2 / I) =
      Real.sqrt (2 * Real.log 2) / Real.sqrt I := by
    rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ 2 * Real.log 2)]
  rw [hsqrt]
  have h2 : Real.sqrt (2 * Real.log 2) / 2 =
      Real.sqrt (Real.log 2 / 2) := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt (2 * Real.log 2) / 2
        = Real.sqrt (2 * Real.log 2) / Real.sqrt (4 : ℝ) := by rw [h4]
      _ = Real.sqrt ((2 * Real.log 2) / 4) :=
          (Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.log 2) 4).symm
      _ = Real.sqrt (Real.log 2 / 2) := by ring_nf
  calc J * (Real.sqrt (2 * Real.log 2) / Real.sqrt I) / 2
      = J / Real.sqrt I * (Real.sqrt (2 * Real.log 2) / 2) := by ring
    _ = J / Real.sqrt I * Real.sqrt (Real.log 2 / 2) := by rw [h2]
    _ = Real.sqrt (Real.log 2 / 2) * (J / Real.sqrt I) := by ring

lemma branchPeak_mono_of_phi_le {I1 J1 I2 J2 : ℝ} (hI1 : 0 < I1) (hI2 : 0 < I2)
    (h : J1 / Real.sqrt I1 ≤ J2 / Real.sqrt I2) :
    branchPeak I1 J1 ≤ branchPeak I2 J2 := by
  rw [branchPeak_eq_const_mul_phi hI1, branchPeak_eq_const_mul_phi hI2]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

lemma branchE_le_branchPeak {I J x : ℝ} (hI : 0 < I) (hJ : 0 < J)
    (hJI : J ≤ I) (hx : 0 < x) :
    branchE I J x ≤ branchPeak I J := by
  have hX : 0 < branchX I := branchX_pos hI
  rcases lt_trichotomy x (branchX I) with hlt | heq | hgt
  · have hEq : branchE I J x = J * x / 2 := by
      unfold branchE
      have hIX := log_two_eq hI
      have hlt2 : I * x ^ 2 < 2 * Real.log 2 := by
        have hsq : x ^ 2 < (branchX I) ^ 2 := by nlinarith [hx, hlt, hX]
        have h := mul_lt_mul_of_pos_left hsq hI
        have hXsq := branchX_sq hI
        nlinarith [hXsq]
      have hsub : (Real.log 2 / x - (I - J) * x / 2) - J * x / 2 =
          (2 * Real.log 2 - I * x ^ 2) / (2 * x) := by
        field_simp [hx.ne']
        ring
      have hnonneg : 0 ≤ (Real.log 2 / x - (I - J) * x / 2) - J * x / 2 := by
        rw [hsub]
        exact div_nonneg (by linarith) (by positivity)
      rw [min_eq_left (by linarith)]
    rw [hEq]
    unfold branchPeak
    have : J * x < J * branchX I := mul_lt_mul_of_pos_left hlt hJ
    linarith
  · rw [heq, branchE_self hI]
  · have hRight : branchE I J x = Real.log 2 / x - (I - J) * x / 2 := by
      unfold branchE
      have hsub : (Real.log 2 / x - (I - J) * x / 2) - J * x / 2 =
          (2 * Real.log 2 - I * x ^ 2) / (2 * x) := by
        field_simp [hx.ne']
        ring
      have hsq : (branchX I) ^ 2 < x ^ 2 := by nlinarith [hx, hgt, hX]
      have hIX := branchX_sq hI
      have hIX' : I * (branchX I) ^ 2 = 2 * Real.log 2 := by
        rw [hIX]
        field_simp [hI.ne']
      have hgt2 : 2 * Real.log 2 < I * x ^ 2 := by
        have h := mul_lt_mul_of_pos_left hsq hI
        nlinarith [h, hIX']
      have hneg : (Real.log 2 / x - (I - J) * x / 2) - J * x / 2 < 0 := by
        rw [hsub]
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      rw [min_eq_right (by linarith)]
    rw [hRight]
    have hpeak := peak_sub_second (I := I) (J := J) hI hx
    have hpos : 0 < (x - branchX I) / 2 * (I * branchX I / x + (I - J)) := by
      have h1 : 0 < x - branchX I := by linarith
      have h2 : 0 < I * branchX I / x + (I - J) := by
        have hIXpos : 0 < I * branchX I / x := div_pos (mul_pos hI hX) hx
        linarith
      positivity
    linarith

/-! ## Maximal branch envelope over a condenser interval -/

noncomputable def cOfRho (I : ℝ → ℝ) (cLo cHi rho : ℝ) : ℝ := by
  classical
  exact if h : ∃ c ∈ Set.Icc cLo cHi, I c = rho then Classical.choose h else cLo

lemma cOfRho_mem {I : ℝ → ℝ} {cLo cHi rho : ℝ}
    (hex : ∃ c ∈ Set.Icc cLo cHi, I c = rho) :
    cOfRho I cLo cHi rho ∈ Set.Icc cLo cHi := by
  classical
  unfold cOfRho
  by_cases h : ∃ c ∈ Set.Icc cLo cHi, I c = rho
  · simp only [h, ↓reduceDIte]
    exact (Classical.choose_spec h).1
  · exact (h hex).elim

lemma I_cOfRho {I : ℝ → ℝ} {cLo cHi rho : ℝ}
    (hex : ∃ c ∈ Set.Icc cLo cHi, I c = rho) :
    I (cOfRho I cLo cHi rho) = rho := by
  classical
  unfold cOfRho
  by_cases h : ∃ c ∈ Set.Icc cLo cHi, I c = rho
  · simp only [h, ↓reduceDIte]
    exact (Classical.choose_spec h).2
  · exact (h hex).elim

lemma exists_I_eq_of_mem {I : ℝ → ℝ} {cLo cHi rho : ℝ} (hle : cLo ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hlo : I cHi ≤ rho) (hhi : rho ≤ I cLo) :
    ∃ c ∈ Set.Icc cLo cHi, I c = rho := by
  have hsub : rho ∈ Set.Icc (I cHi) (I cLo) := ⟨hlo, hhi⟩
  have himg := intermediate_value_Icc' hle hIcont hsub
  simpa using himg

lemma eq_of_I_eq {I : ℝ → ℝ} {cLo cHi : ℝ}
    (hIstrict : StrictAntiOn I (Set.Icc cLo cHi)) {c1 c2 : ℝ}
    (h1 : c1 ∈ Set.Icc cLo cHi) (h2 : c2 ∈ Set.Icc cLo cHi) (heq : I c1 = I c2) :
    c1 = c2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hIstrict h1 h2 hlt
    rw [heq] at h
    exact (lt_irrefl _ h).elim
  · have h := hIstrict h2 h1 hgt
    rw [heq] at h
    exact (lt_irrefl _ h).elim

noncomputable def mstar (I J : ℝ → ℝ) (cLo cHi rho : ℝ) : ℝ :=
  if rho ≤ J cHi then rho
  else if rho ≤ I cLo then J (cOfRho I cLo cHi rho)
  else J cLo

lemma min_le_mstar {I J : ℝ → ℝ} {cLo cHi c rho : ℝ} (hle : cLo ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hIstrict : StrictAntiOn I (Set.Icc cLo cHi))
    (hJanti : AntitoneOn J (Set.Icc cLo cHi))
    (hPanti : AntitoneOn (fun z => I z - J z) (Set.Icc cLo cHi))
    (hIeqJ_hi : I cHi = J cHi) (hc : c ∈ Set.Icc cLo cHi) :
    min (J c) (rho - (I c - J c)) ≤ mstar I J cLo cHi rho := by
  have hcHi : cHi ∈ Set.Icc cLo cHi := ⟨hle, le_rfl⟩
  have hcLo : cLo ∈ Set.Icc cLo cHi := ⟨le_rfl, hle⟩
  have hP_nonneg : 0 ≤ I c - J c := by
    have h := hPanti hc hcHi hc.2
    linarith
  unfold mstar
  split_ifs with h1 h2
  · have hJc : J cHi ≤ J c := hJanti hc hcHi hc.2
    have hrho : rho ≤ J c := le_trans h1 hJc
    have hle2 : rho - (I c - J c) ≤ rho := by linarith
    exact le_trans (min_le_right _ _) hle2
  · have hIhi : I cHi ≤ rho := by
      have hlt : I cHi < rho := by
        rw [hIeqJ_hi]
        exact lt_of_not_ge h1
      exact hlt.le
    have hex : ∃ d ∈ Set.Icc cLo cHi, I d = rho :=
      exists_I_eq_of_mem hle hIcont hIhi h2
    let d := cOfRho I cLo cHi rho
    have hdmem : d ∈ Set.Icc cLo cHi := cOfRho_mem hex
    have hId : I d = rho := I_cOfRho hex
    rcases le_total c d with hcd | hdc
    · have hP_le : I d - J d ≤ I c - J c := hPanti hc hdmem hcd
      have : rho - (I c - J c) ≤ J d := by linarith [hId]
      exact le_trans (min_le_right _ _) this
    · have hJle : J c ≤ J d := hJanti hdmem hc hdc
      exact le_trans (min_le_left _ _) hJle
  · have hIlo : I cLo < rho := lt_of_not_ge h2
    have hIle : I c ≤ I cLo := by
      rcases lt_or_eq_of_le hc.1 with hlt | heq
      · have h := hIstrict hcLo hc hlt
        exact h.le
      · rw [heq]
    have hIc_lt : I c < rho := lt_of_le_of_lt hIle hIlo
    have hge : J c ≤ rho - (I c - J c) := by linarith
    have hmin : min (J c) (rho - (I c - J c)) ≤ J c := min_le_left _ _
    have hJle : J c ≤ J cLo := hJanti hcLo hc hc.1
    exact le_trans hmin hJle

lemma mstar_attained {I J : ℝ → ℝ} {cLo cHi rho : ℝ} (hle : cLo ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (_hIstrict : StrictAntiOn I (Set.Icc cLo cHi))
    (hIeqJ_hi : I cHi = J cHi) :
    ∃ c ∈ Set.Icc cLo cHi,
      min (J c) (rho - (I c - J c)) = mstar I J cLo cHi rho := by
  have hcHi : cHi ∈ Set.Icc cLo cHi := ⟨hle, le_rfl⟩
  have hcLo : cLo ∈ Set.Icc cLo cHi := ⟨le_rfl, hle⟩
  have hP_hi : I cHi - J cHi = 0 := by linarith
  unfold mstar
  split_ifs with h1 h2
  · refine ⟨cHi, hcHi, ?_⟩
    rw [hP_hi]
    simp [min_eq_right h1]
  · have hIhi : I cHi ≤ rho := by
      have hlt : I cHi < rho := by
        rw [hIeqJ_hi]
        exact lt_of_not_ge h1
      exact hlt.le
    have hex : ∃ d ∈ Set.Icc cLo cHi, I d = rho :=
      exists_I_eq_of_mem hle hIcont hIhi h2
    let d := cOfRho I cLo cHi rho
    have hdmem : d ∈ Set.Icc cLo cHi := cOfRho_mem hex
    have hId : I d = rho := I_cOfRho hex
    refine ⟨d, hdmem, ?_⟩
    have hP : I d - J d = rho - J d := by linarith
    rw [hP]
    have hrd : rho - (rho - J d) = J d := by ring
    rw [hrd]
    dsimp [d]
    exact min_self _
  · refine ⟨cLo, hcLo, ?_⟩
    have hIlo : I cLo < rho := lt_of_not_ge h2
    rw [min_eq_left (by linarith)]


noncomputable def rhoOfX (x : ℝ) : ℝ := 2 * Real.log 2 / x ^ 2

/-- The maximal branch envelope `x -> max_c branchE (I c) (J c) x`. -/
noncomputable def W (I J : ℝ → ℝ) (cLo cHi x : ℝ) : ℝ :=
  x / 2 * mstar I J cLo cHi (rhoOfX x)

lemma branchE_le_W {I J : ℝ → ℝ} {cLo cHi c x : ℝ} (hle : cLo ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hIstrict : StrictAntiOn I (Set.Icc cLo cHi))
    (hJanti : AntitoneOn J (Set.Icc cLo cHi))
    (hPanti : AntitoneOn (fun z => I z - J z) (Set.Icc cLo cHi))
    (hIeqJ_hi : I cHi = J cHi)
    (hc : c ∈ Set.Icc cLo cHi) (hx : 0 < x) :
    branchE (I c) (J c) x ≤ W I J cLo cHi x := by
  rw [branchE_eq_half_mul_min hx]
  unfold W rhoOfX
  exact mul_le_mul_of_nonneg_left
    (min_le_mstar hle hIcont hIstrict hJanti hPanti hIeqJ_hi hc) (by positivity)

lemma exists_branchE_eq_W {I J : ℝ → ℝ} {cLo cHi x : ℝ} (hle : cLo ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hIstrict : StrictAntiOn I (Set.Icc cLo cHi))
    (hIeqJ_hi : I cHi = J cHi) (hx : 0 < x) :
    ∃ c ∈ Set.Icc cLo cHi, branchE (I c) (J c) x = W I J cLo cHi x := by
  obtain ⟨c, hc, hmin⟩ := mstar_attained hle hIcont hIstrict hIeqJ_hi
  refine ⟨c, hc, ?_⟩
  rw [branchE_eq_half_mul_min hx]
  unfold W rhoOfX
  rw [hmin]

lemma W_le_branchPeak {I J : ℝ → ℝ} {cLo cHi cb x : ℝ} (hle : cLo ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (_hIstrict : StrictAntiOn I (Set.Icc cLo cHi))
    (_hJanti : AntitoneOn J (Set.Icc cLo cHi))
    (hPanti : AntitoneOn (fun z => I z - J z) (Set.Icc cLo cHi))
    (hIeqJ_hi : I cHi = J cHi)
    (hIpos : ∀ c ∈ Set.Icc cLo cHi, 0 < I c)
    (hJpos : ∀ c ∈ Set.Icc cLo cHi, 0 < J c)
    (hb : cb ∈ Set.Icc cLo cHi)
    (hPhi : ∀ c ∈ Set.Icc cLo cHi,
      J c / Real.sqrt (I c) ≤ J cb / Real.sqrt (I cb))
    (hx : 0 < x) :
    W I J cLo cHi x ≤ branchPeak (I cb) (J cb) := by
  have hcHi : cHi ∈ Set.Icc cLo cHi := ⟨hle, le_rfl⟩
  have hcLo : cLo ∈ Set.Icc cLo cHi := ⟨le_rfl, hle⟩
  have hJI : ∀ c ∈ Set.Icc cLo cHi, J c ≤ I c := by
    intro c hc
    have h := hPanti hc hcHi hc.2
    linarith
  have hlogpos : 0 < Real.log 2 := log_two_pos
  have hrho : ∀ {z : ℝ}, 0 < z → 0 < rhoOfX z := by
    intro z hz
    unfold rhoOfX
    positivity
  unfold W mstar rhoOfX
  split_ifs with h1 h2
  · -- small rho: W = log 2 / x, equal to branchE at cHi
    have hJhi_eq : J cHi = I cHi := hIeqJ_hi.symm
    have hW_eq : x / 2 * (2 * Real.log 2 / x ^ 2) =
        branchE (I cHi) (J cHi) x := by
      rw [branchE_eq_half_mul_min hx]
      congr 2
      rw [hJhi_eq]
      have hP0 : I cHi - I cHi = 0 := by ring
      rw [hP0]
      have h1' : 2 * Real.log 2 / x ^ 2 ≤ I cHi := by
        rwa [hIeqJ_hi]
      simpa using (min_eq_right h1').symm
    rw [hW_eq]
    exact (branchE_le_branchPeak (hIpos cHi hcHi) (hJpos cHi hcHi)
      (hJI cHi hcHi) hx).trans
      (branchPeak_mono_of_phi_le (hIpos cHi hcHi) (hIpos cb hb) (hPhi cHi hcHi))
  · -- middle: W is the peak at the balancing root
    have hIhi : I cHi ≤ rhoOfX x := by
      have hlt : I cHi < rhoOfX x := by
        rw [hIeqJ_hi]
        exact lt_of_not_ge h1
      exact hlt.le
    have hrho2 : rhoOfX x ≤ I cLo := h2
    have hex : ∃ d ∈ Set.Icc cLo cHi, I d = rhoOfX x :=
      exists_I_eq_of_mem hle hIcont hIhi hrho2
    let d := cOfRho I cLo cHi (rhoOfX x)
    have hdmem : d ∈ Set.Icc cLo cHi := cOfRho_mem hex
    have hId : I d = rhoOfX x := I_cOfRho hex
    have hIdpos : 0 < I d := hIpos d hdmem
    have hId' : I d = 2 * Real.log 2 / x ^ 2 := by
      simpa only [rhoOfX] using hId
    have hXeq : branchX (I d) = x := by
      unfold branchX
      rw [hId']
      have hxne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
      have hlogne : Real.log 2 ≠ 0 := log_two_pos.ne'
      have hcancel : 2 * Real.log 2 / (2 * Real.log 2 / x ^ 2) = x ^ 2 := by
        field_simp [hxne, hlogne]
      rw [hcancel, Real.sqrt_sq hx.le]
    have hW_peak : x / 2 * J d = branchPeak (I d) (J d) := by
      unfold branchPeak
      rw [hXeq]
      ring
    change x / 2 * J d ≤ branchPeak (I cb) (J cb)
    rw [hW_peak]
    exact branchPeak_mono_of_phi_le (hIpos d hdmem) (hIpos cb hb)
      (hPhi d hdmem)
  · -- large rho: W is the tent value at cLo
    have hIlo : I cLo < rhoOfX x := lt_of_not_ge h2
    have hW_eq : x / 2 * J cLo = branchE (I cLo) (J cLo) x := by
      rw [branchE_eq_half_mul_min hx]
      congr 2
      rw [min_eq_left]
      linarith
    rw [hW_eq]
    exact (branchE_le_branchPeak (hIpos cLo hcLo) (hJpos cLo hcLo)
      (hJI cLo hcLo) hx).trans
      (branchPeak_mono_of_phi_le (hIpos cLo hcLo) (hIpos cb hb) (hPhi cLo hcLo))


lemma branchX_le_of_rho_le {I x : ℝ} (hI : 0 < I) (hx : 0 < x)
    (h : rhoOfX x ≤ I) : branchX I ≤ x := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hprod : 2 * Real.log 2 ≤ I * x ^ 2 := by
    have := (div_le_iff₀ hx2).mp (by simpa only [rhoOfX] using h)
    nlinarith
  have hX2 : (branchX I) ^ 2 ≤ x ^ 2 := by
    rw [branchX_sq hI]
    exact (div_le_iff₀ hI).2 (by linarith)
  by_contra hnot
  have hlt : x < branchX I := lt_of_not_ge hnot
  have hX := branchX_pos hI
  nlinarith [hx, hX, hlt, hX2]

lemma x_le_branchX_of_le_rho {I x : ℝ} (hI : 0 < I) (hx : 0 < x)
    (h : I ≤ rhoOfX x) : x ≤ branchX I := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hprod : I * x ^ 2 ≤ 2 * Real.log 2 := by
    have := (le_div_iff₀ hx2).mp (by simpa only [rhoOfX] using h)
    nlinarith
  have hX2 : x ^ 2 ≤ (branchX I) ^ 2 := by
    rw [branchX_sq hI]
    exact (le_div_iff₀ hI).2 (by linarith)
  by_contra hnot
  have hlt : branchX I < x := lt_of_not_ge hnot
  have hX := branchX_pos hI
  nlinarith [hx, hX, hlt, hX2]

lemma log_two_div_branchX_eq_branchPeak {I J : ℝ} (hI : 0 < I) (hJI : J = I) :
    Real.log 2 / branchX I = branchPeak I J := by
  have hX := branchX_pos hI
  have hL := log_two_eq hI
  unfold branchPeak
  rw [hJI]
  field_simp [hX.ne']
  nlinarith [hL]

lemma continuousOn_phi {I J : ℝ → ℝ} {cLo cHi : ℝ}
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hJcont : ContinuousOn J (Set.Icc cLo cHi))
    (hIpos : ∀ c ∈ Set.Icc cLo cHi, 0 < I c) :
    ContinuousOn (fun c => J c / Real.sqrt (I c)) (Set.Icc cLo cHi) := by
  exact hJcont.div hIcont.sqrt
    (fun c hc => ne_of_gt (Real.sqrt_pos.mpr (hIpos c hc)))

lemma peak_gap_of_compact {I J : ℝ → ℝ} {cLo cHi cb : ℝ}
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hJcont : ContinuousOn J (Set.Icc cLo cHi))
    (hIpos : ∀ c ∈ Set.Icc cLo cHi, 0 < I c)
    (hJpos : ∀ c ∈ Set.Icc cLo cHi, 0 < J c)
    (hb : cb ∈ Set.Icc cLo cHi)
    (hstrictPhi : ∀ c ∈ Set.Icc cLo cHi, c ≠ cb →
      J c / Real.sqrt (I c) < J cb / Real.sqrt (I cb))
    {T : Set ℝ} (hTsub : T ⊆ Set.Icc cLo cHi) (hTcomp : IsCompact T)
    (hcbT : cb ∉ T) :
    ∃ g : ℝ, 0 < g ∧ ∀ c ∈ T,
      branchPeak (I c) (J c) ≤ branchPeak (I cb) (J cb) - g := by
  classical
  let P := branchPeak (I cb) (J cb)
  have hPpos : 0 < P := CD005Scalar.branchPeak_pos (hIpos cb hb) (hJpos cb hb)
  by_cases hne : T.Nonempty
  · have hphicont : ContinuousOn (fun c => J c / Real.sqrt (I c)) T :=
      (continuousOn_phi hIcont hJcont hIpos).mono hTsub
    obtain ⟨c0, hc0T, hmax⟩ := hTcomp.exists_isMaxOn hne hphicont
    have hc0s : c0 ∈ Set.Icc cLo cHi := hTsub hc0T
    have hc0ne : c0 ≠ cb := fun h => hcbT (h ▸ hc0T)
    have hlt : J c0 / Real.sqrt (I c0) < J cb / Real.sqrt (I cb) :=
      hstrictPhi c0 hc0s hc0ne
    have hstrictPeak : branchPeak (I c0) (J c0) < P := by
      have hcpos : 0 < Real.sqrt (Real.log 2 / 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have hltm := mul_lt_mul_of_pos_left hlt hcpos
      dsimp only [P]
      rw [branchPeak_eq_const_mul_phi (hIpos c0 hc0s),
        branchPeak_eq_const_mul_phi (hIpos cb hb)]
      exact hltm
    refine ⟨P - branchPeak (I c0) (J c0), by linarith, ?_⟩
    intro c hcT
    have hcs : c ∈ Set.Icc cLo cHi := hTsub hcT
    have hmaxc : J c / Real.sqrt (I c) ≤ J c0 / Real.sqrt (I c0) := hmax hcT
    have hpeakle : branchPeak (I c) (J c) ≤ branchPeak (I c0) (J c0) :=
      branchPeak_mono_of_phi_le (hIpos c hcs) (hIpos c0 hc0s) hmaxc
    linarith
  · refine ⟨P / 2, by linarith, ?_⟩
    intro c hcT
    exact (hne ⟨c, hcT⟩).elim


lemma W_gap_of_strictPhi {I J : ℝ → ℝ} {cLo cHi cb : ℝ} (hle : cLo ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (_hIstrict : StrictAntiOn I (Set.Icc cLo cHi))
    (hJcont : ContinuousOn J (Set.Icc cLo cHi))
    (hJanti : AntitoneOn J (Set.Icc cLo cHi))
    (hPanti : AntitoneOn (fun z => I z - J z) (Set.Icc cLo cHi))
    (hIeqJ_hi : I cHi = J cHi)
    (hIpos : ∀ c ∈ Set.Icc cLo cHi, 0 < I c)
    (hJpos : ∀ c ∈ Set.Icc cLo cHi, 0 < J c)
    (hb : cb ∈ Set.Icc cLo cHi)
    (hstrictPhi : ∀ c ∈ Set.Icc cLo cHi, c ≠ cb →
      J c / Real.sqrt (I c) < J cb / Real.sqrt (I cb))
    {d : ℝ} (hd : 0 < d) :
    ∃ g : ℝ, 0 < g ∧ ∀ x : ℝ, 0 < x → d ≤ |x - branchX (I cb)| →
      W I J cLo cHi x ≤ branchPeak (I cb) (J cb) - g := by
  classical
  let s := Set.Icc cLo cHi
  let X := branchX (I cb)
  let P := branchPeak (I cb) (J cb)
  have hcHi : cHi ∈ s := ⟨hle, le_rfl⟩
  have hcLo : cLo ∈ s := ⟨le_rfl, hle⟩
  have hIcbpos : 0 < I cb := hIpos cb hb
  have hXpos : 0 < X := branchX_pos hIcbpos
  have hPpos : 0 < P := branchPeak_pos hIcbpos (hJpos cb hb)
  -- continuity of branchX(I ·) on the compact parameter interval
  have hbranchXcont : ContinuousOn (fun c => branchX (I c)) s := by
    unfold branchX
    apply ContinuousOn.sqrt
    exact continuousOn_const.div hIcont (fun c hc => ne_of_gt (hIpos c hc))
  have hfcont : ContinuousOn (fun c => |branchX (I c) - X|) s :=
    (hbranchXcont.sub continuousOn_const).abs
  let Kc : Set ℝ := s ∩ (fun c => |branchX (I c) - X|) ⁻¹' Set.Ici d
  have hKcclosed : IsClosed Kc := by
    simpa only [Kc, s] using
      (hfcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hKccomp : IsCompact Kc := by
    exact isCompact_Icc.of_isClosed_subset hKcclosed (by intro c hc; exact hc.1)
  have hcbKc : cb ∉ Kc := by
    intro h
    have hdist : d ≤ |branchX (I cb) - X| := h.2
    have hzero : |branchX (I cb) - X| = 0 := by simp [X]
    linarith
  obtain ⟨gK, hgKpos, hKbound⟩ :=
    peak_gap_of_compact hIcont hJcont hIpos hJpos hb hstrictPhi
      (T := Kc) (by intro c hc; exact hc.1) hKccomp hcbKc
  have hJI : ∀ c ∈ s, J c ≤ I c := by
    intro c hc
    have h := hPanti hc hcHi hc.2
    linarith
  have hJhi_le_Ilo : J cHi ≤ I cLo := by
    have h1 : J cHi ≤ J cLo := hJanti hcLo hcHi hle
    exact h1.trans (hJI cLo hcLo)
  -- endpoint gap for the large-x region (controlled by cHi)
  have hgh_exists : ∃ gh : ℝ, 0 < gh ∧ ∀ x : ℝ, 0 < x →
      (rhoOfX x ≤ J cHi) → (d ≤ |x - X|) →
        W I J cLo cHi x ≤ P - gh := by
    by_cases hchi : cb = cHi
    · refine ⟨P - Real.log 2 / (X + d), ?_, ?_⟩
      · have hJcb : J cb = I cb := by rw [hchi]; exact hIeqJ_hi.symm
        have hPX : P = Real.log 2 / X := by
          dsimp only [P, X]
          rw [← log_two_div_branchX_eq_branchPeak hIcbpos hJcb]
        have hlt : Real.log 2 / (X + d) < Real.log 2 / X := by
          apply div_lt_div_of_pos_left log_two_pos hXpos (by linarith)
        linarith
      · intro x hx h1 hdist
        have h1I : 2 * Real.log 2 / x ^ 2 ≤ I cHi := by
          rw [hIeqJ_hi]
          simpa only [rhoOfX] using h1
        have hxge : branchX (I cHi) ≤ x :=
          branchX_le_of_rho_le (hIpos cHi hcHi) hx (by simpa only [rhoOfX] using h1I)
        have hxX : X ≤ x := by simpa [X, hchi] using hxge
        have hxXd : X + d ≤ x := by
          have habs : |x - X| = x - X := abs_of_nonneg (by linarith)
          linarith
        have hW : W I J cLo cHi x = Real.log 2 / x := by
          unfold W mstar rhoOfX
          have h1' : 2 * Real.log 2 / x ^ 2 ≤ J cHi := by
            simpa only [rhoOfX] using h1
          simp only [h1', ↓reduceIte]
          field_simp [hx.ne']
        rw [hW]
        have hle : Real.log 2 / x ≤ Real.log 2 / (X + d) := by
          apply div_le_div_of_nonneg_left log_two_pos.le (add_pos hXpos hd) hxXd
        have hP_eq : P = Real.log 2 / X := by
          dsimp only [P, X]
          have hJcb : J cb = I cb := by rw [hchi]; exact hIeqJ_hi.symm
          rw [← log_two_div_branchX_eq_branchPeak hIcbpos hJcb]
        linarith
    · have hpeaklt : branchPeak (I cHi) (J cHi) < P := by
        have hlt := hstrictPhi cHi hcHi (fun h => hchi h.symm)
        have hcpos : 0 < Real.sqrt (Real.log 2 / 2) :=
          Real.sqrt_pos.mpr (by positivity)
        have hltm := mul_lt_mul_of_pos_left hlt hcpos
        dsimp only [P]
        rw [branchPeak_eq_const_mul_phi (hIpos cHi hcHi),
          branchPeak_eq_const_mul_phi (hIpos cb hb)]
        exact hltm
      refine ⟨P - branchPeak (I cHi) (J cHi), by linarith, ?_⟩
      intro x hx h1 _hdist
      have h1I : 2 * Real.log 2 / x ^ 2 ≤ I cHi := by
        rw [hIeqJ_hi]
        simpa only [rhoOfX] using h1
      have hxge : branchX (I cHi) ≤ x :=
        branchX_le_of_rho_le (hIpos cHi hcHi) hx (by simpa only [rhoOfX] using h1I)
      have hW : W I J cLo cHi x = Real.log 2 / x := by
        unfold W mstar rhoOfX
        have h1' : 2 * Real.log 2 / x ^ 2 ≤ J cHi := by
          simpa only [rhoOfX] using h1
        simp only [h1', ↓reduceIte]
        field_simp [hx.ne']
      have hPeq : Real.log 2 / branchX (I cHi) = branchPeak (I cHi) (J cHi) :=
        log_two_div_branchX_eq_branchPeak (hIpos cHi hcHi) hIeqJ_hi.symm
      have hle : Real.log 2 / x ≤ branchPeak (I cHi) (J cHi) := by
        rw [← hPeq]
        exact div_le_div_of_nonneg_left log_two_pos.le
          (branchX_pos (hIpos cHi hcHi)) hxge
      rw [hW]
      linarith
  obtain ⟨gh, hghpos, hghbound⟩ := hgh_exists
  -- endpoint gap for the small-x region (controlled by cLo)
  have hgl_exists : ∃ gl : ℝ, 0 < gl ∧ ∀ x : ℝ, 0 < x →
      (I cLo < rhoOfX x) → (d ≤ |x - X|) →
        W I J cLo cHi x ≤ P - gl := by
    by_cases hclo : cb = cLo
    · refine ⟨d * J cLo / 2, by
        exact div_pos (mul_pos hd (hJpos cLo hcLo)) (by norm_num), ?_⟩
      intro x hx h2 hdist
      have hxle : x ≤ branchX (I cLo) :=
        x_le_branchX_of_le_rho (hIpos cLo hcLo) hx
          (by simpa only [rhoOfX] using h2.le)
      have hxX : x ≤ X := by simpa [X, hclo] using hxle
      have hXx : d ≤ X - x := by
        have hnonpos : x - X ≤ 0 := by linarith
        have habs : |x - X| = X - x := by
          rw [abs_of_nonpos hnonpos]
          ring
        linarith
      have hW : W I J cLo cHi x = x / 2 * J cLo := by
        unfold W mstar rhoOfX
        have h2' : ¬ 2 * Real.log 2 / x ^ 2 ≤ I cLo := by
          have hlt : I cLo < 2 * Real.log 2 / x ^ 2 := by simpa only [rhoOfX] using h2
          exact not_le.mpr hlt
        have h1' : ¬ 2 * Real.log 2 / x ^ 2 ≤ J cHi := by
          have hlt : J cHi < 2 * Real.log 2 / x ^ 2 := by
            exact lt_of_le_of_lt hJhi_le_Ilo (by simpa only [rhoOfX] using h2)
          exact not_le.mpr hlt
        simp only [h1', h2', ↓reduceIte]
      have hP_eq : P = J cLo * X / 2 := by
        dsimp only [P, X]
        rw [hclo]
        unfold branchPeak
        rfl
      have hWle : W I J cLo cHi x ≤ (X - d) * J cLo / 2 := by
        rw [hW]
        have hxbound : x ≤ X - d := by linarith
        have hmul : x * (J cLo / 2) ≤ (X - d) * (J cLo / 2) :=
          mul_le_mul_of_nonneg_right hxbound
            (div_nonneg (hJpos cLo hcLo).le (by norm_num))
        have hml : x / 2 * J cLo = x * (J cLo / 2) := by ring
        have hmr : (X - d) * (J cLo / 2) = (X - d) * J cLo / 2 := by ring
        rw [hml]
        simpa [hmr] using hmul
      rw [hP_eq]
      linarith
    · have hpeaklt : branchPeak (I cLo) (J cLo) < P := by
        have hlt := hstrictPhi cLo hcLo (fun h => hclo h.symm)
        have hcpos : 0 < Real.sqrt (Real.log 2 / 2) :=
          Real.sqrt_pos.mpr (by positivity)
        have hltm := mul_lt_mul_of_pos_left hlt hcpos
        dsimp only [P]
        rw [branchPeak_eq_const_mul_phi (hIpos cLo hcLo),
          branchPeak_eq_const_mul_phi (hIpos cb hb)]
        exact hltm
      refine ⟨P - branchPeak (I cLo) (J cLo), by linarith, ?_⟩
      intro x hx h2 _hdist
      have hxle : x ≤ branchX (I cLo) :=
        x_le_branchX_of_le_rho (hIpos cLo hcLo) hx
          (by simpa only [rhoOfX] using h2.le)
      have hW : W I J cLo cHi x = x / 2 * J cLo := by
        unfold W mstar rhoOfX
        have h2' : ¬ 2 * Real.log 2 / x ^ 2 ≤ I cLo := by
          have hlt : I cLo < 2 * Real.log 2 / x ^ 2 := by simpa only [rhoOfX] using h2
          exact not_le.mpr hlt
        have h1' : ¬ 2 * Real.log 2 / x ^ 2 ≤ J cHi := by
          have hlt : J cHi < 2 * Real.log 2 / x ^ 2 := by
            exact lt_of_le_of_lt hJhi_le_Ilo (by simpa only [rhoOfX] using h2)
          exact not_le.mpr hlt
        simp only [h1', h2', ↓reduceIte]
      have hWle : W I J cLo cHi x ≤ branchPeak (I cLo) (J cLo) := by
        rw [hW]
        have hxhalf : x / 2 ≤ branchX (I cLo) / 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_right hxhalf (hJpos cLo hcLo).le
        have hle2 : x / 2 * J cLo ≤ J cLo * branchX (I cLo) / 2 := by
          nlinarith [hmul]
        simpa [branchPeak] using hle2
      linarith
  obtain ⟨gl, hglpos, hglbound⟩ := hgl_exists
  let g : ℝ := min gK (min gh gl)
  have hgpos : 0 < g := lt_min hgKpos (lt_min hghpos hglpos)
  refine ⟨g, hgpos, ?_⟩
  intro x hx hdist
  unfold W mstar rhoOfX
  split_ifs with h1 h2
  · have h1J : 2 * Real.log 2 / x ^ 2 ≤ J cHi := h1
    have hWle := hghbound x hx (by simpa only [rhoOfX] using h1J) hdist
    have hgle : g ≤ gh := (min_le_right _ _).trans (min_le_left _ _)
    have hWval : W I J cLo cHi x = x / 2 * (2 * Real.log 2 / x ^ 2) := by
      unfold W mstar rhoOfX
      simp only [h1, ↓reduceIte]
    rw [← hWval]
    linarith
  · -- middle region: the balancing branch is in Kc
    have hIhi : I cHi ≤ 2 * Real.log 2 / x ^ 2 := by
      have hlt : I cHi < 2 * Real.log 2 / x ^ 2 := by
        rw [hIeqJ_hi]
        exact lt_of_not_ge h1
      exact hlt.le
    have hex : ∃ c ∈ s, I c = 2 * Real.log 2 / x ^ 2 :=
      exists_I_eq_of_mem hle hIcont (by simpa [s, rhoOfX] using hIhi)
        (by simpa [s, rhoOfX] using h2)
    let cρ := cOfRho I cLo cHi (2 * Real.log 2 / x ^ 2)
    have hcρmem : cρ ∈ s := by
      simpa [cρ, s] using cOfRho_mem hex
    have hIρ : I cρ = 2 * Real.log 2 / x ^ 2 := by
      simpa [cρ] using I_cOfRho hex
    have hXeq : branchX (I cρ) = x := by
      unfold branchX
      rw [hIρ]
      have hxne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
      have hlogne : Real.log 2 ≠ 0 := log_two_pos.ne'
      have hcancel : 2 * Real.log 2 / (2 * Real.log 2 / x ^ 2) = x ^ 2 := by
        field_simp [hxne, hlogne]
      rw [hcancel, Real.sqrt_sq hx.le]
    have hcρK : cρ ∈ Kc := by
      refine ⟨hcρmem, ?_⟩
      change d ≤ |branchX (I cρ) - X|
      rw [hXeq]
      exact hdist
    have hWpeak : x / 2 * J cρ = branchPeak (I cρ) (J cρ) := by
      unfold branchPeak
      rw [hXeq]
      ring
    have hbound := hKbound cρ hcρK
    have hgle : g ≤ gK := min_le_left _ _
    change x / 2 * J (cOfRho I cLo cHi (2 * Real.log 2 / x ^ 2)) ≤
      branchPeak (I cb) (J cb) - g
    have hcρ_eq : cOfRho I cLo cHi (2 * Real.log 2 / x ^ 2) = cρ := rfl
    rw [hcρ_eq, hWpeak]
    linarith
  · have h2lt : 2 * Real.log 2 / x ^ 2 > I cLo := lt_of_not_ge h2
    have hWle := hglbound x hx (by simpa only [rhoOfX] using h2lt) hdist
    have hgle : g ≤ gl := (min_le_right _ _).trans (min_le_right _ _)
    have hWval : W I J cLo cHi x = x / 2 * J cLo := by
      unfold W mstar rhoOfX
      simp only [h1, h2, ↓reduceIte]
    rw [← hWval]
    linarith


/-- Local lower bound for a single tent near its peak. -/
lemma branchE_ge_peak_sub {I J x L : ℝ} (hI : 0 < I) (hJ : 0 < J) (hJI : J ≤ I)
    (hx : 0 < x) (hL1 : J / 2 ≤ L) (hL2 : (2 * I + (I - J)) / 2 ≤ L)
    (hdX : |x - branchX I| < branchX I / 2) :
    branchPeak I J - L * |x - branchX I| ≤ branchE I J x := by
  have hX : 0 < branchX I := branchX_pos hI
  have hP0 : 0 ≤ I - J := by linarith
  have hxlow : branchX I / 2 < x := by
    have h := (abs_lt.mp hdX).1
    linarith
  have hratio : branchX I / x < 2 := by
    rw [div_lt_iff₀ hx]
    linarith
  -- first linear piece
  have hA : branchPeak I J - L * |x - branchX I| ≤ J * x / 2 := by
    unfold branchPeak
    have hleabs : branchX I - x ≤ |x - branchX I| := by
      rw [abs_sub_comm]
      exact le_abs_self (branchX I - x)
    have hmul : J * (branchX I - x) ≤ J * |x - branchX I| :=
      mul_le_mul_of_nonneg_left hleabs hJ.le
    have hLm : (J / 2) * |x - branchX I| ≤ L * |x - branchX I| :=
      mul_le_mul_of_nonneg_right hL1 (abs_nonneg _)
    nlinarith [hmul, hLm]
  -- second linear piece
  have hB : branchPeak I J - L * |x - branchX I| ≤
      Real.log 2 / x - (I - J) * x / 2 := by
    have hpeak := peak_sub_second (I := I) (J := J) hI hx
    have hKpos : 0 < I * branchX I / x + (I - J) := by
      have h1 : 0 < I * branchX I / x := div_pos (mul_pos hI hX) hx
      linarith
    have hKbound : I * branchX I / x + (I - J) ≤ 2 * I + (I - J) := by
      have hmul : I * (branchX I / x) ≤ I * 2 :=
        mul_le_mul_of_nonneg_left hratio.le hI.le
      have hleft : I * branchX I / x = I * (branchX I / x) := by ring
      linarith
    have hKdiv : (I * branchX I / x + (I - J)) / 2 ≤ L := by
      have h := mul_le_mul_of_nonneg_right hKbound (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith [hL2]
    have hAbs : |branchPeak I J - (Real.log 2 / x - (I - J) * x / 2)| ≤
        L * |x - branchX I| := by
      rw [hpeak]
      rw [abs_mul]
      have hhalf : |(x - branchX I) / 2| = |x - branchX I| / 2 := by
        rw [abs_div, abs_two]
      have hKabs : |I * branchX I / x + (I - J)| =
          I * branchX I / x + (I - J) := abs_of_pos hKpos
      rw [hhalf, hKabs]
      have hm := mul_le_mul_of_nonneg_left hKdiv (abs_nonneg (x - branchX I))
      calc |x - branchX I| / 2 * (I * branchX I / x + (I - J))
          = |x - branchX I| * ((I * branchX I / x + (I - J)) / 2) := by ring
        _ ≤ |x - branchX I| * L := hm
        _ = L * |x - branchX I| := by ring
    have hle : branchPeak I J - (Real.log 2 / x - (I - J) * x / 2) ≤
        L * |x - branchX I| :=
      (le_abs_self _).trans hAbs
    linarith
  have hmin : branchPeak I J - L * |x - branchX I| ≤
      min (J * x / 2) (Real.log 2 / x - (I - J) * x / 2) := le_min hA hB
  simpa only [branchE] using hmin

lemma W_localAgree {I J : ℝ → ℝ} {cLo cHi cb η : ℝ} (hle : cLo ≤ cHi)
    (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hIstrict : StrictAntiOn I (Set.Icc cLo cHi))
    (hJanti : AntitoneOn J (Set.Icc cLo cHi))
    (hPanti : AntitoneOn (fun z => I z - J z) (Set.Icc cLo cHi))
    (hIeqJ_hi : I cHi = J cHi)
    (hIpos : ∀ c ∈ Set.Icc cLo cHi, 0 < I c)
    (hJpos : ∀ c ∈ Set.Icc cLo cHi, 0 < J c)
    (hb : cb ∈ Set.Icc cLo cHi)
    (hPhi : ∀ c ∈ Set.Icc cLo cHi,
      J c / Real.sqrt (I c) ≤ J cb / Real.sqrt (I cb))
    (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → |x - branchX (I cb)| < d →
      W I J cLo cHi x ≤ branchE (I cb) (J cb) x + η := by
  have hIcb : 0 < I cb := hIpos cb hb
  have hJcb : 0 < J cb := hJpos cb hb
  have hJIcb : J cb ≤ I cb := by
    have hcHi : cHi ∈ Set.Icc cLo cHi := ⟨hle, le_rfl⟩
    have h' := hPanti hb hcHi hb.2
    linarith
  have hX : 0 < branchX (I cb) := branchX_pos hIcb
  let L : ℝ := max (J cb / 2) ((2 * I cb + (I cb - J cb)) / 2)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hL1 : J cb / 2 ≤ L := le_max_left _ _
  have hL2 : (2 * I cb + (I cb - J cb)) / 2 ≤ L := le_max_right _ _
  let d : ℝ := min (branchX (I cb) / 2) (η / L)
  have hdpos : 0 < d := lt_min (by positivity) (div_pos hη hLpos)
  refine ⟨d, hdpos, ?_⟩
  intro x hx hdist
  have hdX : |x - branchX (I cb)| < branchX (I cb) / 2 :=
    hdist.trans_le (min_le_left _ _)
  have hdeta : |x - branchX (I cb)| < η / L :=
    hdist.trans_le (min_le_right _ _)
  have hWle : W I J cLo cHi x ≤ branchPeak (I cb) (J cb) :=
    W_le_branchPeak hle hIcont hIstrict hJanti hPanti hIeqJ_hi
      hIpos hJpos hb hPhi hx
  have hEge : branchPeak (I cb) (J cb) - L * |x - branchX (I cb)| ≤
      branchE (I cb) (J cb) x :=
    branchE_ge_peak_sub hIcb hJcb hJIcb hx hL1 hL2 hdX
  have hLdist : L * |x - branchX (I cb)| ≤ η := by
    have hlt : L * |x - branchX (I cb)| < η := by
      have := mul_lt_mul_of_pos_left hdeta hLpos
      rwa [mul_div_cancel₀ _ hLpos.ne'] at this
    exact hlt.le
  linarith

end CD005ScalarEnvelope
