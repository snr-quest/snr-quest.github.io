import QuantileContinuity
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Quantile

/-- Complex-norm version of the collision-safe truncated logarithm. -/
def truncatedLogC (T : ℝ) (z : ℂ) (y : ℂ) : ℝ :=
  Real.log (max (Real.exp (-T)) ‖z - y‖)

/-- Complex-norm truncation excess, zeroed at collision. -/
def logNormErrorC (T : ℝ) (z : ℂ) (y : ℝ) : ℝ :=
  {u : ℝ | z ≠ (u : ℂ)}.indicator (fun y : ℝ =>
    truncatedLogC T z (y : ℂ) - Real.log ‖z - (y : ℂ)‖) y

lemma logNormErrorC_of_ne {T : ℝ} {z : ℂ} {y : ℝ} (hz : z ≠ (y : ℂ)) :
    logNormErrorC T z y = truncatedLogC T z y - Real.log ‖z - (y : ℂ)‖ := by
  simp [logNormErrorC, hz]

lemma logNormErrorC_of_dist_ge {T : ℝ} {z : ℂ} {y : ℝ} (hz : z ≠ (y : ℂ))
    (h : Real.exp (-T) ≤ ‖z - (y : ℂ)‖) : logNormErrorC T z y = 0 := by
  rw [logNormErrorC_of_ne hz, truncatedLogC, max_eq_right h, sub_self]

lemma logNormErrorC_of_dist_lt {T : ℝ} {z : ℂ} {y : ℝ} (hz : z ≠ (y : ℂ))
    (h : ‖z - (y : ℂ)‖ < Real.exp (-T)) : logNormErrorC T z y = -T - Real.log ‖z - (y : ℂ)‖ := by
  rw [logNormErrorC_of_ne hz, truncatedLogC, max_eq_left h.le, Real.log_exp]

lemma logNormErrorC_nonneg (T : ℝ) (z : ℂ) (y : ℝ) : 0 ≤ logNormErrorC T z y := by
  by_cases hz : z = (y : ℂ)
  · simp [logNormErrorC, hz]
  by_cases h : Real.exp (-T) ≤ ‖z - (y : ℂ)‖
  · rw [logNormErrorC_of_dist_ge hz h]
  · have hlt : ‖z - (y : ℂ)‖ < Real.exp (-T) := lt_of_not_ge h
    rw [logNormErrorC_of_dist_lt hz hlt]
    have hl := Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) hlt
    simpa using hl.le

lemma truncatedLogC_eq_log_add_error_of_ne {T : ℝ} {z : ℂ} {y : ℝ} (hz : z ≠ (y : ℂ)) :
    truncatedLogC T z y = Real.log ‖z - (y : ℂ)‖ + logNormErrorC T z y := by
  rw [logNormErrorC_of_ne hz]
  ring

lemma logNormErrorC_le_real {T : ℝ} {z : ℂ} {y : ℝ} (hzre : z.re ≠ y) :
    logNormErrorC T z y ≤ logTruncationError T z.re y := by
  have hz : z ≠ (y : ℂ) := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    exact hzre hr
  have hdist : |z.re - y| ≤ ‖z - (y : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (z - (y : ℂ))
    simpa using h
  by_cases hzT : Real.exp (-T) ≤ ‖z - (y : ℂ)‖
  · rw [logNormErrorC_of_dist_ge hz hzT]
    exact logTruncationError_nonneg _ _ _
  · have hzT' : ‖z - (y : ℂ)‖ < Real.exp (-T) := lt_of_not_ge hzT
    have hrT : |z.re - y| < Real.exp (-T) := hdist.trans_lt hzT'
    rw [logNormErrorC_of_dist_lt hz hzT', logTruncationError_of_dist_lt hzre hrT]
    have hlog := Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hzre)) hdist
    linarith

lemma continuous_truncatedLogC_left (T : ℝ) (y : ℝ) :
    Continuous (fun z => truncatedLogC T z y) := by
  apply Continuous.log (continuous_const.max
    ((continuous_id.sub continuous_const).norm))
  intro z
  exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _))


lemma ae_quantile_ne {t F : ℝ → ℝ} {a b L : ℝ} {z : ℝ}
    (h : CdfQuantileSpec t F (Set.Icc a b) L)
    (_honto : ∀ x ∈ Set.Icc a b, ∃ u ∈ Set.Icc (0 : ℝ) 1, t u = x) :
    ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), z ≠ t u := by
  by_cases hz : ∃ c ∈ Set.Icc (0 : ℝ) 1, t c = z
  · obtain ⟨c, hc, hcz⟩ := hz
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      Measure.ae_ne (volume.restrict (Set.Icc (0 : ℝ) 1)) c] with u hu huc
    intro heq
    apply huc
    apply h.injOn hu hc
    rw [hcz]
    exact heq.symm
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    intro heq
    exact hz ⟨u, hu, heq.symm⟩

/-- Complex truncation package, using the real result as a dominating bound. -/
lemma truncation_package_plate_complex {t F : ℝ → ℝ} {a b L T : ℝ} {z : ℂ}
    (h : CdfQuantileSpec t F (Set.Icc a b) L) (hab : a ≤ b)
    (ht0 : t 0 = a) (ht1 : t 1 = b)
    (honto : ∀ x ∈ Set.Icc a b, ∃ u ∈ Set.Icc (0 : ℝ) 1, t u = x) :
    IntegrableOn (fun u => logNormErrorC T z (t u)) (Set.Icc 0 1) ∧
      (∫ u in (0 : ℝ)..1, truncatedLogC T z (t u)) =
        (∫ u in (0 : ℝ)..1, Real.log ‖z - (t u : ℂ)‖) +
          ∫ u in Set.Icc (0 : ℝ) 1, logNormErrorC T z (t u) ∧
      (∫ u in Set.Icc (0 : ℝ) 1, logNormErrorC T z (t u)) ≤
        4 * L * Real.exp (-T / 2) := by
  have htμ : AEMeasurable t (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Icc h.hmono
  have hsub : AEMeasurable (fun u => z - (t u : ℂ)) (volume.restrict (Set.Icc 0 1)) :=
    aemeasurable_const.sub (Complex.measurable_ofReal.comp_aemeasurable htμ)
  have htr_meas : AEMeasurable (fun u => truncatedLogC T z (t u))
      (volume.restrict (Set.Icc 0 1)) :=
    (aemeasurable_const.max hsub.norm).log
  have hraw_meas : AEMeasurable (fun u => Real.log ‖z - (t u : ℂ)‖)
      (volume.restrict (Set.Icc 0 1)) := hsub.norm.log
  have htC : AEMeasurable (fun u => (t u : ℂ)) (volume.restrict (Set.Icc 0 1)) :=
    Complex.measurable_ofReal.comp_aemeasurable htμ
  have hset_eq : NullMeasurableSet {u : ℝ | z = (t u : ℂ)}
      (volume.restrict (Set.Icc 0 1)) :=
    nullMeasurableSet_eq_fun aemeasurable_const htC
  have herr_meas : AEMeasurable (fun u => logNormErrorC T z (t u))
      (volume.restrict (Set.Icc 0 1)) := by
    have hi := (htr_meas.sub hraw_meas).indicator₀ hset_eq.compl
    have heq : (fun u => logNormErrorC T z (t u)) =
        {u : ℝ | z ≠ (t u : ℂ)}.indicator
          (fun u => truncatedLogC T z (t u) - Real.log ‖z - (t u : ℂ)‖) := by
      funext u
      simp [logNormErrorC, Set.indicator_apply]
    rw [heq]
    exact hi
  obtain ⟨herrR, hidR, hboundR⟩ := truncation_package_plate h hab ht0 ht1 honto
    (T := T) (z := z.re)
  have hle : ∀ᵐ u ∂(volume.restrict (Set.Icc 0 1)),
      logNormErrorC T z (t u) ≤ logTruncationError T z.re (t u) := by
    filter_upwards [ae_quantile_ne h honto (z := z.re)] with u hune
    exact logNormErrorC_le_real hune
  have herr : IntegrableOn (fun u => logNormErrorC T z (t u)) (Set.Icc 0 1) :=
    herrR.mono' herr_meas.aestronglyMeasurable (hle.mono fun u hu =>
      (Real.norm_of_nonneg (logNormErrorC_nonneg _ _ _)).le.trans hu)
  have htr : IntegrableOn (fun u => truncatedLogC T z (t u)) (Set.Icc 0 1) := by
    let M : ℝ := max (-a) b
    let D : ℝ := max (‖z‖ + M) (Real.exp (-T))
    apply (integrable_const (|T| + |Real.log D|)).mono' htr_meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have htmem : t u ∈ Set.Icc a b := by
      constructor
      · rw [← ht0]
        exact h.hmono (by norm_num) hu hu.1
      · rw [← ht1]
        exact h.hmono hu (by norm_num) hu.2
    have htabs : |t u| ≤ M := by
      apply abs_le.mpr
      constructor
      · have hma : -M ≤ a := by
          have : -a ≤ M := le_max_left _ _
          dsimp [M] at *
          linarith
        exact hma.trans htmem.1
      · exact htmem.2.trans (le_max_right _ _)
    have hdist : ‖z - (t u : ℂ)‖ ≤ D := by
      have htri : ‖z - (t u : ℂ)‖ ≤ ‖z‖ + ‖(t u : ℂ)‖ := norm_sub_le _ _
      have hnorm : ‖(t u : ℂ)‖ = |t u| := by simp [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm] at htri
      exact htri.trans ((add_le_add_right htabs ‖z‖).trans (le_max_left _ _))
    have hmax : max (Real.exp (-T)) ‖z - (t u : ℂ)‖ ≤ D :=
      max_le (le_max_right _ _) hdist
    have hlog : truncatedLogC T z (t u) ≤ Real.log D :=
      Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)) hmax
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hlow : -T ≤ truncatedLogC T z (t u) := by
        have hh := Real.log_le_log (Real.exp_pos (-T))
          (le_max_left (Real.exp (-T)) ‖z - (t u : ℂ)‖)
        simpa [truncatedLogC] using hh
      have hT : -|T| ≤ -T := neg_le_neg (le_abs_self T)
      have hD : -|Real.log D| ≤ 0 := neg_nonpos.mpr (abs_nonneg _)
      linarith
    · exact hlog.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg T)))
  have hraw : IntegrableOn (fun u => Real.log ‖z - (t u : ℂ)‖) (Set.Icc 0 1) := by
    apply (htr.sub herr).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_quantile_ne h honto (z := z.re)] with u hu hune
    have hz : z ≠ (t u : ℂ) := by
      intro heq
      have hr := congrArg Complex.re heq
      simp at hr
      exact hune hr
    change truncatedLogC T z (t u) - logNormErrorC T z (t u) = Real.log ‖z - (t u : ℂ)‖
    rw [logNormErrorC_of_ne hz]
    ring
  have hset : (∫ u in Set.Icc (0 : ℝ) 1, truncatedLogC T z (t u)) =
      (∫ u in Set.Icc (0 : ℝ) 1, Real.log ‖z - (t u : ℂ)‖) +
        ∫ u in Set.Icc (0 : ℝ) 1, logNormErrorC T z (t u) := by
    rw [← integral_add hraw herr]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_quantile_ne h honto (z := z.re)] with u hu hune
    have hz : z ≠ (t u : ℂ) := by
      intro heq
      have hr := congrArg Complex.re heq
      simp at hr
      exact hune hr
    exact truncatedLogC_eq_log_add_error_of_ne hz
  have hbound : (∫ u in Set.Icc (0 : ℝ) 1, logNormErrorC T z (t u)) ≤
      ∫ u in Set.Icc (0 : ℝ) 1, logTruncationError T z.re (t u) :=
    integral_mono_ae herr herrR hle
  exact ⟨herr, by
    simpa only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      ← integral_Icc_eq_integral_Ioc] using hset, hbound.trans hboundR⟩

/-- Truncated complex-norm potentials are continuous on `ℂ`. -/
lemma continuous_truncated_potential_plate_complex {t F : ℝ → ℝ} {a b L T : ℝ}
    (h : CdfQuantileSpec t F (Set.Icc a b) L)
    (ht0 : t 0 = a) (ht1 : t 1 = b) :
    Continuous (fun z : ℂ => ∫ u in (0 : ℝ)..1, truncatedLogC T z (t u)) := by
  rw [continuous_iff_continuousAt]
  intro z0
  let M : ℝ := max (-a) b
  let D : ℝ := max (‖z0‖ + M + 1) (Real.exp (-T))
  have htbound : ∀ u ∈ Set.Icc (0 : ℝ) 1, |t u| ≤ M := by
    intro u hu
    have hm : t u ∈ Set.Icc a b := by
      constructor
      · rw [← ht0]
        exact h.hmono (by norm_num) hu hu.1
      · rw [← ht1]
        exact h.hmono hu (by norm_num) hu.2
    apply abs_le.mpr
    constructor
    · have hma : -M ≤ a := by
        have : -a ≤ M := le_max_left _ _
        dsimp [M] at *
        linarith
      exact hma.trans hm.1
    · exact hm.2.trans (le_max_right _ _)
  have hF_meas : ∀ᶠ z : ℂ in 𝓝 z0,
      AEStronglyMeasurable (fun u => truncatedLogC T z (t u))
        (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    apply Eventually.of_forall
    intro z
    have htμ : AEMeasurable t (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
      aemeasurable_restrict_of_monotoneOn measurableSet_uIoc
        (h.hmono.mono Set.uIoc_subset_uIcc)
    have hd : AEMeasurable (fun u => z - (t u : ℂ)) (volume.restrict (Set.uIoc 0 1)) :=
      aemeasurable_const.sub (Complex.measurable_ofReal.comp_aemeasurable htμ)
    exact ((aemeasurable_const.max hd.norm).log).aestronglyMeasurable
  have h_bound : ∀ᶠ z : ℂ in 𝓝 z0,
      ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
        ‖truncatedLogC T z (t u)‖ ≤ |T| + |Real.log D| := by
    filter_upwards [Metric.ball_mem_nhds z0 (show (0 : ℝ) < 1 by norm_num)] with z hz
    filter_upwards [] with u
    intro hu
    have huM := htbound u (Set.uIoc_subset_uIcc hu)
    have hzz0 : ‖z - z0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzabs : ‖z‖ ≤ ‖z0‖ + 1 := by
      have ht := norm_sub_le z z0
      have heq : z = (z - z0) + z0 := by ring
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith)
    have hdist : ‖z - (t u : ℂ)‖ ≤ D := by
      have htri : ‖z - (t u : ℂ)‖ ≤ ‖z‖ + ‖(t u : ℂ)‖ := norm_sub_le _ _
      have hnorm : ‖(t u : ℂ)‖ = |t u| := by simp [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm] at htri
      have hsum : ‖z‖ + |t u| ≤ ‖z0‖ + M + 1 := by linarith
      exact htri.trans (hsum.trans (le_max_left _ _))
    have hmax : max (Real.exp (-T)) ‖z - (t u : ℂ)‖ ≤ D :=
      max_le (le_max_right _ _) hdist
    have hlog : truncatedLogC T z (t u) ≤ Real.log D :=
      Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)) hmax
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hlow : -T ≤ truncatedLogC T z (t u) := by
        have hh := Real.log_le_log (Real.exp_pos (-T))
          (le_max_left (Real.exp (-T)) ‖z - (t u : ℂ)‖)
        simpa [truncatedLogC] using hh
      have hT : -|T| ≤ -T := neg_le_neg (le_abs_self T)
      have hD : -|Real.log D| ≤ 0 := neg_nonpos.mpr (abs_nonneg _)
      linarith
    · exact hlog.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg T)))
  have h_cont : ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      ContinuousAt (fun z => truncatedLogC T z (t u)) z0 := by
    filter_upwards [] with u
    intro hu
    exact (continuous_truncatedLogC_left T (t u)).continuousAt
  exact intervalIntegral.continuousAt_of_dominated_interval
    hF_meas h_bound intervalIntegrable_const h_cont

/-- Raw complex-norm potentials are continuous on `ℂ`. -/
theorem continuous_raw_potential_plate_complex {t F : ℝ → ℝ} {a b L : ℝ}
    (h : CdfQuantileSpec t F (Set.Icc a b) L) (hab : a ≤ b)
    (ht0 : t 0 = a) (ht1 : t 1 = b)
    (honto : ∀ x ∈ Set.Icc a b, ∃ u ∈ Set.Icc (0 : ℝ) 1, t u = x) :
    Continuous (fun z : ℂ => ∫ u in (0 : ℝ)..1, Real.log ‖z - (t u : ℂ)‖) := by
  rw [continuous_iff_continuousAt]
  intro z0
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tendsto_truncation_tail L) (ε / 3) hε3)
  have hTail : 4 * L * Real.exp (-N / 2) < ε / 3 := by
    have hN0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.hL)
      (Real.exp_pos _).le)] at hN0
    exact hN0
  have htrcont := (continuous_truncated_potential_plate_complex (T := N) h ht0 ht1).continuousAt (x := z0)
  obtain ⟨δ, hδ, hδprop⟩ := Metric.continuousAt_iff.mp htrcont (ε / 3) hε3
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  obtain ⟨herr, hid, hbound⟩ := truncation_package_plate_complex h hab ht0 ht1 honto (T := N) (z := z)
  have hnon : 0 ≤ ∫ u in Set.Icc (0 : ℝ) 1, logNormErrorC N z (t u) :=
    integral_nonneg_of_ae (Eventually.of_forall fun _ => logNormErrorC_nonneg _ _ _)
  have herr : dist (∫ u in (0 : ℝ)..1, truncatedLogC N z (t u))
      (∫ u in (0 : ℝ)..1, Real.log ‖z - (t u : ℂ)‖) < ε / 3 := by
    rw [Real.dist_eq, hid]
    have heq : (∫ u in (0 : ℝ)..1, Real.log ‖z - (t u : ℂ)‖) +
        (∫ u in Set.Icc (0 : ℝ) 1, logNormErrorC N z (t u)) -
        (∫ u in (0 : ℝ)..1, Real.log ‖z - (t u : ℂ)‖) =
          ∫ u in Set.Icc (0 : ℝ) 1, logNormErrorC N z (t u) := by ring
    rw [heq, abs_of_nonneg hnon]
    exact hbound.trans_lt hTail
  obtain ⟨herr0, hid0, hbound0⟩ := truncation_package_plate_complex h hab ht0 ht1 honto
    (T := N) (z := z0)
  have hnon0 : 0 ≤ ∫ u in Set.Icc (0 : ℝ) 1, logNormErrorC N z0 (t u) :=
    integral_nonneg_of_ae (Eventually.of_forall fun _ => logNormErrorC_nonneg _ _ _)
  have herr0 : dist (∫ u in (0 : ℝ)..1, truncatedLogC N z0 (t u))
      (∫ u in (0 : ℝ)..1, Real.log ‖z0 - (t u : ℂ)‖) < ε / 3 := by
    rw [Real.dist_eq, hid0]
    have heq : (∫ u in (0 : ℝ)..1, Real.log ‖z0 - (t u : ℂ)‖) +
        (∫ u in Set.Icc (0 : ℝ) 1, logNormErrorC N z0 (t u)) -
        (∫ u in (0 : ℝ)..1, Real.log ‖z0 - (t u : ℂ)‖) =
          ∫ u in Set.Icc (0 : ℝ) 1, logNormErrorC N z0 (t u) := by ring
    rw [heq, abs_of_nonneg hnon0]
    exact hbound0.trans_lt hTail
  have herr' : dist (∫ u in (0 : ℝ)..1, Real.log ‖z - (t u : ℂ)‖)
      (∫ u in (0 : ℝ)..1, truncatedLogC N z (t u)) < ε / 3 := by
    rw [dist_comm]
    exact herr
  have hmid := hδprop hz
  have htri1 := dist_triangle (∫ u in (0 : ℝ)..1, Real.log ‖z - (t u : ℂ)‖)
    (∫ u in (0 : ℝ)..1, truncatedLogC N z (t u))
    (∫ u in (0 : ℝ)..1, Real.log ‖z0 - (t u : ℂ)‖)
  have htri2 := dist_triangle (∫ u in (0 : ℝ)..1, truncatedLogC N z (t u))
    (∫ u in (0 : ℝ)..1, truncatedLogC N z0 (t u))
    (∫ u in (0 : ℝ)..1, Real.log ‖z0 - (t u : ℂ)‖)
  linarith

end CD005Quantile

#print axioms CD005Quantile.continuous_raw_potential_plate_complex
