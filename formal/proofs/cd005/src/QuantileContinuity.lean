import CondenserUniform
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Quantile

lemma CdfQuantileSpec.injOn {t F : ℝ → ℝ} {K : Set ℝ} {L : ℝ}
    (h : CdfQuantileSpec t F K L) : Set.InjOn t (Set.Icc 0 1) := by
  intro u hu v hv heq
  have hm := h.modulus hv u hu
  rw [heq, sub_self, abs_zero, Real.sqrt_zero, mul_zero] at hm
  have huv : u - v = 0 := abs_eq_zero.mp (le_antisymm hm (abs_nonneg _))
  exact sub_eq_zero.mp huv

lemma logTruncationError_le_of_distance {T z w y : ℝ}
    (hw : w ≠ y) (hd : |w - y| ≤ |z - y|) :
    logTruncationError T z y ≤ logTruncationError T w y := by
  have hwpos : 0 < |w - y| := abs_pos.mpr (sub_ne_zero.mpr hw)
  have hzsub : z - y ≠ 0 := by
    intro h0
    have hd0 : |w - y| ≤ 0 := by simpa [h0] using hd
    have hw0 : w - y = 0 := abs_eq_zero.mp (le_antisymm hd0 (abs_nonneg _))
    exact hw (sub_eq_zero.mp hw0)
  have hz : z ≠ y := sub_ne_zero.mp hzsub
  by_cases hzT : Real.exp (-T) ≤ |z - y|
  · rw [logTruncationError_of_dist_ge hz hzT]
    exact logTruncationError_nonneg _ _ _
  · have hzT' : |z - y| < Real.exp (-T) := lt_of_not_ge hzT
    have hwT : |w - y| < Real.exp (-T) := hd.trans_lt hzT'
    rw [logTruncationError_of_dist_lt hz hzT', logTruncationError_of_dist_lt hw hwT]
    have hlog := Real.log_le_log hwpos hd
    linarith

lemma integrableOn_logDistance_of_right {t : ℝ → ℝ} {z : ℝ}
    (ht : MonotoneOn t (Set.Icc 0 1)) (hz : ∀ u ∈ Set.Icc (0 : ℝ) 1, t u < z) :
    IntegrableOn (fun u => Real.log |z - t u|) (Set.Icc 0 1) := by
  have hanti := logDistance_comp_antitone ht hz
  have hi : IntervalIntegrable (fun u => Real.log |z - t u|) volume 0 1 := by
    apply AntitoneOn.intervalIntegrable
    simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hanti
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hi

lemma integrableOn_logDistance_of_left {t : ℝ → ℝ} {z : ℝ}
    (ht : MonotoneOn t (Set.Icc 0 1)) (hz : ∀ u ∈ Set.Icc (0 : ℝ) 1, z < t u) :
    IntegrableOn (fun u => Real.log |z - t u|) (Set.Icc 0 1) := by
  have hmono : MonotoneOn (fun u => Real.log |z - t u|) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have hzx : z < t x := hz x hx
    have hzy : z < t y := hz y hy
    have habs : |z - t x| ≤ |z - t y| := by
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith [ht hx hy hxy]
    exact Real.log_le_log (abs_pos.mpr (by linarith)) habs
  have hi : IntervalIntegrable (fun u => Real.log |z - t u|) volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hmono
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hi

lemma integrableOn_truncatedLog_of_right {t : ℝ → ℝ} {T z : ℝ}
    (ht : MonotoneOn t (Set.Icc 0 1)) (hz : ∀ u ∈ Set.Icc (0 : ℝ) 1, t u ≤ z) :
    IntegrableOn (fun u => truncatedLog T z (t u)) (Set.Icc 0 1) := by
  have hanti : AntitoneOn (fun u => truncatedLog T z (t u)) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    exact truncatedLog_antitoneOn_Iic T z (hz x hx) (hz y hy) (ht hx hy hxy)
  have hi : IntervalIntegrable (fun u => truncatedLog T z (t u)) volume 0 1 := by
    apply AntitoneOn.intervalIntegrable
    simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hanti
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hi

lemma integrableOn_truncatedLog_of_left {t : ℝ → ℝ} {T z : ℝ}
    (ht : MonotoneOn t (Set.Icc 0 1)) (hz : ∀ u ∈ Set.Icc (0 : ℝ) 1, z ≤ t u) :
    IntegrableOn (fun u => truncatedLog T z (t u)) (Set.Icc 0 1) := by
  have hmono : MonotoneOn (fun u => truncatedLog T z (t u)) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    exact truncatedLog_monotoneOn_Ici T z (hz x hx) (hz y hy) (ht hx hy hxy)
  have hi : IntervalIntegrable (fun u => truncatedLog T z (t u)) volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hmono
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hi

lemma integral_truncatedLog_eq_add_error_of_ne {t : ℝ → ℝ} {T z : ℝ}
    (hz : ∀ u ∈ Set.Icc (0 : ℝ) 1, z ≠ t u)
    (htr : IntegrableOn (fun u => truncatedLog T z (t u)) (Set.Icc 0 1))
    (hraw : IntegrableOn (fun u => Real.log |z - t u|) (Set.Icc 0 1)) :
    IntegrableOn (fun u => logTruncationError T z (t u)) (Set.Icc 0 1) ∧
      (∫ x in (0 : ℝ)..1, truncatedLog T z (t x)) =
        (∫ x in (0 : ℝ)..1, Real.log |z - t x|) +
          ∫ x in Set.Icc (0 : ℝ) 1, logTruncationError T z (t x) := by
  have herr : IntegrableOn (fun u => logTruncationError T z (t u)) (Set.Icc 0 1) := by
    apply (htr.sub hraw).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    change truncatedLog T z (t u) - Real.log |z - t u| = logTruncationError T z (t u)
    have hie := truncatedLog_eq_log_add_error_of_ne (T := T) (hz u hu)
    linarith
  have hset : (∫ u in Set.Icc (0 : ℝ) 1, truncatedLog T z (t u)) =
      (∫ u in Set.Icc (0 : ℝ) 1, Real.log |z - t u|) +
        ∫ u in Set.Icc (0 : ℝ) 1, logTruncationError T z (t u) := by
    rw [← integral_add hraw herr]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact truncatedLog_eq_log_add_error_of_ne (hz u hu)
  exact ⟨herr, by
    simpa only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      ← integral_Icc_eq_integral_Ioc] using hset⟩

lemma integral_truncationError_nonneg {t : ℝ → ℝ} {T z : ℝ} :
    0 ≤ ∫ u in Set.Icc (0 : ℝ) 1, logTruncationError T z (t u) :=
  integral_nonneg_of_ae (Eventually.of_forall fun _ => logTruncationError_nonneg _ _ _)

/-- Uniform truncation package on a single closed plate. -/
lemma truncation_package_plate {t F : ℝ → ℝ} {a b L T z : ℝ}
    (h : CdfQuantileSpec t F (Set.Icc a b) L) (_hab : a ≤ b)
    (ht0 : t 0 = a) (ht1 : t 1 = b)
    (honto : ∀ x ∈ Set.Icc a b, ∃ u ∈ Set.Icc (0 : ℝ) 1, t u = x) :
    IntegrableOn (fun u => logTruncationError T z (t u)) (Set.Icc 0 1) ∧
      (∫ x in (0 : ℝ)..1, truncatedLog T z (t x)) =
        (∫ x in (0 : ℝ)..1, Real.log |z - t x|) +
          ∫ x in Set.Icc (0 : ℝ) 1, logTruncationError T z (t x) ∧
      (∫ x in Set.Icc (0 : ℝ) 1, logTruncationError T z (t x)) ≤
        4 * L * Real.exp (-T / 2) := by
  have htmem : ∀ u ∈ Set.Icc (0 : ℝ) 1, t u ∈ Set.Icc a b := by
    intro u hu
    constructor
    · rw [← ht0]
      exact h.hmono (by norm_num) hu hu.1
    · rw [← ht1]
      exact h.hmono hu (by norm_num) hu.2
  rcases lt_or_ge z a with hza | hza
  · have hzleft : ∀ u ∈ Set.Icc (0 : ℝ) 1, z < t u := by
      intro u hu
      exact lt_of_lt_of_le hza (htmem u hu).1
    have hzle : ∀ u ∈ Set.Icc (0 : ℝ) 1, z ≤ t u := fun u hu => (hzleft u hu).le
    have htr := integrableOn_truncatedLog_of_left (T := T) h.hmono hzle
    have hraw := integrableOn_logDistance_of_left h.hmono hzleft
    have hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, z ≠ t u := by
      intro u hu
      exact ne_of_lt (hzleft u hu)
    obtain ⟨herr, hid⟩ := integral_truncatedLog_eq_add_error_of_ne hne htr hraw
    have herr0 : IntegrableOn (fun u => logTruncationError T a (t u)) (Set.Icc 0 1) := by
      simpa only [ht0] using
        (integrableOn_logTruncationError_and_integral_le (t := t) (c := 0) (T := T)
          h.hL h.hmono (h.modulus (by norm_num))).1
    have hle : (∫ u in Set.Icc (0 : ℝ) 1, logTruncationError T z (t u)) ≤
        ∫ u in Set.Icc (0 : ℝ) 1, logTruncationError T a (t u) := by
      apply integral_mono_ae herr herr0
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        Measure.ae_ne (volume.restrict (Set.Icc (0 : ℝ) 1)) 0] with u hu hu0
      have htne : t 0 ≠ t u := by
        intro heq
        have heq0 : (0 : ℝ) = u := h.injOn (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) hu heq
        exact hu0 heq0.symm
      rw [← ht0]
      apply logTruncationError_le_of_distance (T := T) (z := z) (w := t 0) (y := t u) htne
      have hzu := hzleft u hu
      have h0u : a ≤ t u := (htmem u hu).1
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    have hbound := (integrableOn_logTruncationError_and_integral_le
      (t := t) (c := 0) (T := T) h.hL h.hmono (h.modulus (by norm_num))).2
    have hbound' : (∫ u in Set.Icc (0 : ℝ) 1, logTruncationError T a (t u)) ≤
        4 * L * Real.exp (-T / 2) := by simpa only [ht0] using hbound
    exact ⟨herr, hid, hle.trans hbound'⟩
  · by_cases hzb : z ≤ b
    · obtain ⟨c, hc, hcz⟩ := honto z ⟨hza, hzb⟩
      subst z
      have hp := integrableOn_logTruncationError_and_integral_le
        (t := t) (c := c) (T := T) h.hL h.hmono (h.modulus hc)
      exact ⟨hp.1, integral_truncatedLog_eq_add_error hc h.hmono h.hL (h.modulus hc), hp.2⟩
    · have hzb : b < z := lt_of_not_ge hzb
      have hzright : ∀ u ∈ Set.Icc (0 : ℝ) 1, t u < z := by
        intro u hu
        exact lt_of_le_of_lt (htmem u hu).2 hzb
      have hzle : ∀ u ∈ Set.Icc (0 : ℝ) 1, t u ≤ z := fun u hu => (hzright u hu).le
      have htr := integrableOn_truncatedLog_of_right (T := T) h.hmono hzle
      have hraw := integrableOn_logDistance_of_right h.hmono hzright
      have hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, z ≠ t u := by
        intro u hu
        exact (ne_of_lt (hzright u hu)).symm
      obtain ⟨herr, hid⟩ := integral_truncatedLog_eq_add_error_of_ne hne htr hraw
      have herr1 : IntegrableOn (fun u => logTruncationError T b (t u)) (Set.Icc 0 1) := by
        simpa only [ht1] using
          (integrableOn_logTruncationError_and_integral_le (t := t) (c := 1) (T := T)
            h.hL h.hmono (h.modulus (by norm_num))).1
      have hle : (∫ u in Set.Icc (0 : ℝ) 1, logTruncationError T z (t u)) ≤
          ∫ u in Set.Icc (0 : ℝ) 1, logTruncationError T b (t u) := by
        apply integral_mono_ae herr herr1
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          Measure.ae_ne (volume.restrict (Set.Icc (0 : ℝ) 1)) 1] with u hu hu1
        have htne : t 1 ≠ t u := by
          intro heq
          have heq1 : (1 : ℝ) = u := h.injOn (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) hu heq
          exact hu1 heq1.symm
        rw [← ht1]
        apply logTruncationError_le_of_distance (T := T) (z := z) (w := t 1) (y := t u) htne
        have hzu := hzright u hu
        have h1u : t u ≤ b := (htmem u hu).2
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      have hbound := (integrableOn_logTruncationError_and_integral_le
        (t := t) (c := 1) (T := T) h.hL h.hmono (h.modulus (by norm_num))).2
      have hbound' : (∫ u in Set.Icc (0 : ℝ) 1, logTruncationError T b (t u)) ≤
          4 * L * Real.exp (-T / 2) := by simpa only [ht1] using hbound
      exact ⟨herr, hid, hle.trans hbound'⟩


lemma continuous_truncatedLog_left (T y : ℝ) :
    Continuous (fun z => truncatedLog T z y) := by
  apply Continuous.log (continuous_const.max ((continuous_id.sub continuous_const).abs))
  intro z
  exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _))

/-- Truncated single-plate potentials are continuous on the whole real line. -/
lemma continuous_truncated_potential_plate {t F : ℝ → ℝ} {a b L T : ℝ}
    (h : CdfQuantileSpec t F (Set.Icc a b) L)
    (ht0 : t 0 = a) (ht1 : t 1 = b) :
    Continuous (fun z => ∫ u in (0 : ℝ)..1, truncatedLog T z (t u)) := by
  rw [continuous_iff_continuousAt]
  intro z0
  let M : ℝ := max (-a) b
  let D : ℝ := max (|z0| + M + 1) (Real.exp (-T))
  have htmem : ∀ u ∈ Set.Icc (0 : ℝ) 1, t u ∈ Set.Icc a b := by
    intro u hu
    constructor
    · rw [← ht0]
      exact h.hmono (by norm_num) hu hu.1
    · rw [← ht1]
      exact h.hmono hu (by norm_num) hu.2
  have htbound : ∀ u ∈ Set.Icc (0 : ℝ) 1, |t u| ≤ M := by
    intro u hu
    have hm := htmem u hu
    apply abs_le.mpr
    constructor
    · dsimp [M]
      have hma : -M ≤ a := by
        have : -a ≤ M := le_max_left _ _
        linarith
      exact hma.trans hm.1
    · exact hm.2.trans (le_max_right _ _)
  have hF_meas : ∀ᶠ z : ℝ in 𝓝 z0,
      AEStronglyMeasurable (fun u => truncatedLog T z (t u))
        (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    apply Eventually.of_forall
    intro z
    have htμ : AEMeasurable t (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
      aemeasurable_restrict_of_monotoneOn measurableSet_uIoc
        (h.hmono.mono Set.uIoc_subset_uIcc)
    have hd : AEMeasurable (fun u => z - t u) (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
      aemeasurable_const.sub htμ
    exact ((aemeasurable_const.max (continuous_abs.measurable.comp_aemeasurable hd)).log).aestronglyMeasurable
  have h_bound : ∀ᶠ z : ℝ in 𝓝 z0,
      ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
        ‖truncatedLog T z (t u)‖ ≤ |T| + |Real.log D| := by
    filter_upwards [Metric.ball_mem_nhds z0 (show (0 : ℝ) < 1 by norm_num)] with z hz
    filter_upwards [] with u
    intro hu
    have huM := htbound u (Set.uIoc_subset_uIcc hu)
    have hzz0 : |z - z0| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hz
    have hzabs : |z| ≤ |z0| + 1 := by
      have ht := abs_sub_le z z0 0
      simp only [sub_zero] at ht
      linarith
    have hdist : |z - t u| ≤ D := by
      have htri : |z - t u| ≤ |z| + |t u| := by
        simpa using abs_sub_le z 0 (t u)
      have hsum : |z| + |t u| ≤ |z0| + M + 1 := by linarith
      exact htri.trans (hsum.trans (le_max_left _ _))
    have hmax : max (Real.exp (-T)) |z - t u| ≤ D :=
      max_le (le_max_right _ _) hdist
    have hlog : truncatedLog T z (t u) ≤ Real.log D := by
      apply Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)) hmax
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hlow := neg_le_truncatedLog T z (t u)
      have hT : -|T| ≤ -T := neg_le_neg (le_abs_self T)
      have hD : -|Real.log D| ≤ 0 := neg_nonpos.mpr (abs_nonneg _)
      linarith
    · exact hlog.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg T)))
  have h_cont : ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      ContinuousAt (fun z => truncatedLog T z (t u)) z0 := by
    filter_upwards [] with u
    intro hu
    exact (continuous_truncatedLog_left T (t u)).continuousAt
  exact intervalIntegral.continuousAt_of_dominated_interval
    hF_meas h_bound intervalIntegrable_const h_cont


lemma dist_truncated_raw_potential_le {t F : ℝ → ℝ} {a b L T z : ℝ}
    (h : CdfQuantileSpec t F (Set.Icc a b) L) (hab : a ≤ b)
    (ht0 : t 0 = a) (ht1 : t 1 = b)
    (honto : ∀ x ∈ Set.Icc a b, ∃ u ∈ Set.Icc (0 : ℝ) 1, t u = x) :
    dist (∫ u in (0 : ℝ)..1, truncatedLog T z (t u))
      (∫ u in (0 : ℝ)..1, Real.log |z - t u|) ≤ 4 * L * Real.exp (-T / 2) := by
  obtain ⟨herr, hid, hbound⟩ := truncation_package_plate h hab ht0 ht1 honto (T := T) (z := z)
  have hnon := integral_truncationError_nonneg (t := t) (T := T) (z := z)
  rw [Real.dist_eq, hid]
  have heq : (∫ x in (0 : ℝ)..1, Real.log |z - t x|) +
        (∫ x in Set.Icc (0 : ℝ) 1, logTruncationError T z (t x)) -
      (∫ x in (0 : ℝ)..1, Real.log |z - t x|) =
        ∫ x in Set.Icc (0 : ℝ) 1, logTruncationError T z (t x) := by ring
  rw [heq, abs_of_nonneg hnon]
  exact hbound

lemma tendsto_truncation_tail (L : ℝ) :
    Tendsto (fun T : ℝ => 4 * L * Real.exp (-T / 2)) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun T : ℝ => T / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hhalf
  have hmul := Tendsto.const_mul (4 * L) hexp
  convert hmul using 1
  · funext T
    congr 2
    ring
  · simp

/-- Raw single-plate logarithmic potentials are continuous on `ℝ`. -/
theorem continuous_raw_potential_plate {t F : ℝ → ℝ} {a b L : ℝ}
    (h : CdfQuantileSpec t F (Set.Icc a b) L) (hab : a ≤ b)
    (ht0 : t 0 = a) (ht1 : t 1 = b)
    (honto : ∀ x ∈ Set.Icc a b, ∃ u ∈ Set.Icc (0 : ℝ) 1, t u = x) :
    Continuous (fun z => ∫ u in (0 : ℝ)..1, Real.log |z - t u|) := by
  rw [continuous_iff_continuousAt]
  intro z0
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tendsto_truncation_tail L) (ε / 3) hε3)
  have hTail : 4 * L * Real.exp (-N / 2) < ε / 3 := by
    have hN0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.hL) (Real.exp_pos _).le)] at hN0
    exact hN0
  have htrcont := (continuous_truncated_potential_plate (T := N) h ht0 ht1).continuousAt (x := z0)
  obtain ⟨δ, hδ, hδprop⟩ := Metric.continuousAt_iff.mp htrcont (ε / 3) hε3
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  have herrZ := dist_truncated_raw_potential_le h hab ht0 ht1 honto (T := N) (z := z)
  have herr0 := dist_truncated_raw_potential_le h hab ht0 ht1 honto (T := N) (z := z0)
  have herrZ' : dist (∫ u in (0 : ℝ)..1, Real.log |z - t u|)
      (∫ u in (0 : ℝ)..1, truncatedLog N z (t u)) < ε / 3 := by
    rw [dist_comm]
    exact herrZ.trans_lt hTail
  have herr0' : dist (∫ u in (0 : ℝ)..1, truncatedLog N z0 (t u))
      (∫ u in (0 : ℝ)..1, Real.log |z0 - t u|) < ε / 3 := herr0.trans_lt hTail
  have hmid := hδprop hz
  have htri1 := dist_triangle (∫ u in (0 : ℝ)..1, Real.log |z - t u|)
    (∫ u in (0 : ℝ)..1, truncatedLog N z (t u))
    (∫ u in (0 : ℝ)..1, Real.log |z0 - t u|)
  have htri2 := dist_triangle (∫ u in (0 : ℝ)..1, truncatedLog N z (t u))
    (∫ u in (0 : ℝ)..1, truncatedLog N z0 (t u))
    (∫ u in (0 : ℝ)..1, Real.log |z0 - t u|)
  linarith

end CD005Quantile

#print axioms CD005Quantile.truncation_package_plate
#print axioms CD005Quantile.continuous_truncated_potential_plate
#print axioms CD005Quantile.continuous_raw_potential_plate
