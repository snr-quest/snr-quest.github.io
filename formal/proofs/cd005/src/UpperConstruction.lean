import ResearchTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Fourier.AddCircle
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

open scoped Finset
open scoped ENNReal MeasureTheory Topology

open Set MeasureTheory Filter Measure

namespace MeasureTheory

section

variable {α R : Type*} [MeasurableSpace α] (μ : Measure α) [LinearOrder R]

theorem countable_meas_le_ne_meas_lt (g : α → R) :
    {t : R | μ {a : α | t ≤ g a} ≠ μ {a : α | t < g a}}.Countable := by
  -- the target set is contained in the set of points where the function `t ↦ μ {a : α | t ≤ g a}`
  -- jumps down on the right of `t`. This jump set is countable for any function.
  let F : R → ℝ≥0∞ := fun t ↦ μ {a : α | t ≤ g a}
  apply (countable_image_gt_image_Ioi F).mono
  intro t ht
  have : μ {a | t < g a} < μ {a | t ≤ g a} :=
    lt_of_le_of_ne (measure_mono (fun a ha ↦ le_of_lt ha)) (Ne.symm ht)
  exact ⟨μ {a | t < g a}, this, fun s hs ↦ by grw [hs]⟩

theorem meas_le_ae_eq_meas_lt {R : Type*} [LinearOrder R] [MeasurableSpace R]
    (ν : Measure R) [NullSingletonClass ν] (g : α → R) :
    (fun t => μ {a : α | t ≤ g a}) =ᵐ[ν] fun t => μ {a : α | t < g a} :=
  Set.Countable.measure_zero (countable_meas_le_ne_meas_lt μ g) _

end

/-! ### Layercake formula -/


section Layercake

variable {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : ℝ → ℝ}

/-- An auxiliary version of the layer cake formula (Cavalieri's principle, tail probability
formula), with a measurability assumption that would also essentially follow from the
integrability assumptions, and a sigma-finiteness assumption.

See `MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul` and
`MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul` for the main formulations of the layer
cake formula. -/
theorem lintegral_comp_eq_lintegral_meas_le_mul_of_measurable_of_sigmaFinite
    (μ : Measure α) [SFinite μ]
    (f_nn : 0 ≤ f) (f_mble : Measurable f)
    (g_intble : ∀ t > 0, IntervalIntegrable g volume 0 t) (g_mble : Measurable g)
    (g_nn : ∀ t > 0, 0 ≤ g t) :
    ∫⁻ ω, ENNReal.ofReal (∫ t in 0..f ω, g t) ∂μ =
      ∫⁻ t in Ioi 0, μ {a : α | t ≤ f a} * ENNReal.ofReal (g t) := by
  have g_intble' : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | h
    · simp [← h]
    · exact g_intble t h
  have integrand_eq : ∀ ω,
      ENNReal.ofReal (∫ t in 0..f ω, g t) = ∫⁻ t in Ioc 0 (f ω), ENNReal.ofReal (g t) := by
    intro ω
    have g_ae_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 (f ω))] g := by
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Ioc 0 (f ω)))]
        with x hx using g_nn x hx.1
    rw [← ofReal_integral_eq_lintegral_ofReal (g_intble' (f ω) (f_nn ω)).1 g_ae_nn]
    congr
    exact intervalIntegral.integral_of_le (f_nn ω)
  rw [lintegral_congr integrand_eq]
  simp_rw [← lintegral_indicator measurableSet_Ioc]
  rw [← lintegral_indicator measurableSet_Ioi, lintegral_lintegral_swap]
  · apply congr_arg
    funext s
    have aux₁ :
      (fun x => (Ioc 0 (f x)).indicator (fun t : ℝ => ENNReal.ofReal (g t)) s) = fun x =>
        ENNReal.ofReal (g s) * (Ioi (0 : ℝ)).indicator (fun _ => 1) s *
          (Ici s).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (f x) := by
      funext a
      by_cases h : s ∈ Ioc (0 : ℝ) (f a)
      · simp only [h, show s ∈ Ioi (0 : ℝ) from h.1, show f a ∈ Ici s from h.2, indicator_of_mem,
          mul_one]
      · have h_copy := h
        simp only [mem_Ioc, not_and, not_le] at h
        by_cases h' : 0 < s
        · simp only [h_copy, h h', indicator_of_notMem, not_false_iff, mem_Ici, not_le, mul_zero]
        · have : s ∉ Ioi (0 : ℝ) := h'
          simp only [this, h', indicator_of_notMem, not_false_iff, mul_zero,
            zero_mul, mem_Ioc, false_and]
    simp_rw [aux₁]
    rw [lintegral_const_mul']
    swap
    · apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      by_cases h : (0 : ℝ) < s <;> · simp [h]
    simp_rw [show
        (fun a => (Ici s).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (f a)) = fun a =>
          {a : α | s ≤ f a}.indicator (fun _ => 1) a
        by funext a; by_cases h : s ≤ f a <;> simp [h]]
    rw [lintegral_indicator₀]
    swap; · exact f_mble.nullMeasurable measurableSet_Ici
    rw [lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter, indicator_mul_left,
      mul_assoc,
      show
        (Ioi 0).indicator (fun _x : ℝ => (1 : ℝ≥0∞)) s * μ {a : α | s ≤ f a} =
          (Ioi 0).indicator (fun _x : ℝ => 1 * μ {a : α | s ≤ f a}) s
        by by_cases h : 0 < s <;> simp [h]]
    simp_rw [mul_comm _ (ENNReal.ofReal _), one_mul]
    rfl
  have aux₂ :
    (Function.uncurry fun (x : α) (y : ℝ) =>
        (Ioc 0 (f x)).indicator (fun t : ℝ => ENNReal.ofReal (g t)) y) =
      {p : α × ℝ | p.2 ∈ Ioc 0 (f p.1)}.indicator fun p => ENNReal.ofReal (g p.2) := by
    funext p
    cases p with | mk p_fst p_snd => ?_
    rw [Function.uncurry_apply_pair]
    by_cases h : p_snd ∈ Ioc 0 (f p_fst)
    · have h' : (p_fst, p_snd) ∈ {p : α × ℝ | p.snd ∈ Ioc 0 (f p.fst)} := h
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
    · have h' : (p_fst, p_snd) ∉ {p : α × ℝ | p.snd ∈ Ioc 0 (f p.fst)} := h
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  rw [aux₂]
  have mble₀ : MeasurableSet {p : α × ℝ | p.snd ∈ Ioc 0 (f p.fst)} := by
    simpa only [mem_univ, Pi.zero_apply, true_and] using
      measurableSet_region_between_oc measurable_zero f_mble MeasurableSet.univ
  exact (ENNReal.measurable_ofReal.comp (g_mble.comp measurable_snd)).aemeasurable.indicator₀
    mble₀.nullMeasurableSet

/-- An auxiliary version of the layer cake formula (Cavalieri's principle, tail probability
formula), with a measurability assumption that would also essentially follow from the
integrability assumptions.
Compared to `lintegral_comp_eq_lintegral_meas_le_mul_of_measurable_of_sigmaFinite`, we remove
the sigma-finite assumption.

See `MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul` and
`MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul` for the main formulations of the layer
cake formula. -/
theorem lintegral_comp_eq_lintegral_meas_le_mul_of_measurable (μ : Measure α)
    (f_nn : 0 ≤ f) (f_mble : Measurable f)
    (g_intble : ∀ t > 0, IntervalIntegrable g volume 0 t) (g_mble : Measurable g)
    (g_nn : ∀ t > 0, 0 ≤ g t) :
    ∫⁻ ω, ENNReal.ofReal (∫ t in 0..f ω, g t) ∂μ =
      ∫⁻ t in Ioi 0, μ {a : α | t ≤ f a} * ENNReal.ofReal (g t) := by
  /- We will reduce to the sigma-finite case, after excluding two easy cases where the result
  is more or less obvious. -/
  have f_nonneg : ∀ ω, 0 ≤ f ω := fun ω ↦ f_nn ω
  -- trivial case where `g` is ae zero. Then both integrals vanish.
  by_cases H1 : g =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0
  · have A : ∫⁻ ω, ENNReal.ofReal (∫ t in 0..f ω, g t) ∂μ = 0 := by
      have : ∀ ω, ∫ t in 0..f ω, g t = ∫ t in 0..f ω, 0 := by
        intro ω
        simp_rw [intervalIntegral.integral_of_le (f_nonneg ω)]
        apply integral_congr_ae
        exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self H1
      simp [this]
    have B : ∫⁻ t in Ioi 0, μ {a : α | t ≤ f a} * ENNReal.ofReal (g t) = 0 := by
      have : (fun t ↦ μ {a : α | t ≤ f a} * ENNReal.ofReal (g t))
        =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
          filter_upwards [H1] with t ht using by simp [ht]
      simp [lintegral_congr_ae this]
    rw [A, B]
  -- easy case where both sides are obviously infinite: for some `s`, one has
  -- `μ {a : α | s < f a} = ∞` and moreover `g` is not ae zero on `[0, s]`.
  by_cases! H2 : ∃ s > 0, 0 < ∫ t in 0..s, g t ∧ μ {a : α | s < f a} = ∞
  · rcases H2 with ⟨s, s_pos, hs, h's⟩
    rw [intervalIntegral.integral_of_le s_pos.le] at hs
    /- The first integral is infinite, as for `t ∈ [0, s]` one has `μ {a : α | t ≤ f a} = ∞`,
    and moreover the additional integral `g` is not uniformly zero. -/
    have A : ∫⁻ t in Ioi 0, μ {a : α | t ≤ f a} * ENNReal.ofReal (g t) = ∞ := by
      rw [eq_top_iff]
      calc
      ∞ = ∫⁻ t in Ioc 0 s, ∞ * ENNReal.ofReal (g t) := by
          have I_pos : ∫⁻ (a : ℝ) in Ioc 0 s, ENNReal.ofReal (g a) ≠ 0 := by
            rw [← ofReal_integral_eq_lintegral_ofReal (g_intble s s_pos).1]
            · simpa only [not_lt, ne_eq, ENNReal.ofReal_eq_zero, not_le] using hs
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using g_nn _ ht.1
          rw [lintegral_const_mul, ENNReal.top_mul I_pos]
          exact ENNReal.measurable_ofReal.comp g_mble
      _ ≤ ∫⁻ t in Ioc 0 s, μ {a : α | t ≤ f a} * ENNReal.ofReal (g t) := by
          apply setLIntegral_mono' measurableSet_Ioc (fun x hx ↦ ?_)
          rw [← h's]
          gcongr
          exact fun ha ↦ hx.2.trans (le_of_lt ha)
      _ ≤ ∫⁻ t in Ioi 0, μ {a : α | t ≤ f a} * ENNReal.ofReal (g t) :=
          lintegral_mono_set Ioc_subset_Ioi_self
    /- The second integral is infinite, as one integrates among other things on those `ω` where
    `f ω > s`: this is an infinite measure set, and on it the integrand is bounded below
    by `∫ t in 0..s, g t` which is positive. -/
    have B : ∫⁻ ω, ENNReal.ofReal (∫ t in 0..f ω, g t) ∂μ = ∞ := by
      rw [eq_top_iff]
      calc
      ∞ = ∫⁻ _ in {a | s < f a}, ENNReal.ofReal (∫ t in 0..s, g t) ∂μ := by
          simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
            h's]
          rw [ENNReal.mul_top]
          simpa [intervalIntegral.integral_of_le s_pos.le] using hs
      _ ≤ ∫⁻ ω in {a | s < f a}, ENNReal.ofReal (∫ t in 0..f ω, g t) ∂μ := by
          apply setLIntegral_mono' (measurableSet_lt measurable_const f_mble) (fun a ha ↦ ?_)
          apply ENNReal.ofReal_le_ofReal
          apply intervalIntegral.integral_mono_interval le_rfl s_pos.le (le_of_lt ha)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using g_nn _ ht.1
          · exact g_intble _ (s_pos.trans ha)
      _ ≤ ∫⁻ ω, ENNReal.ofReal (∫ t in 0..f ω, g t) ∂μ := setLIntegral_le_lintegral _ _
    rw [A, B]
  /- It remains to handle the interesting case, where `g` is not zero, but both integrals are
  not obviously infinite. Let `M` be the largest number such that `g = 0` on `[0, M]`. Then we
  may restrict `μ` to the points where `f ω > M` (as the other ones do not contribute to the
  integral). The restricted measure `ν` is sigma-finite, as `μ` gives finite measure to
  `{ω | f ω > a}` for any `a > M` (otherwise, we would be in the easy case above), so that
  one can write (a full measure subset of) the space as the countable union of the finite measure
  sets `{ω | f ω > uₙ}` for `uₙ` a sequence decreasing to `M`. Therefore,
  this case follows from the case where the measure is sigma-finite, applied to `ν`. -/
  have M_bdd : BddAbove {s : ℝ | g =ᵐ[volume.restrict (Ioc (0 : ℝ) s)] 0} := by
    contrapose H1
    have : ∀ (n : ℕ), g =ᵐ[volume.restrict (Ioc (0 : ℝ) n)] 0 := by
      intro n
      rcases not_bddAbove_iff.1 H1 n with ⟨s, hs, ns⟩
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ns.le) hs
    have Hg : g =ᵐ[volume.restrict (⋃ (n : ℕ), (Ioc (0 : ℝ) n))] 0 :=
      (ae_restrict_iUnion_iff _ _).2 this
    have : (⋃ (n : ℕ), (Ioc (0 : ℝ) n)) = Ioi 0 :=
      iUnion_Ioc_eq_Ioi_self_iff.2 (fun x _ ↦ exists_nat_ge x)
    rwa [this] at Hg
  -- let `M` be the largest number such that `g` vanishes ae on `(0, M]`.
  let M : ℝ := sSup {s : ℝ | g =ᵐ[volume.restrict (Ioc (0 : ℝ) s)] 0}
  have zero_mem : 0 ∈ {s : ℝ | g =ᵐ[volume.restrict (Ioc (0 : ℝ) s)] 0} := by simpa using! trivial
  have M_nonneg : 0 ≤ M := le_csSup M_bdd zero_mem
  -- Then the function `g` indeed vanishes ae on `(0, M]`.
  have hgM : g =ᵐ[volume.restrict (Ioc (0 : ℝ) M)] 0 := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    obtain ⟨u, -, uM, ulim⟩ : ∃ u, StrictMono u ∧ (∀ (n : ℕ), u n < M) ∧ Tendsto u atTop (𝓝 M) :=
      exists_seq_strictMono_tendsto M
    have I : ∀ n, g =ᵐ[volume.restrict (Ioc (0 : ℝ) (u n))] 0 := by
      intro n
      obtain ⟨s, hs, uns⟩ : ∃ s, g =ᵐ[Measure.restrict volume (Ioc 0 s)] 0 ∧ u n < s :=
        exists_lt_of_lt_csSup (Set.nonempty_of_mem zero_mem) (uM n)
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right uns.le) hs
    have : g =ᵐ[volume.restrict (⋃ n, Ioc (0 : ℝ) (u n))] 0 := (ae_restrict_iUnion_iff _ _).2 I
    apply ae_restrict_of_ae_restrict_of_subset _ this
    rintro x ⟨x_pos, xM⟩
    obtain ⟨n, hn⟩ : ∃ n, x < u n := ((tendsto_order.1 ulim).1 _ xM).exists
    exact mem_iUnion.2 ⟨n, ⟨x_pos, hn.le⟩⟩
  -- Let `ν` be the restriction of `μ` to those points where `f a > M`.
  let ν := μ.restrict {a : α | M < f a}
  -- This measure is sigma-finite (this is the whole point of the argument).
  have : SigmaFinite ν := by
    obtain ⟨u, -, uM, ulim⟩ : ∃ u, StrictAnti u ∧ (∀ (n : ℕ), M < u n) ∧ Tendsto u atTop (𝓝 M) :=
      exists_seq_strictAnti_tendsto M
    let s : ν.FiniteSpanningSetsIn univ :=
    { set := fun n ↦ {a | f a ≤ M} ∪ {a | u n < f a}
      set_mem := fun _ ↦ trivial
      finite := by
        intro n
        have I : ν {a | f a ≤ M} = 0 := by
          rw [Measure.restrict_apply (measurableSet_le f_mble measurable_const)]
          convert measure_empty (μ := μ)
          rw [← disjoint_iff_inter_eq_empty]
          exact disjoint_left.mpr (fun a ha ↦ by simpa using ha)
        have J : μ {a | u n < f a} < ∞ := by
          rw [lt_top_iff_ne_top]
          apply H2 _ (M_nonneg.trans_lt (uM n))
          by_contra H3
          rw [not_lt, intervalIntegral.integral_of_le (M_nonneg.trans (uM n).le)] at H3
          have g_nn_ae : ∀ᵐ t ∂(volume.restrict (Ioc 0 (u n))), 0 ≤ g t := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using g_nn _ hs.1
          have Ig : ∫ (t : ℝ) in Ioc 0 (u n), g t = 0 :=
            le_antisymm H3 (integral_nonneg_of_ae g_nn_ae)
          have J : ∀ᵐ t ∂(volume.restrict (Ioc 0 (u n))), g t = 0 :=
            (integral_eq_zero_iff_of_nonneg_ae g_nn_ae
              (g_intble (u n) (M_nonneg.trans_lt (uM n))).1).1 Ig
          have : u n ≤ M := le_csSup M_bdd J
          exact lt_irrefl _ (this.trans_lt (uM n))
        refine lt_of_le_of_lt (measure_union_le _ _) ?_
        rw [I, zero_add]
        apply lt_of_le_of_lt _ J
        exact restrict_le_self _
      spanning := by
        apply eq_univ_iff_forall.2 (fun a ↦ ?_)
        rcases le_or_gt (f a) M with ha | ha
        · exact mem_iUnion.2 ⟨0, Or.inl ha⟩
        · obtain ⟨n, hn⟩ : ∃ n, u n < f a := ((tendsto_order.1 ulim).2 _ ha).exists
          exact mem_iUnion.2 ⟨n, Or.inr hn⟩ }
    exact ⟨⟨s⟩⟩
  -- the first integrals with respect to `μ` and to `ν` coincide, as points with `f a ≤ M` are
  -- weighted by zero as `g` vanishes there.
  have A : ∫⁻ ω, ENNReal.ofReal (∫ t in 0..f ω, g t) ∂μ
         = ∫⁻ ω, ENNReal.ofReal (∫ t in 0..f ω, g t) ∂ν := by
    have meas : MeasurableSet {a | M < f a} := measurableSet_lt measurable_const f_mble
    have I : ∫⁻ ω in {a | M < f a}ᶜ, ENNReal.ofReal (∫ t in 0..f ω, g t) ∂μ
             = ∫⁻ _ in {a | M < f a}ᶜ, 0 ∂μ := by
      apply setLIntegral_congr_fun meas.compl (fun s hs ↦ ?_)
      have : ∫ (t : ℝ) in 0..f s, g t = ∫ (t : ℝ) in 0..f s, 0 := by
        simp_rw [intervalIntegral.integral_of_le (f_nonneg s)]
        apply integral_congr_ae
        apply ae_mono (restrict_mono ?_ le_rfl) hgM
        apply Ioc_subset_Ioc_right
        simpa using hs
      simp [this]
    simp only [lintegral_const, zero_mul] at I
    rw [← lintegral_add_compl _ meas, I, add_zero]
  -- the second integrals with respect to `μ` and to `ν` coincide, as points with `f a ≤ M` do not
  -- contribute to either integral since the weight `g` vanishes.
  have B : ∫⁻ t in Ioi 0, μ {a : α | t ≤ f a} * ENNReal.ofReal (g t)
           = ∫⁻ t in Ioi 0, ν {a : α | t ≤ f a} * ENNReal.ofReal (g t) := by
    have B1 : ∫⁻ t in Ioc 0 M, μ {a : α | t ≤ f a} * ENNReal.ofReal (g t)
         = ∫⁻ t in Ioc 0 M, ν {a : α | t ≤ f a} * ENNReal.ofReal (g t) := by
      apply lintegral_congr_ae
      filter_upwards [hgM] with t ht
      simp [ht]
    have B2 : ∫⁻ t in Ioi M, μ {a : α | t ≤ f a} * ENNReal.ofReal (g t)
              = ∫⁻ t in Ioi M, ν {a : α | t ≤ f a} * ENNReal.ofReal (g t) := by
      apply setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
      rw [Measure.restrict_apply (measurableSet_le measurable_const f_mble)]
      congr! 4 with a
      simpa using (mem_Ioi.1 ht).trans_le
    have I : Ioi (0 : ℝ) = Ioc (0 : ℝ) M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi M_nonneg).symm
    have J : Disjoint (Ioc 0 M) (Ioi M) := Ioc_disjoint_Ioi le_rfl
    rw [I, lintegral_union measurableSet_Ioi J, lintegral_union measurableSet_Ioi J, B1, B2]
  -- therefore, we may replace the integrals w.r.t. `μ` with integrals w.r.t. `ν`, and apply the
  -- result for sigma-finite measures.
  rw [A, B]
  exact lintegral_comp_eq_lintegral_meas_le_mul_of_measurable_of_sigmaFinite
    ν f_nn f_mble g_intble g_mble g_nn

/-- The layer cake formula / **Cavalieri's principle** / tail probability formula:

Let `f` be a non-negative measurable function on a measure space. Let `G` be an
increasing absolutely continuous function on the positive real line, vanishing at the origin,
with derivative `G' = g`. Then the integral of the composition `G ∘ f` can be written as
the integral over the positive real line of the "tail measures" `μ {ω | f(ω) ≥ t}` of `f`
weighted by `g`.

Roughly speaking, the statement is: `∫⁻ (G ∘ f) ∂μ = ∫⁻ t in 0..∞, g(t) * μ {ω | f(ω) ≥ t}`.

See `MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul` for a version with sets of the form
`{ω | f(ω) > t}` instead. -/
theorem lintegral_comp_eq_lintegral_meas_le_mul (μ : Measure α) (f_nn : 0 ≤ᵐ[μ] f)
    (f_mble : AEMeasurable f μ) (g_intble : ∀ t > 0, IntervalIntegrable g volume 0 t)
    (g_nn : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ g t) :
    ∫⁻ ω, ENNReal.ofReal (∫ t in 0..f ω, g t) ∂μ =
      ∫⁻ t in Ioi 0, μ {a : α | t ≤ f a} * ENNReal.ofReal (g t) := by
  obtain ⟨G, G_mble, G_nn, g_eq_G⟩ : ∃ G : ℝ → ℝ, Measurable G ∧ 0 ≤ G
      ∧ g =ᵐ[volume.restrict (Ioi 0)] G := by
    refine AEMeasurable.exists_measurable_nonneg ?_ g_nn
    exact aemeasurable_Ioi_of_forall_Ioc fun t ht => (g_intble t ht).1.1.aemeasurable
  have g_eq_G_on : ∀ t, g =ᵐ[volume.restrict (Ioc 0 t)] G := fun t =>
    ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) g_eq_G
  have G_intble : ∀ t > 0, IntervalIntegrable G volume 0 t := by
    refine fun t t_pos => ⟨(g_intble t t_pos).1.congr_fun_ae (g_eq_G_on t), ?_⟩
    rw [Ioc_eq_empty_of_le t_pos.lt.le]
    exact integrableOn_empty
  obtain ⟨F, F_mble, F_nn, f_eq_F⟩ : ∃ F : α → ℝ, Measurable F ∧ 0 ≤ F ∧ f =ᵐ[μ] F := by
    refine ⟨fun ω ↦ max (f_mble.mk f ω) 0, f_mble.measurable_mk.max measurable_const,
        fun ω ↦ le_max_right _ _, ?_⟩
    filter_upwards [f_mble.ae_eq_mk, f_nn] with ω hω h'ω
    rw [← hω]
    exact (max_eq_left h'ω).symm
  have eq₁ :
    ∫⁻ t in Ioi 0, μ {a : α | t ≤ f a} * ENNReal.ofReal (g t) =
      ∫⁻ t in Ioi 0, μ {a : α | t ≤ F a} * ENNReal.ofReal (G t) := by
    apply lintegral_congr_ae
    filter_upwards [g_eq_G] with t ht
    rw [ht]
    congr 1
    apply measure_congr
    filter_upwards [f_eq_F] with a ha using by simp [ha]
  have eq₂ : ∀ᵐ ω ∂μ,
      ENNReal.ofReal (∫ t in 0..f ω, g t) = ENNReal.ofReal (∫ t in 0..F ω, G t) := by
    filter_upwards [f_eq_F] with ω fω_nn
    rw [fω_nn]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have fω_nn : 0 ≤ F ω := F_nn ω
    rw [uIoc_of_le fω_nn, ←
      ae_restrict_iff' (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (F ω)))]
    exact g_eq_G_on (F ω)
  simp_rw [lintegral_congr_ae eq₂, eq₁]
  exact lintegral_comp_eq_lintegral_meas_le_mul_of_measurable μ F_nn F_mble
          G_intble G_mble (fun t _ => G_nn t)

/-- The standard case of the layer cake formula / Cavalieri's principle / tail probability formula:

For a nonnegative function `f` on a measure space, the Lebesgue integral of `f` can
be written (roughly speaking) as: `∫⁻ f ∂μ = ∫⁻ t in 0..∞, μ {ω | f(ω) ≥ t}`.

See `MeasureTheory.lintegral_eq_lintegral_meas_lt` for a version with sets of the form
`{ω | f(ω) > t}` instead. -/
theorem lintegral_eq_lintegral_meas_le (μ : Measure α) (f_nn : 0 ≤ᵐ[μ] f)
    (f_mble : AEMeasurable f μ) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ∫⁻ t in Ioi 0, μ {a : α | t ≤ f a} := by
  set cst := fun _ : ℝ => (1 : ℝ)
  have cst_intble : ∀ t > 0, IntervalIntegrable cst volume 0 t := fun _ _ =>
    intervalIntegrable_const
  have key :=
    lintegral_comp_eq_lintegral_meas_le_mul μ f_nn f_mble cst_intble
      (Eventually.of_forall fun _ => zero_le_one)
  simp_rw [cst, ENNReal.ofReal_one, mul_one] at key
  rw [← key]
  congr with ω
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- The standard case of the layer cake formula / Cavalieri's principle / tail probability formula
for an `ENNReal`-valued function. -/
theorem lintegral_eq_lintegral_measure_ofReal_le (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi 0, μ {x | .ofReal t ≤ f x} := by
  by_cases h : f =ᵐ[μ] fun x ↦ .ofReal (f x).toReal
  · rw [lintegral_congr_ae h, lintegral_eq_lintegral_meas_le μ (.of_forall (by simp)) (by fun_prop)]
    congr with t
    apply measure_congr
    filter_upwards [h] with x hx
    simp [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← hx]
  · have h' : μ {x | f x = ∞} ≠ 0 := by grind [ENNReal.ofReal_toReal_eq_iff, aeEq_iff]
    rw [lintegral_eq_top_of_measure_eq_top_ne_zero hf h', Eq.comm, ← top_le_iff]
    trans ∫⁻ (t : ℝ) in Ioi 0, μ {x | f x = ∞}
    · simp [h']
    · gcongr
      simp +contextual

end Layercake

section LayercakeLT

variable {α : Type*} [MeasurableSpace α]
variable {f : α → ℝ} {g : ℝ → ℝ}

/-- The layer cake formula / Cavalieri's principle / tail probability formula:

Let `f` be a non-negative measurable function on a measure space. Let `G` be an
increasing absolutely continuous function on the positive real line, vanishing at the origin,
with derivative `G' = g`. Then the integral of the composition `G ∘ f` can be written as
the integral over the positive real line of the "tail measures" `μ {ω | f(ω) > t}` of `f`
weighted by `g`.

Roughly speaking, the statement is: `∫⁻ (G ∘ f) ∂μ = ∫⁻ t in 0..∞, g(t) * μ {ω | f(ω) > t}`.

See `lintegral_comp_eq_lintegral_meas_le_mul` for a version with sets of the form `{ω | f(ω) ≥ t}`
instead. -/
theorem lintegral_comp_eq_lintegral_meas_lt_mul (μ : Measure α) (f_nn : 0 ≤ᵐ[μ] f)
    (f_mble : AEMeasurable f μ) (g_intble : ∀ t > 0, IntervalIntegrable g volume 0 t)
    (g_nn : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ g t) :
    ∫⁻ ω, ENNReal.ofReal (∫ t in 0..f ω, g t) ∂μ =
      ∫⁻ t in Ioi 0, μ {a : α | t < f a} * ENNReal.ofReal (g t) := by
  rw [lintegral_comp_eq_lintegral_meas_le_mul μ f_nn f_mble g_intble g_nn]
  apply lintegral_congr_ae
  filter_upwards [meas_le_ae_eq_meas_lt μ (volume.restrict (Ioi 0)) f]
    with t ht
  rw [ht]

/-- The standard case of the layer cake formula / Cavalieri's principle / tail probability formula:

For a nonnegative function `f` on a measure space, the Lebesgue integral of `f` can
be written (roughly speaking) as: `∫⁻ f ∂μ = ∫⁻ t in 0..∞, μ {ω | f(ω) > t}`.

See `lintegral_eq_lintegral_meas_le` for a version with sets of the form `{ω | f(ω) ≥ t}`
instead. -/
theorem lintegral_eq_lintegral_meas_lt (μ : Measure α)
    (f_nn : 0 ≤ᵐ[μ] f) (f_mble : AEMeasurable f μ) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ∫⁻ t in Ioi 0, μ {a : α | t < f a} := by
  rw [lintegral_eq_lintegral_meas_le μ f_nn f_mble]
  apply lintegral_congr_ae
  filter_upwards [meas_le_ae_eq_meas_lt μ (volume.restrict (Ioi 0)) f]
    with t ht
  rw [ht]

end LayercakeLT

section LayercakeIntegral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}

/-- The standard case of the layer cake formula / Cavalieri's principle / tail probability formula:

For an integrable a.e.-nonnegative real-valued function `f`, the Bochner integral of `f` can be
written (roughly speaking) as: `∫ f ∂μ = ∫ t in 0..∞, μ {ω | f(ω) > t}`.

See `MeasureTheory.lintegral_eq_lintegral_meas_lt` for a version with Lebesgue integral `∫⁻`
instead. -/
theorem Integrable.integral_eq_integral_meas_lt
    (f_intble : Integrable f μ) (f_nn : 0 ≤ᵐ[μ] f) :
    ∫ ω, f ω ∂μ = ∫ t in Set.Ioi 0, μ.real {a : α | t < f a} := by
  have key := lintegral_eq_lintegral_meas_lt μ f_nn f_intble.aemeasurable
  have lhs_finite : ∫⁻ (ω : α), ENNReal.ofReal (f ω) ∂μ < ∞ := Integrable.lintegral_lt_top f_intble
  have rhs_finite : ∫⁻ (t : ℝ) in Set.Ioi 0, μ {a | t < f a} < ∞ := by simp only [← key, lhs_finite]
  have rhs_integrand_finite : ∀ (t : ℝ), t > 0 → μ {a | t < f a} < ∞ :=
    fun t ht ↦ measure_gt_lt_top f_intble ht
  convert (ENNReal.toReal_eq_toReal_iff' lhs_finite.ne rhs_finite.ne).mpr key
  · exact integral_eq_lintegral_of_nonneg_ae f_nn f_intble.aestronglyMeasurable
  · have aux := @integral_eq_lintegral_of_nonneg_ae _ _ ((volume : Measure ℝ).restrict (Set.Ioi 0))
      (fun t ↦ μ.real {a : α | t < f a}) ?_ ?_
    · rw [aux]
      congr 1
      apply setLIntegral_congr_fun measurableSet_Ioi
      exact fun t t_pos ↦ ENNReal.ofReal_toReal (rhs_integrand_finite t t_pos).ne
    · exact Eventually.of_forall (fun x ↦ by positivity)
    · apply Measurable.aestronglyMeasurable
      refine Measurable.ennreal_toReal ?_
      exact Antitone.measurable (fun _ _ hst ↦ measure_mono (fun _ h ↦ lt_of_le_of_lt hst h))

theorem Integrable.integral_eq_integral_meas_le
    (f_intble : Integrable f μ) (f_nn : 0 ≤ᵐ[μ] f) :
    ∫ ω, f ω ∂μ = ∫ t in Set.Ioi 0, μ.real {a : α | t ≤ f a} := by
  rw [Integrable.integral_eq_integral_meas_lt f_intble f_nn]
  apply integral_congr_ae
  filter_upwards [meas_le_ae_eq_meas_lt μ (volume.restrict (Ioi 0)) f] with t ht
  exact congrArg ENNReal.toReal ht.symm

lemma Integrable.integral_eq_integral_Ioc_meas_le {f : α → ℝ} {M : ℝ}
    (f_intble : Integrable f μ) (f_nn : 0 ≤ᵐ[μ] f) (f_bdd : f ≤ᵐ[μ] (fun _ ↦ M)) :
    ∫ ω, f ω ∂μ = ∫ t in Ioc 0 M, μ.real {a : α | t ≤ f a} := by
  rw [f_intble.integral_eq_integral_meas_le f_nn]
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      nullMeasurableSet_Ioi Ioc_subset_Ioi_self ?_]
  apply Eventually.of_forall (fun t ht ↦ ?_)
  have htM : M < t := by simp_all only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le]
  have obs : μ {a | M < f a} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [f_bdd] with a ha using not_lt.mpr ha
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
  exact Or.inl <| measure_mono_null (fun a ha ↦ lt_of_lt_of_le htM ha) obs

end LayercakeIntegral

end MeasureTheory


open Real Set Filter MeasureTheory intervalIntegral

open scoped Topology


theorem intervalIntegrable_exp {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {a b : ℝ} :
    IntervalIntegrable exp μ a b := continuous_exp.intervalIntegrable a b

theorem integral_exp {a b : ℝ} : ∫ x in a..b, exp x = exp b - exp a := by
  rw [integral_deriv_eq_sub']
  · simp
  · exact fun _ _ => differentiableAt_exp
  · exact continuousOn_exp

theorem integral_comp_neg_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : ℝ → E) : (∫ x in Iic c, f (-x)) = ∫ x in Ioi (-c), f x := by
  have A : MeasurableEmbedding fun x : ℝ => -x :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have := MeasurableEmbedding.setIntegral_map (μ := volume) A f (Ici (-c))
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at this
  simp_rw [← integral_Ici_eq_integral_Ioi, this, neg_preimage, neg_Ici, neg_neg]

theorem integral_comp_neg_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : ℝ → E) : (∫ x in Ioi c, f (-x)) = ∫ x in Iic (-c), f x := by
  rw [← neg_neg c, ← integral_comp_neg_Iic]
  simp only [neg_neg]

theorem integrableOn_exp_Iic (c : ℝ) : IntegrableOn exp (Iic c) := by
  refine
    integrableOn_Iic_of_intervalIntegral_norm_bounded (exp c) c
      (fun y => intervalIntegrable_exp.1) tendsto_id
      (eventually_of_mem (Iic_mem_atBot 0) fun y _ => ?_)
  simp_rw [norm_of_nonneg (exp_pos _).le, integral_exp, sub_le_self_iff]
  exact (exp_pos _).le

theorem integrableOn_exp_neg_Ioi (c : ℝ) : IntegrableOn (fun (x : ℝ) => exp (-x)) (Ioi c) :=
  Iff.mp integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_Iic (-c)).comp_neg_Ici

theorem integral_exp_Iic (c : ℝ) : ∫ x : ℝ in Iic c, exp x = exp c := by
  refine
    tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Iic _ (integrableOn_exp_Iic _) tendsto_id) ?_
  simp_rw [integral_exp, show 𝓝 (exp c) = 𝓝 (exp c - 0) by rw [sub_zero]]
  exact tendsto_exp_atBot.const_sub _

theorem integral_exp_Iic_zero : ∫ x : ℝ in Iic 0, exp x = 1 :=
  exp_zero ▸ integral_exp_Iic 0

theorem integral_exp_neg_Ioi (c : ℝ) : (∫ x : ℝ in Ioi c, exp (-x)) = exp (-c) := by
  simpa only [integral_comp_neg_Ioi] using integral_exp_Iic (-c)

theorem integral_exp_neg_Ioi_zero : (∫ x : ℝ in Ioi 0, exp (-x)) = 1 := by
  simpa only [neg_zero, exp_zero] using integral_exp_neg_Ioi 0



namespace CD005Quantile

/-- The average of `n` values at the interior grid points `1/(n+1), ..., n/(n+1)`. -/
def gridAverage (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, f ((k + 1 : ℕ) / (n + 1 : ℕ))) / (n + 1 : ℕ)

/-- Exact two-sided comparison for a monotone function on the interior quantile grid.
The endpoint terms also cover the empty grid `n = 0`. -/
theorem monotone_gridAverage_bounds {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Icc 0 1)) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, f x) - f 1 / (n + 1 : ℕ) ≤ gridAverage f n ∧
      gridAverage f n ≤ (∫ x in (0 : ℝ)..1, f x) - f 0 / (n + 1 : ℕ) := by
  let D : ℝ := (n + 1 : ℕ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by dsimp [D]; norm_num
  have hcast (m : ℕ) (hm : m ≤ n + 1) : (m : ℝ) ≤ D := by
    dsimp [D]
    exact_mod_cast hm
  have hmem (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      IntervalIntegrable f volume a b := by
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hf.mono (Set.Icc_subset_Icc ha hb)
  have hleft (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
      (hlen : b - a = 1 / D) : f a / D ≤ ∫ x in a..b, f x := by
    calc
      f a / D = (b - a) * f a := by rw [hlen]; ring
      _ = ∫ _x in a..b, f a := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]
      _ ≤ ∫ x in a..b, f x := by
        apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (hmem a b ha hb hab)
        intro x hx
        apply hf
        · exact ⟨ha, hab.trans hb⟩
        · exact ⟨ha.trans hx.1, hx.2.trans hb⟩
        · exact hx.1
  have hright (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
      (hlen : b - a = 1 / D) : (∫ x in a..b, f x) ≤ f b / D := by
    calc
      (∫ x in a..b, f x) ≤ ∫ _x in a..b, f b := by
        apply intervalIntegral.integral_mono_on hab (hmem a b ha hb hab) intervalIntegrable_const
        intro x hx
        apply hf
        · exact ⟨ha.trans hx.1, hx.2.trans hb⟩
        · exact ⟨ha.trans hab, hb⟩
        · exact hx.2
      _ = (b - a) * f b := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]
      _ = f b / D := by rw [hlen]; ring
  have hleft_grid (k : ℕ) (hk : k < n) :
      f ((k + 1 : ℕ) / D) / D ≤ ∫ x in (k + 1 : ℕ) / D..(k + 2 : ℕ) / D, f x := by
    apply hleft
    · positivity
    · apply (div_le_one hD).2
      exact hcast (k + 2) (by omega)
    · apply (div_le_div_iff_of_pos_right hD).2
      exact_mod_cast (show k + 1 ≤ k + 2 by omega)
    · field_simp
      push_cast
      ring
  have hright_grid (k : ℕ) (hk : k < n) :
      (∫ x in (k : ℕ) / D..(k + 1 : ℕ) / D, f x) ≤ f ((k + 1 : ℕ) / D) / D := by
    apply hright
    · positivity
    · apply (div_le_one hD).2
      exact hcast (k + 1) (by omega)
    · apply (div_le_div_iff_of_pos_right hD).2
      exact_mod_cast (show k ≤ k + 1 by omega)
    · field_simp
      push_cast
      ring
  have hsum_upper :
      (∑ k ∈ Finset.range n, f ((k + 1 : ℕ) / D)) / D ≤ ∫ x in (1 : ℝ) / D..1, f x := by
    calc
      (∑ k ∈ Finset.range n, f ((k + 1 : ℕ) / D)) / D =
          ∑ k ∈ Finset.range n, f ((k + 1 : ℕ) / D) / D := by rw [Finset.sum_div]
      _ ≤ ∑ k ∈ Finset.range n, ∫ x in (k + 1 : ℕ) / D..(k + 2 : ℕ) / D, f x := by
        exact Finset.sum_le_sum fun k hk => hleft_grid k (Finset.mem_range.mp hk)
      _ = ∫ x in ((0 : ℕ) + 1 : ℕ) / D..(n + 1 : ℕ) / D, f x := by
        apply intervalIntegral.sum_integral_adjacent_intervals
        intro k hk
        apply hmem
        · positivity
        · apply (div_le_one hD).2
          exact hcast (k + 1 + 1) (by omega)
        · apply (div_le_div_iff_of_pos_right hD).2
          exact_mod_cast (show k + 1 ≤ k + 2 by omega)
      _ = ∫ x in (1 : ℝ) / D..1, f x := by
        have h0 : (((0 : ℕ) + 1 : ℕ) : ℝ) / D = (1 : ℝ) / D := by norm_num
        have h1 : ((n + 1 : ℕ) : ℝ) / D = 1 := by
          dsimp [D]
          field_simp
        rw [h0, h1]
  have hsum_lower :
      (∫ x in (0 : ℝ)..(n : ℕ) / D, f x) ≤
        (∑ k ∈ Finset.range n, f ((k + 1 : ℕ) / D)) / D := by
    calc
      (∫ x in (0 : ℝ)..(n : ℕ) / D, f x) =
          ∑ k ∈ Finset.range n, ∫ x in (k : ℕ) / D..(k + 1 : ℕ) / D, f x := by
        have hint : ∀ k < n, IntervalIntegrable f volume ((k : ℝ) / D)
            (((k + 1 : ℕ) : ℝ) / D) := by
          intro k hk
          apply hmem
          · positivity
          · apply (div_le_one hD).2
            exact hcast (k + 1) (by omega)
          · apply (div_le_div_iff_of_pos_right hD).2
            exact_mod_cast (show k ≤ k + 1 by omega)
        have h := intervalIntegral.sum_integral_adjacent_intervals
          (f := f) (μ := volume) (a := fun k : ℕ => (k : ℝ) / D) hint
        simpa only [Nat.cast_zero, zero_div] using h.symm
      _ ≤ ∑ k ∈ Finset.range n, f ((k + 1 : ℕ) / D) / D := by
        exact Finset.sum_le_sum fun k hk => hright_grid k (Finset.mem_range.mp hk)
      _ = (∑ k ∈ Finset.range n, f ((k + 1 : ℕ) / D)) / D := by rw [Finset.sum_div]
  have hfirst : f 0 / D ≤ ∫ x in (0 : ℝ)..(1 : ℝ) / D, f x := by
    exact hleft 0 (1 / D) (le_refl 0) ((div_le_one hD).2 hD1) (by positivity) (by ring)
  have hlast : (∫ x in (n : ℕ) / D..1, f x) ≤ f 1 / D := by
    apply hright
    · positivity
    · exact le_refl 1
    · apply (div_le_one hD).2
      exact hcast n (by omega)
    · field_simp
      dsimp [D]
      push_cast
      ring
  have hsplit_upper :
      (∫ x in (0 : ℝ)..(1 : ℝ) / D, f x) + (∫ x in (1 : ℝ) / D..1, f x) =
        ∫ x in (0 : ℝ)..1, f x := by
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact hmem 0 (1 / D) (le_refl 0) ((div_le_one hD).2 hD1) (by positivity)
    · exact hmem (1 / D) 1 (by positivity) (le_refl 1) ((div_le_one hD).2 hD1)
  have hsplit_lower :
      (∫ x in (0 : ℝ)..(n : ℕ) / D, f x) + (∫ x in (n : ℕ) / D..1, f x) =
        ∫ x in (0 : ℝ)..1, f x := by
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact hmem 0 ((n : ℝ) / D) (le_refl 0)
        ((div_le_one hD).2 (hcast n (by omega))) (by positivity)
    · exact hmem ((n : ℝ) / D) 1 (by positivity) (le_refl 1)
        ((div_le_one hD).2 (hcast n (by omega)))
  change (∫ x in (0 : ℝ)..1, f x) - f 1 / D ≤
      (∑ k ∈ Finset.range n, f ((k + 1 : ℕ) / D)) / D ∧
    (∑ k ∈ Finset.range n, f ((k + 1 : ℕ) / D)) / D ≤
      (∫ x in (0 : ℝ)..1, f x) - f 0 / D
  constructor <;> linarith

/-- The grid average differs from the integral by at most the sum of the endpoint
absolute values divided by `n+1`. -/
theorem abs_gridAverage_sub_integral_le {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Icc 0 1)) (n : ℕ) :
    |gridAverage f n - ∫ x in (0 : ℝ)..1, f x| ≤
      (|f 0| + |f 1|) / (n + 1 : ℕ) := by
  obtain ⟨hl, hu⟩ := monotone_gridAverage_bounds hf n
  let D : ℝ := (n + 1 : ℕ)
  change (∫ x in (0 : ℝ)..1, f x) - f 1 / D ≤ gridAverage f n at hl
  change gridAverage f n ≤ (∫ x in (0 : ℝ)..1, f x) - f 0 / D at hu
  have hD : 0 < D := by dsimp [D]; positivity
  change |gridAverage f n - ∫ x in (0 : ℝ)..1, f x| ≤ (|f 0| + |f 1|) / D
  rw [abs_le]
  have htop : -(f 0 / D) ≤ (|f 0| + |f 1|) / D := by
    rw [← neg_div]
    apply (div_le_div_iff_of_pos_right hD).2
    exact (neg_le_abs (f 0)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hbot : f 1 / D ≤ (|f 0| + |f 1|) / D := by
    apply (div_le_div_iff_of_pos_right hD).2
    exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  constructor <;> linarith

/-- Negation commutes with the interior grid average. -/
theorem gridAverage_neg (f : ℝ → ℝ) (n : ℕ) :
    gridAverage (fun x => -f x) n = -gridAverage f n := by
  simp only [gridAverage, Finset.sum_neg_distrib, neg_div]

/-- The corresponding exact grid comparison for an antitone function. -/
theorem antitone_gridAverage_bounds {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Icc 0 1)) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, f x) - f 0 / (n + 1 : ℕ) ≤ gridAverage f n ∧
      gridAverage f n ≤ (∫ x in (0 : ℝ)..1, f x) - f 1 / (n + 1 : ℕ) := by
  have h := monotone_gridAverage_bounds (f := fun x => -f x) hf.neg n
  rw [gridAverage_neg] at h
  simp only [intervalIntegral.integral_neg, neg_div] at h
  change (∫ x in (0 : ℝ)..1, f x) - f 0 / (n + 1 : ℕ) ≤ gridAverage f n ∧
    gridAverage f n ≤ (∫ x in (0 : ℝ)..1, f x) - f 1 / (n + 1 : ℕ)
  constructor <;> linarith

/-- The antitone form of the absolute grid discrepancy estimate. -/
theorem abs_gridAverage_sub_integral_le_antitone {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Icc 0 1)) (n : ℕ) :
    |gridAverage f n - ∫ x in (0 : ℝ)..1, f x| ≤
      (|f 0| + |f 1|) / (n + 1 : ℕ) := by
  have h := abs_gridAverage_sub_integral_le (f := fun x => -f x) hf.neg n
  rw [gridAverage_neg] at h
  simp only [intervalIntegral.integral_neg] at h
  have heq : -gridAverage f n - -(∫ x in (0 : ℝ)..1, f x) =
      -(gridAverage f n - ∫ x in (0 : ℝ)..1, f x) := by ring
  rw [heq, abs_neg] at h
  simpa only [abs_neg] using h

/-- Jordan-decomposition form of the quantile estimate.  No grid point at the
change of monotonicity is required. -/
theorem gridAverage_bounds_of_eq_monotone_sub {f p q : ℝ → ℝ}
    (hp : MonotoneOn p (Set.Icc 0 1)) (hq : MonotoneOn q (Set.Icc 0 1))
    (heq : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = p x - q x) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, f x) - p 1 / (n + 1 : ℕ) + q 0 / (n + 1 : ℕ) ≤
        gridAverage f n ∧
      gridAverage f n ≤
        (∫ x in (0 : ℝ)..1, f x) - p 0 / (n + 1 : ℕ) + q 1 / (n + 1 : ℕ) := by
  let D : ℝ := (n + 1 : ℕ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hnode (k : ℕ) (hk : k ∈ Finset.range n) :
      f ((k + 1 : ℕ) / D) = p ((k + 1 : ℕ) / D) - q ((k + 1 : ℕ) / D) := by
    apply heq
    constructor
    · positivity
    · apply (div_le_one hD).2
      dsimp [D]
      exact_mod_cast (show k + 1 ≤ n + 1 by
        have := Finset.mem_range.mp hk
        omega)
  have hsum : (∑ k ∈ Finset.range n, f ((k + 1 : ℕ) / D)) =
      (∑ k ∈ Finset.range n, p ((k + 1 : ℕ) / D)) -
        ∑ k ∈ Finset.range n, q ((k + 1 : ℕ) / D) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk => hnode k hk
  have havg : gridAverage f n = gridAverage p n - gridAverage q n := by
    unfold gridAverage
    change (∑ k ∈ Finset.range n, f ((k + 1 : ℕ) / D)) / D = _
    rw [hsum]
    ring
  have hpi : IntervalIntegrable p volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hqi : IntervalIntegrable q volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hI : (∫ x in (0 : ℝ)..1, f x) =
      (∫ x in (0 : ℝ)..1, p x) - ∫ x in (0 : ℝ)..1, q x := by
    rw [← intervalIntegral.integral_sub hpi hqi]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact heq x hx
  obtain ⟨hpl, hpu⟩ := monotone_gridAverage_bounds hp n
  obtain ⟨hql, hqu⟩ := monotone_gridAverage_bounds hq n
  change (∫ x in (0 : ℝ)..1, f x) - p 1 / D + q 0 / D ≤ gridAverage f n ∧
    gridAverage f n ≤ (∫ x in (0 : ℝ)..1, f x) - p 0 / D + q 1 / D
  change (∫ x in (0 : ℝ)..1, p x) - p 1 / D ≤ gridAverage p n at hpl
  change gridAverage p n ≤ (∫ x in (0 : ℝ)..1, p x) - p 0 / D at hpu
  change (∫ x in (0 : ℝ)..1, q x) - q 1 / D ≤ gridAverage q n at hql
  change gridAverage q n ≤ (∫ x in (0 : ℝ)..1, q x) - q 0 / D at hqu
  rw [havg, hI]
  constructor <;> linarith

/-- The increasing summand in an explicit Jordan decomposition of a valley. -/
def valleyP (f : ℝ → ℝ) (c x : ℝ) : ℝ := if x ≤ c then f c else f x

/-- The increasing subtracted summand in the same decomposition. -/
def valleyQ (f : ℝ → ℝ) (c x : ℝ) : ℝ := if x ≤ c then f c - f x else 0

/-- A function decreasing on `[0,c]` and increasing on `[c,1]` has an explicit
Jordan decomposition on the whole interval. -/
theorem valley_jordan {f : ℝ → ℝ} {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hdown : AntitoneOn f (Set.Icc 0 c)) (hup : MonotoneOn f (Set.Icc c 1)) :
    MonotoneOn (valleyP f c) (Set.Icc 0 1) ∧
      MonotoneOn (valleyQ f c) (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = valleyP f c x - valleyQ f c x := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    unfold valleyP
    by_cases hxc : x ≤ c
    · by_cases hyc : y ≤ c
      · simp only [hxc, hyc, ↓reduceIte]
        exact le_rfl
      · simp only [hxc, hyc, ↓reduceIte]
        exact hup ⟨le_rfl, hc.2⟩ ⟨le_of_not_ge hyc, hy.2⟩ (le_of_not_ge hyc)
    · have hyc : ¬y ≤ c := fun h => hxc (hxy.trans h)
      simp only [hxc, hyc, ↓reduceIte]
      exact hup ⟨le_of_not_ge hxc, hx.2⟩ ⟨le_of_not_ge hyc, hy.2⟩ hxy
  · intro x hx y hy hxy
    unfold valleyQ
    by_cases hxc : x ≤ c
    · by_cases hyc : y ≤ c
      · simp only [hxc, hyc, ↓reduceIte]
        have h := hdown ⟨hx.1, hxc⟩ ⟨hy.1, hyc⟩ hxy
        linarith
      · simp only [hxc, hyc, ↓reduceIte]
        have h := hdown ⟨hx.1, hxc⟩ ⟨hc.1, le_rfl⟩ hxc
        linarith
    · have hyc : ¬y ≤ c := fun h => hxc (hxy.trans h)
      simp only [hxc, hyc, ↓reduceIte]
      exact le_rfl
  · intro x _hx
    unfold valleyP valleyQ
    by_cases hxc : x ≤ c
    · simp only [hxc, ↓reduceIte]
      ring
    · simp only [hxc, ↓reduceIte]
      ring

/-- Quantile discrepancy for a valley, with no hypothesis that `c` is a grid point. -/
theorem valley_gridAverage_bounds {f : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hdown : AntitoneOn f (Set.Icc 0 c)) (hup : MonotoneOn f (Set.Icc c 1)) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, f x) - f 1 / (n + 1 : ℕ) +
          (f c - f 0) / (n + 1 : ℕ) ≤ gridAverage f n ∧
      gridAverage f n ≤ (∫ x in (0 : ℝ)..1, f x) - f c / (n + 1 : ℕ) := by
  obtain ⟨hp, hq, heq⟩ := valley_jordan hc hdown hup
  have h := gridAverage_bounds_of_eq_monotone_sub hp hq heq n
  have hp0 : valleyP f c 0 = f c := by simp [valleyP, hc.1]
  have hq0 : valleyQ f c 0 = f c - f 0 := by simp [valleyQ, hc.1]
  have hp1 : valleyP f c 1 = f 1 := by
    unfold valleyP
    by_cases h1 : 1 ≤ c
    · have : c = 1 := le_antisymm hc.2 h1
      simp [this]
    · simp only [h1, ↓reduceIte]
  have hq1 : valleyQ f c 1 = 0 := by
    unfold valleyQ
    by_cases h1 : 1 ≤ c
    · have : c = 1 := le_antisymm hc.2 h1
      simp [this]
    · simp only [h1, ↓reduceIte]
  rw [hp0, hp1, hq0, hq1] at h
  simpa using h

/-- Below `z`, the untruncated logarithmic distance is antitone. -/
theorem logDistance_antitoneOn_Iio (z : ℝ) :
    AntitoneOn (fun y : ℝ => Real.log |z - y|) (Set.Iio z) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ z - x := (sub_pos.mpr hx).le
  have hy0 : 0 < z - y := sub_pos.mpr hy
  have habs : |z - y| ≤ |z - x| := by
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0.le]
    linarith
  exact Real.log_le_log (abs_pos.mpr hy0.ne') habs

/-- A monotone quantile map with range strictly below `z` therefore has an
antitone untruncated logarithmic kernel. -/
theorem logDistance_comp_antitone {t : ℝ → ℝ} {z : ℝ}
    (ht : MonotoneOn t (Set.Icc 0 1)) (hz : ∀ x ∈ Set.Icc (0 : ℝ) 1, t x < z) :
    AntitoneOn (fun x => Real.log |z - t x|) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  exact logDistance_antitoneOn_Iio z (hz x hx) (hz y hy) (ht hx hy hxy)

/-- Absolute exterior quantile discrepancy, with no truncation error. -/
theorem abs_logDistance_gridAverage_below {t : ℝ → ℝ} {z : ℝ}
    (ht : MonotoneOn t (Set.Icc 0 1)) (hz : ∀ x ∈ Set.Icc (0 : ℝ) 1, t x < z) (n : ℕ) :
    abs (gridAverage (fun x => Real.log |z - t x|) n -
        ∫ x in (0 : ℝ)..1, Real.log |z - t x|) ≤
      (abs (Real.log (abs (z - t 0))) + abs (Real.log (abs (z - t 1)))) / (n + 1 : ℕ) := by
  exact abs_gridAverage_sub_integral_le_antitone (logDistance_comp_antitone ht hz) n

/-- Collision-safe truncation of the logarithmic distance kernel. -/
def truncatedLog (T z y : ℝ) : ℝ := Real.log (max (Real.exp (-T)) |z - y|)

/-- For `y ≤ z`, the truncated logarithmic distance is antitone in `y`. -/
theorem truncatedLog_antitoneOn_Iic (T z : ℝ) :
    AntitoneOn (truncatedLog T z) (Set.Iic z) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ z - x := sub_nonneg.mpr hx
  have hy0 : 0 ≤ z - y := sub_nonneg.mpr hy
  have habs : |z - y| ≤ |z - x| := by
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
    linarith
  exact Real.log_le_log (by positivity) (max_le_max le_rfl habs)

/-- For `z ≤ y`, the truncated logarithmic distance is monotone in `y`. -/
theorem truncatedLog_monotoneOn_Ici (T z : ℝ) :
    MonotoneOn (truncatedLog T z) (Set.Ici z) := by
  intro x hx y hy hxy
  have hx0 : z - x ≤ 0 := sub_nonpos.mpr hx
  have hy0 : z - y ≤ 0 := sub_nonpos.mpr hy
  have habs : |z - x| ≤ |z - y| := by
    rw [abs_of_nonpos hx0, abs_of_nonpos hy0]
    linarith
  exact Real.log_le_log (by positivity) (max_le_max le_rfl habs)

/-- The truncation has the intended value at a collision. -/
theorem truncatedLog_self (T z : ℝ) : truncatedLog T z z = -T := by
  have h : 0 ≤ Real.exp (-T) := (Real.exp_pos _).le
  simp [truncatedLog, h]

/-- The truncated kernel is bounded below by `-T`. -/
theorem neg_le_truncatedLog (T z y : ℝ) : -T ≤ truncatedLog T z y := by
  have h := Real.log_le_log (Real.exp_pos (-T))
    (le_max_left (Real.exp (-T)) |z - y|)
  simpa [truncatedLog] using h

/-- A monotone quantile function turns the truncated logarithmic kernel into a valley. -/
theorem truncatedLog_comp_valley {t : ℝ → ℝ} {c T : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (ht : MonotoneOn t (Set.Icc 0 1)) :
    AntitoneOn (fun x => truncatedLog T (t c) (t x)) (Set.Icc 0 c) ∧
      MonotoneOn (fun x => truncatedLog T (t c) (t x)) (Set.Icc c 1) := by
  constructor
  · intro x hx y hy hxy
    apply truncatedLog_antitoneOn_Iic
    · exact ht ⟨hx.1, hx.2.trans hc.2⟩ hc hx.2
    · exact ht ⟨hy.1, hy.2.trans hc.2⟩ hc hy.2
    · exact ht ⟨hx.1, hx.2.trans hc.2⟩ ⟨hy.1, hy.2.trans hc.2⟩ hxy
  · intro x hx y hy hxy
    apply truncatedLog_monotoneOn_Ici
    · exact ht hc ⟨hc.1.trans hx.1, hx.2⟩ hx.1
    · exact ht hc ⟨hc.1.trans hy.1, hy.2⟩ hy.1
    · exact ht ⟨hc.1.trans hx.1, hx.2⟩ ⟨hc.1.trans hy.1, hy.2⟩ hxy

/-- Uniform one-sided logarithmic discrepancy for quantiles of a monotone map. -/
theorem truncatedLog_gridAverage_upper {t : ℝ → ℝ} {c T : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (ht : MonotoneOn t (Set.Icc 0 1)) (n : ℕ) :
    gridAverage (fun x => truncatedLog T (t c) (t x)) n ≤
      (∫ x in (0 : ℝ)..1, truncatedLog T (t c) (t x)) + T / (n + 1 : ℕ) := by
  obtain ⟨hdown, hup⟩ := truncatedLog_comp_valley hc ht
  have h := (valley_gridAverage_bounds hc hdown hup n).2
  rw [truncatedLog_self] at h
  calc
    gridAverage (fun x => truncatedLog T (t c) (t x)) n ≤
        (∫ x in (0 : ℝ)..1, truncatedLog T (t c) (t x)) - -T / (n + 1 : ℕ) := h
    _ = (∫ x in (0 : ℝ)..1, truncatedLog T (t c) (t x)) + T / (n + 1 : ℕ) := by ring

/-- Excess of the truncated kernel over the raw logarithm, with zero assigned at a collision. -/
def logTruncationError (T z y : ℝ) : ℝ :=
  if z = y then 0 else truncatedLog T z y - Real.log |z - y|

theorem logTruncationError_of_dist_ge {T z y : ℝ} (hz : z ≠ y)
    (h : Real.exp (-T) ≤ |z - y|) : logTruncationError T z y = 0 := by
  simp [logTruncationError, hz, truncatedLog, max_eq_right h]

theorem logTruncationError_of_dist_lt {T z y : ℝ} (hz : z ≠ y)
    (h : |z - y| < Real.exp (-T)) :
    logTruncationError T z y = -T - Real.log |z - y| := by
  simp [logTruncationError, hz, truncatedLog, max_eq_left h.le]

theorem logTruncationError_nonneg (T z y : ℝ) : 0 ≤ logTruncationError T z y := by
  by_cases hz : z = y
  · simp [logTruncationError, hz]
  by_cases h : Real.exp (-T) ≤ |z - y|
  · simp [logTruncationError_of_dist_ge hz h]
  · have hlt : |z - y| < Real.exp (-T) := lt_of_not_ge h
    rw [logTruncationError_of_dist_lt hz hlt]
    have hl := Real.log_lt_log (abs_pos.mpr (sub_ne_zero.mpr hz)) hlt
    simpa using hl.le

/-- The excess is the length of its logarithmic level interval. -/
theorem logTruncationError_eq_integral {T z y : ℝ} (hz : z ≠ y)
    (h : |z - y| < Real.exp (-T)) :
    logTruncationError T z y = ∫ _s in T..(-Real.log |z - y|), (1 : ℝ) := by
  rw [logTruncationError_of_dist_lt hz h]
  simp [smul_eq_mul]
  ring

/-- Away from the singleton collision, truncation is raw logarithm plus excess. -/
theorem truncatedLog_eq_log_add_error_of_ne {T z y : ℝ} (hz : z ≠ y) :
    truncatedLog T z y = Real.log |z - y| + logTruncationError T z y := by
  simp only [logTruncationError, hz, ↓reduceIte]
  ring

/-- The quantile modulus makes every level set a singleton. -/
theorem eq_of_quantile_modulus_of_eq {t : ℝ → ℝ} {c L u : ℝ}
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - c| ≤ L * Real.sqrt |t c - t u|)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (heq : t u = t c) : u = c := by
  have h := hmod u hu
  rw [heq, sub_self, abs_zero, Real.sqrt_zero, mul_zero] at h
  have hz : u - c = 0 := by
    apply abs_eq_zero.mp
    exact le_antisymm h (abs_nonneg _)
  exact sub_eq_zero.mp hz

/-- Corrected CDF/quantile-modulus hypothesis: exponential level sets have
measure at most `2*L*sqrt(exp(-s))`. -/
theorem volume_real_levelSet_le {t : ℝ → ℝ} {c L s : ℝ} (hL : 0 ≤ L)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - c| ≤ L * Real.sqrt |t c - t u|) :
    volume.real {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ |t c - t u| < Real.exp (-s)} ≤
      2 * (L * Real.sqrt (Real.exp (-s))) := by
  let r : ℝ := L * Real.sqrt (Real.exp (-s))
  have hr : 0 ≤ r := mul_nonneg hL (Real.sqrt_nonneg _)
  have hsub : {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ |t c - t u| < Real.exp (-s)} ⊆
      Set.Icc (c - r) (c + r) := by
    intro u hu
    have h := (hmod u hu.1).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hu.2.le) hL)
    rw [abs_le] at h
    exact ⟨by dsimp [r]; linarith [h.1], by dsimp [r]; linarith [h.2]⟩
  calc
    volume.real {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ |t c - t u| < Real.exp (-s)} ≤
        volume.real (Set.Icc (c - r) (c + r)) := measureReal_mono hsub (by simp)
    _ = 2 * r := by
      rw [volume_real_Icc_of_le (by dsimp [r]; linarith)]
      ring

/-- Logarithm of a nodal evaluation as the corresponding finite sum. -/
theorem log_abs_eval_nodal {n : ℕ} {v : ℕ → ℝ} {z : ℝ}
    (hz : ∀ k ∈ Finset.range n, z - v k ≠ 0) :
    Real.log (abs ((Lagrange.nodal (Finset.range n) v).eval z)) =
      ∑ k ∈ Finset.range n, Real.log |z - v k| := by
  rw [Lagrange.eval_nodal, Finset.abs_prod]
  exact Real.log_prod fun k hk => abs_ne_zero.mpr (hz k hk)

/-- Exponentiating a logarithmic estimate also covers the zero case. -/
theorem abs_le_exp_of_log_div_le {a D B : ℝ} (hD : 0 < D)
    (h : Real.log (abs a) / D ≤ B) : abs a ≤ Real.exp (D * B) := by
  by_cases ha : a = 0
  · simp [ha, Real.exp_nonneg]
  have hlog : Real.log (abs a) ≤ D * B := by
    have h' := (div_le_iff₀ hD).mp h
    simpa [mul_comm] using h'
  calc
    abs a = Real.exp (Real.log (abs a)) := (Real.exp_log (abs_pos.mpr ha)).symm
    _ ≤ Real.exp (D * B) := Real.exp_monotone hlog

/-- Exponentiating a lower logarithmic estimate, with nonvanishing made explicit. -/
theorem exp_le_abs_of_le_log_div {a D B : ℝ} (ha : a ≠ 0) (hD : 0 < D)
    (h : B ≤ Real.log (abs a) / D) : Real.exp (D * B) ≤ abs a := by
  have hlog : D * B ≤ Real.log (abs a) := by
    have h' := (le_div_iff₀ hD).mp h
    simpa [mul_comm] using h'
  calc
    Real.exp (D * B) ≤ Real.exp (Real.log (abs a)) := Real.exp_monotone hlog
    _ = abs a := Real.exp_log (abs_pos.mpr ha)

/-- Away from the grid nodes, the raw logarithm is dominated by its truncation. -/
theorem gridAverage_log_le_truncated {t : ℝ → ℝ} {z T : ℝ} (n : ℕ)
    (hz : ∀ k ∈ Finset.range n, z - t ((k + 1 : ℕ) / (n + 1 : ℕ)) ≠ 0) :
    gridAverage (fun x => Real.log |z - t x|) n ≤
      gridAverage (fun x => truncatedLog T z (t x)) n := by
  unfold gridAverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro k hk
  exact Real.log_le_log (abs_pos.mpr (hz k hk)) (le_max_right _ _)

/-- Two-sided exterior nodal asymptotics with an explicit `1/(n+1)` error. -/
theorem nodal_abs_bounds_below {t : ℝ → ℝ} {z : ℝ}
    (ht : MonotoneOn t (Set.Icc 0 1)) (hz : ∀ x ∈ Set.Icc (0 : ℝ) 1, t x < z) (n : ℕ) :
    let D : ℝ := (n + 1 : ℕ)
    let I : ℝ := ∫ x in (0 : ℝ)..1, Real.log |z - t x|
    let E : ℝ := (abs (Real.log (abs (z - t 0))) + abs (Real.log (abs (z - t 1)))) / D
    Real.exp (D * (I - E)) ≤ abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z) ∧
      abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z) ≤ Real.exp (D * (I + E)) := by
  let D : ℝ := (n + 1 : ℕ)
  let I : ℝ := ∫ x in (0 : ℝ)..1, Real.log |z - t x|
  let E : ℝ := (abs (Real.log (abs (z - t 0))) + abs (Real.log (abs (z - t 1)))) / D
  have hD : 0 < D := by dsimp [D]; positivity
  have hgrid (k : ℕ) (hk : k ∈ Finset.range n) :
      ((k + 1 : ℕ) / (n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one hD).2
      dsimp [D]
      exact_mod_cast (show k + 1 ≤ n + 1 by
        have := Finset.mem_range.mp hk
        omega)
  have hN : (Lagrange.nodal (Finset.range n)
      (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro k hk
    exact ne_of_gt (hz _ (hgrid k hk))
  have hid : Real.log (abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z)) / D =
      gridAverage (fun x => Real.log |z - t x|) n := by
    rw [log_abs_eval_nodal (fun k hk => (sub_pos.mpr (hz _ (hgrid k hk))).ne')]
    rfl
  have hdisc : abs (gridAverage (fun x => Real.log |z - t x|) n - I) ≤ E := by
    exact abs_logDistance_gridAverage_below ht hz n
  have hlow : I - E ≤ Real.log (abs ((Lagrange.nodal (Finset.range n)
      (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z)) / D := by
    rw [hid]
    have h := (abs_le.mp hdisc).1
    linarith
  have hupp : Real.log (abs ((Lagrange.nodal (Finset.range n)
      (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z)) / D ≤ I + E := by
    rw [hid]
    have h := (abs_le.mp hdisc).2
    linarith
  exact ⟨exp_le_abs_of_le_log_div hN hD hlow, abs_le_exp_of_log_div_le hD hupp⟩

/-- Uniform finite-degree nodal bound from the explicit quantile construction.
Collisions are included: at a collision the nodal evaluation is zero. -/
theorem abs_eval_nodal_le_exp_truncated_quantile {t : ℝ → ℝ} {c T : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (ht : MonotoneOn t (Set.Icc 0 1)) (n : ℕ) :
    abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval (t c)) ≤
      Real.exp ((n + 1 : ℕ) *
        ((∫ x in (0 : ℝ)..1, truncatedLog T (t c) (t x)) + T / (n + 1 : ℕ))) := by
  let D : ℝ := (n + 1 : ℕ)
  have hD : 0 < D := by dsimp [D]; positivity
  by_cases hz : ∀ k ∈ Finset.range n, t c - t ((k + 1 : ℕ) / (n + 1 : ℕ)) ≠ 0
  · have hraw := gridAverage_log_le_truncated (t := t) (z := t c) (T := T) n hz
    have htr := truncatedLog_gridAverage_upper (T := T) hc ht n
    have hid : Real.log (abs ((Lagrange.nodal (Finset.range n)
          (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval (t c))) / D =
        gridAverage (fun x => Real.log |t c - t x|) n := by
      rw [log_abs_eval_nodal hz]
      rfl
    apply abs_le_exp_of_log_div_le hD
    rw [hid]
    exact hraw.trans htr
  · push Not at hz
    obtain ⟨k, hk, hz⟩ := hz
    have hzero : (Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval (t c) = 0 := by
      rw [Lagrange.eval_nodal]
      exact Finset.prod_eq_zero hk hz
    rw [hzero, abs_zero]
    positivity

end CD005Quantile


namespace CD005Quantile

/-- Real scaled exponential integrability from the closure's change-of-variables theorem. -/
theorem integrableOn_exp_mul_of_neg {a : ℝ} (ha : a < 0) (c : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Set.Ioi c) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x)) c
    (neg_pos.mpr ha)).mpr (integrableOn_exp_neg_Ioi ((-a) * c))
  simpa only [neg_mul, neg_neg] using h

/-- The corresponding exact scaled exponential integral. -/
theorem integral_exp_mul_of_neg {a : ℝ} (ha : a < 0) (c : ℝ) :
    (∫ x : ℝ in Set.Ioi c, Real.exp (a * x)) = (-a)⁻¹ * Real.exp (a * c) := by
  have h := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) c (neg_pos.mpr ha)
  rw [integral_exp_neg_Ioi] at h
  simpa only [neg_mul, neg_neg, smul_eq_mul] using h

/-- Tail sets of the truncation excess are exponential distance level sets. -/
theorem lt_logTruncationError_iff {r T z y : ℝ} (hr : 0 < r) (hz : z ≠ y) :
    r < logTruncationError T z y ↔ |z - y| < Real.exp (-(T + r)) := by
  by_cases h : Real.exp (-T) ≤ |z - y|
  · rw [logTruncationError_of_dist_ge hz h]
    have he : Real.exp (-(T + r)) < Real.exp (-T) := Real.exp_lt_exp.mpr (by linarith)
    constructor <;> intro hh <;> linarith
  · have hlt : |z - y| < Real.exp (-T) := lt_of_not_ge h
    rw [logTruncationError_of_dist_lt hz hlt]
    have hd : 0 < |z - y| := abs_pos.mpr (sub_ne_zero.mpr hz)
    constructor
    · intro hh
      apply (Real.log_lt_iff_lt_exp hd).mp
      have hl : Real.log |z - y| < -T - r := by linarith
      have he : -(T + r) = -T - r := by ring
      rw [he]
      exact hl
    · intro hh
      have heq : -(T + r) = -T - r := by ring
      rw [heq] at hh
      have hl := (Real.log_lt_iff_lt_exp hd).mpr hh
      linarith

/-- The logarithmic truncation tail is integrable and exponentially small. -/
theorem integrableOn_logTruncationError_and_integral_le {t : ℝ → ℝ} {c T L : ℝ}
    (hL : 0 ≤ L) (ht : MonotoneOn t (Set.Icc 0 1))
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - c| ≤ L * Real.sqrt |t c - t u|) :
    IntegrableOn (fun u => logTruncationError T (t c) (t u)) (Set.Icc 0 1) ∧
      (∫ u in Set.Icc (0 : ℝ) 1, logTruncationError T (t c) (t u)) ≤
        4 * L * Real.exp (-T / 2) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  let e : ℝ → ℝ := fun u => logTruncationError T (t c) (t u)
  let g : ℝ → ℝ := fun r => 2 * L * Real.exp (-(T + r) / 2)
  have htμ : AEMeasurable t μ := aemeasurable_restrict_of_monotoneOn measurableSet_Icc ht
  have hd : AEMeasurable (fun u => t c - t u) μ := aemeasurable_const.sub htμ
  have habs : AEMeasurable (fun u => |t c - t u|) μ :=
    continuous_abs.measurable.comp_aemeasurable hd
  have hraw : AEMeasurable (fun u => Real.log |t c - t u|) μ := habs.log
  have htr : AEMeasurable (fun u => truncatedLog T (t c) (t u)) μ :=
    (aemeasurable_const.max habs).log
  have hcoll : ∀ᵐ u ∂μ, t c ≠ t u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, Measure.ae_ne μ c] with u hu huc
    intro heq
    exact huc (eq_of_quantile_modulus_of_eq hmod hu heq.symm)
  have heq : e =ᵐ[μ] fun u => truncatedLog T (t c) (t u) - Real.log |t c - t u| := by
    filter_upwards [hcoll] with u hu
    simp [e, logTruncationError, hu]
  have he : AEMeasurable e μ := (htr.sub hraw).congr heq.symm
  have he_nn : 0 ≤ᵐ[μ] e := Eventually.of_forall fun u => logTruncationError_nonneg _ _ _
  have hmeasure (r : ℝ) (hr : 0 < r) : μ {u | r < e u} ≤ ENNReal.ofReal (g r) := by
    let r0 : ℝ := L * Real.sqrt (Real.exp (-(T + r)))
    have hr0 : 0 ≤ r0 := mul_nonneg hL (Real.sqrt_nonneg _)
    have hsub : {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ |t c - t u| < Real.exp (-(T + r))} ⊆
        Set.Icc (c - r0) (c + r0) := by
      intro u hu
      have h := (hmod u hu.1).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hu.2.le) hL)
      rw [abs_le] at h
      exact ⟨by dsimp [r0]; linarith [h.1], by dsimp [r0]; linarith [h.2]⟩
    have hset : {u | r < e u} =ᵐ[μ]
        {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ |t c - t u| < Real.exp (-(T + r))} := by
      filter_upwards [hcoll, ae_restrict_mem measurableSet_Icc] with u hcu hu
      simp only [hu, true_and, e]
      exact lt_logTruncationError_iff hr hcu
    calc
      μ {u | r < e u} = μ {u | u ∈ Set.Icc (0 : ℝ) 1 ∧
          |t c - t u| < Real.exp (-(T + r))} := measure_congr hset
      _ ≤ μ (Set.Icc (c - r0) (c + r0)) := measure_mono hsub
      _ ≤ volume (Set.Icc (c - r0) (c + r0)) := Measure.restrict_le_self _
      _ = ENNReal.ofReal (2 * r0) := by rw [volume_Icc, show c + r0 - (c - r0) = 2 * r0 by ring]
      _ = ENNReal.ofReal (g r) := by
        congr 1
        dsimp [g, r0]
        rw [Real.exp_half]
        ring
  have hkey := MeasureTheory.lintegral_eq_lintegral_meas_lt μ he_nn he
  let K : ℝ := 2 * L * Real.exp (-T / 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hg_eq : g = fun r => K * Real.exp ((-1 / 2 : ℝ) * r) := by
    funext r
    dsimp [g, K]
    rw [show -(T + r) / 2 = (-1 / 2 : ℝ) * r + -T / 2 by ring, Real.exp_add]
    ring
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [hg_eq]
    exact (integrableOn_exp_mul_of_neg (by norm_num : (-1 / 2 : ℝ) < 0) 0).const_mul K
  have hg_eval : (∫ r in Set.Ioi (0 : ℝ), g r) = 4 * L * Real.exp (-T / 2) := by
    rw [hg_eq, MeasureTheory.integral_const_mul, integral_exp_mul_of_neg (by norm_num : (-1 / 2 : ℝ) < 0) 0]
    norm_num [K]
    ring
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g :=
    Eventually.of_forall fun r => by rw [hg_eq]; exact mul_nonneg hK (Real.exp_pos _).le
  have hg_lint : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (g r)) =
      ENNReal.ofReal (4 * L * Real.exp (-T / 2)) := by
    rw [← hg_eval]
    exact (ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg).symm
  have hlin : (∫⁻ u, ENNReal.ofReal (e u) ∂μ) ≤ ENNReal.ofReal (4 * L * Real.exp (-T / 2)) := by
    calc
      (∫⁻ u, ENNReal.ofReal (e u) ∂μ) = ∫⁻ r in Set.Ioi (0 : ℝ), μ {u | r < e u} := hkey
      _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (g r) :=
        setLIntegral_mono' measurableSet_Ioi hmeasure
      _ = ENNReal.ofReal (4 * L * Real.exp (-T / 2)) := hg_lint
  have he_int : Integrable e μ := by
    refine ⟨he.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hnorm : (fun u => ‖e u‖ₑ) = fun u => ENNReal.ofReal (e u) := by
      funext u
      exact Real.eNorm_eq_ofReal (logTruncationError_nonneg _ _ _)
    rw [hnorm]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  have hnonneg : 0 ≤ 4 * L * Real.exp (-T / 2) := by positivity
  rw [ENNReal.toReal_ofReal hnonneg] at hreal
  rw [← integral_eq_lintegral_of_nonneg_ae he_nn he.aestronglyMeasurable] at hreal
  exact ⟨he_int, hreal⟩

/-- Almost everywhere, truncation is the raw logarithm plus its excess. -/
theorem ae_truncatedLog_eq_log_add_error {t : ℝ → ℝ} {c T L : ℝ}
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - c| ≤ L * Real.sqrt |t c - t u|) :
    (fun u => truncatedLog T (t c) (t u)) =ᵐ[volume.restrict (Set.Icc 0 1)]
      fun u => Real.log |t c - t u| + logTruncationError T (t c) (t u) := by
  have hcoll : ∀ᵐ u ∂(volume.restrict (Set.Icc 0 1)), t c ≠ t u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      Measure.ae_ne (volume.restrict (Set.Icc 0 1)) c] with u hu huc
    intro heq
    exact huc (eq_of_quantile_modulus_of_eq hmod hu heq.symm)
  filter_upwards [hcoll] with u hu
  exact truncatedLog_eq_log_add_error_of_ne hu

/-- Truncated logarithmic kernels are integrable from their valley decomposition. -/
theorem integrableOn_truncatedLog {t : ℝ → ℝ} {c T : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (ht : MonotoneOn t (Set.Icc 0 1)) :
    IntegrableOn (fun u => truncatedLog T (t c) (t u)) (Set.Icc 0 1) := by
  obtain ⟨hdown, hup⟩ := truncatedLog_comp_valley hc ht
  obtain ⟨hp, hq, heq⟩ := valley_jordan hc hdown hup
  have hp' : IntervalIntegrable (valleyP (fun u => truncatedLog T (t c) (t u)) c) volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hq' : IntervalIntegrable (valleyQ (fun u => truncatedLog T (t c) (t u)) c) volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hpI := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (show (0 : ℝ) ≤ 1 by norm_num)).mp hp'
  have hqI := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (show (0 : ℝ) ≤ 1 by norm_num)).mp hq'
  exact (hpI.sub hqI).congr_fun (fun u hu => (heq u hu).symm) measurableSet_Icc

/-- The truncated potential is the raw potential plus the explicit tail. -/
theorem integral_truncatedLog_eq_add_error {t : ℝ → ℝ} {c T L : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (ht : MonotoneOn t (Set.Icc 0 1))
    (hL : 0 ≤ L)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - c| ≤ L * Real.sqrt |t c - t u|) :
    (∫ x in (0 : ℝ)..1, truncatedLog T (t c) (t x)) =
      (∫ x in (0 : ℝ)..1, Real.log |t c - t x|) +
        ∫ x in Set.Icc (0 : ℝ) 1, logTruncationError T (t c) (t x) := by
  obtain ⟨herrI, _⟩ := integrableOn_logTruncationError_and_integral_le (T := T) hL ht hmod
  have htrI := integrableOn_truncatedLog (T := T) hc ht
  have hrawI : IntegrableOn (fun u => Real.log |t c - t u|) (Set.Icc 0 1) := by
    have hd := htrI.sub herrI
    apply hd.congr
    filter_upwards [ae_truncatedLog_eq_log_add_error (T := T) (L := L) hmod] with u hu
    change truncatedLog T (t c) (t u) - logTruncationError T (t c) (t u) = Real.log |t c - t u|
    linarith
  have hset : (∫ u in Set.Icc (0 : ℝ) 1, truncatedLog T (t c) (t u)) =
      (∫ u in Set.Icc (0 : ℝ) 1, Real.log |t c - t u|) +
        ∫ u in Set.Icc (0 : ℝ) 1, logTruncationError T (t c) (t u) := by
    rw [← integral_add hrawI herrI]
    exact integral_congr_ae (ae_truncatedLog_eq_log_add_error (T := T) (L := L) hmod)
  simpa only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    ← integral_Icc_eq_integral_Ioc] using hset

/-- Raw-potential form of the explicit finite-degree quantile/nodal estimate. -/
theorem abs_eval_nodal_le_exp_quantile_of_modulus {t : ℝ → ℝ} {c T L : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (ht : MonotoneOn t (Set.Icc 0 1))
    (hL : 0 ≤ L)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - c| ≤ L * Real.sqrt |t c - t u|) (n : ℕ) :
    abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval (t c)) ≤
      Real.exp ((n + 1 : ℕ) *
        ((∫ x in (0 : ℝ)..1, Real.log |t c - t x|) +
          4 * L * Real.exp (-T / 2) + T / (n + 1 : ℕ))) := by
  have hupper := abs_eval_nodal_le_exp_truncated_quantile (T := T) hc ht n
  have hI := integral_truncatedLog_eq_add_error (T := T) (L := L) hc ht hL hmod
  have herr := integrableOn_logTruncationError_and_integral_le (T := T) hL ht hmod
  refine hupper.trans (Real.exp_monotone ?_)
  rw [hI]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [herr.2]

/-- Logarithmic-discrepancy form with the explicit `log(n+1)/(n+1)` rate. -/
theorem abs_eval_nodal_le_log_quantile_of_modulus {t : ℝ → ℝ} {c L : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (ht : MonotoneOn t (Set.Icc 0 1))
    (hL : 0 ≤ L)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - c| ≤ L * Real.sqrt |t c - t u|) (n : ℕ) :
    abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval (t c)) ≤
      Real.exp ((n + 1 : ℕ) *
        ((∫ x in (0 : ℝ)..1, Real.log |t c - t x|) +
          (4 * L + 2 * Real.log (n + 1 : ℕ)) / (n + 1 : ℕ))) := by
  let D : ℝ := (n + 1 : ℕ)
  have hD : 0 < D := by dsimp [D]; positivity
  have h := abs_eval_nodal_le_exp_quantile_of_modulus (T := 2 * Real.log D)
    hc ht hL hmod n
  have hexp : Real.exp (-(2 * Real.log D) / 2) = 1 / D := by
    rw [show -(2 * Real.log D) / 2 = -Real.log D by ring, Real.exp_neg, Real.exp_log hD]
    simp only [one_div]
  have heq : (∫ x in (0 : ℝ)..1, Real.log |t c - t x|) +
        4 * L * Real.exp (-(2 * Real.log D) / 2) + 2 * Real.log D / D =
      (∫ x in (0 : ℝ)..1, Real.log |t c - t x|) + (4 * L + 2 * Real.log D) / D := by
    rw [hexp]
    ring
  change abs ((Lagrange.nodal (Finset.range n)
      (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval (t c)) ≤
    Real.exp (D * ((∫ x in (0 : ℝ)..1, Real.log |t c - t x|) +
      4 * L * Real.exp (-(2 * Real.log D) / 2) + 2 * Real.log D / D)) at h
  rw [heq] at h
  exact h

end CD005Quantile

namespace CD005SimplePole

open Polynomial

variable {F : Type*} [Field F]
variable {ι : Type*}

/-- The nodal polynomial normalized to take value one at `R`. -/
def normalizedNodal (s : Finset ι) (v : ι → F) (R : F) : F[X] :=
  C ((Lagrange.nodal s v).eval R)⁻¹ * Lagrange.nodal s v

/-- The polynomial `(1-N)/(R-X)`, written using the monic divisor `X-R`. -/
def poleApprox (s : Finset ι) (v : ι → F) (R : F) : F[X] :=
  -((1 - normalizedNodal s v R) / (X - C R))

theorem eval_normalizedNodal {s : Finset ι} {v : ι → F} {R : F}
    (hN : (Lagrange.nodal s v).eval R ≠ 0) :
    (normalizedNodal s v R).eval R = 1 := by
  simp [normalizedNodal, hN]

theorem eval_normalizedNodal_at_node {s : Finset ι} {v : ι → F} {R : F}
    {i : ι} (hi : i ∈ s) : (normalizedNodal s v R).eval (v i) = 0 := by
  simp [normalizedNodal, Lagrange.eval_nodal_at_node hi]

theorem degree_normalizedNodal {s : Finset ι} {v : ι → F} {R : F}
    (hN : (Lagrange.nodal s v).eval R ≠ 0) :
    (normalizedNodal s v R).degree = #s := by
  rw [normalizedNodal, degree_C_mul (inv_ne_zero hN), Lagrange.degree_nodal]

/-- The defining polynomial identity for the simple-pole approximant. -/
theorem C_sub_X_mul_poleApprox {s : Finset ι} {v : ι → F} {R : F}
    (hN : (Lagrange.nodal s v).eval R ≠ 0) :
    (C R - X) * poleApprox s v R = 1 - normalizedNodal s v R := by
  have hroot : IsRoot (1 - normalizedNodal s v R) R := by
    rw [IsRoot, eval_sub, eval_one, eval_normalizedNodal hN, sub_self]
  have hdiv := hroot.mul_div_eq
  unfold poleApprox
  calc
    (C R - X) * -((1 - normalizedNodal s v R) / (X - C R)) =
        (X - C R) * ((1 - normalizedNodal s v R) / (X - C R)) := by ring
    _ = 1 - normalizedNodal s v R := hdiv

/-- The approximant interpolates the simple pole at every node. -/
theorem eval_poleApprox_at_node {s : Finset ι} {v : ι → F} {R : F}
    (hN : (Lagrange.nodal s v).eval R ≠ 0) {i : ι} (hi : i ∈ s) :
    (poleApprox s v R).eval (v i) = (R - v i)⁻¹ := by
  have h := congrArg (Polynomial.eval (v i)) (C_sub_X_mul_poleApprox hN)
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one,
    eval_normalizedNodal_at_node hi, sub_zero] at h
  have hRi : R - v i ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hR
    apply hN
    rw [hR]
    exact Lagrange.eval_nodal_at_node hi
  rw [← one_div, eq_div_iff hRi]
  linear_combination h

/-- The exact finite-degree simple-pole interpolation error. -/
theorem inv_sub_eval_poleApprox {s : Finset ι} {v : ι → F} {R z : F}
    (hN : (Lagrange.nodal s v).eval R ≠ 0) (hz : R - z ≠ 0) :
    (R - z)⁻¹ - (poleApprox s v R).eval z =
      (normalizedNodal s v R).eval z / (R - z) := by
  have h := congrArg (Polynomial.eval z) (C_sub_X_mul_poleApprox hN)
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one] at h
  have hp : (poleApprox s v R).eval z =
      (1 - (normalizedNodal s v R).eval z) / (R - z) := by
    apply (eq_div_iff hz).2
    linear_combination h
  rw [hp]
  field_simp [hz]
  ring

/-- In unnormalized form the error is `N(z)/(N(R)(R-z))`. -/
theorem inv_sub_eval_poleApprox_nodal {s : Finset ι} {v : ι → F} {R z : F}
    (hN : (Lagrange.nodal s v).eval R ≠ 0) (hz : R - z ≠ 0) :
    (R - z)⁻¹ - (poleApprox s v R).eval z =
      (Lagrange.nodal s v).eval z / ((Lagrange.nodal s v).eval R * (R - z)) := by
  rw [inv_sub_eval_poleApprox hN hz]
  simp only [normalizedNodal, eval_mul, eval_C]
  field_simp [hN, hz]

theorem degree_poleApprox_lt {s : Finset ι} {v : ι → F} {R : F}
    (hN : (Lagrange.nodal s v).eval R ≠ 0) :
    (poleApprox s v R).degree < #s := by
  have hdeg : (1 - normalizedNodal s v R).degree ≤ #s := by
    simpa [degree_normalizedNodal hN] using
      (degree_sub_le (1 : F[X]) (normalizedNodal s v R))
  by_cases hzero : 1 - normalizedNodal s v R = 0
  · rw [Nat.cast_withBot]
    have hP : poleApprox s v R = 0 := by simp [poleApprox, hzero]
    rw [hP, degree_zero]
    exact WithBot.bot_lt_coe _
  · calc
      (poleApprox s v R).degree =
          ((1 - normalizedNodal s v R) / (X - C R)).degree := by
            simp only [poleApprox, degree_neg]
      _ < (1 - normalizedNodal s v R).degree := by
            apply degree_div_lt hzero
            simp
      _ ≤ #s := hdeg

/-- The quotient is precisely the Lagrange interpolant of `1/(R-z)`. -/
theorem poleApprox_eq_interpolate [DecidableEq ι] {s : Finset ι} {v : ι → F} {R : F}
    (hvs : Set.InjOn v s) (hN : (Lagrange.nodal s v).eval R ≠ 0) :
    poleApprox s v R = Lagrange.interpolate s v (fun i => (R - v i)⁻¹) := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq s hvs
    (degree_poleApprox_lt hN) (Lagrange.degree_interpolate_lt _ hvs)
  intro i hi
  rw [eval_poleApprox_at_node hN hi, Lagrange.eval_interpolate_at_node _ hvs hi]

/-- Numerator and denominator bounds control the normalized nodal polynomial. -/
theorem abs_eval_normalizedNodal_le {s : Finset ι} {v : ι → ℝ} {R z A B : ℝ}
    (hB : 0 < B) (hnum : abs ((Lagrange.nodal s v).eval z) ≤ A)
    (hden : B ≤ abs ((Lagrange.nodal s v).eval R)) :
    abs ((normalizedNodal s v R).eval z) ≤ A / B := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hnum
  have hR : 0 < abs ((Lagrange.nodal s v).eval R) := hB.trans_le hden
  simp only [normalizedNodal, eval_mul, eval_C, abs_mul, abs_inv]
  rw [inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hnum hR.le).trans
    (by apply (div_le_div_iff₀ hR hB).2; nlinarith)

/-- Numerator and denominator bounds control the exact simple-pole error. -/
theorem abs_inv_sub_eval_poleApprox_le {s : Finset ι} {v : ι → ℝ} {R z A B : ℝ}
    (hN : (Lagrange.nodal s v).eval R ≠ 0) (hz : R - z ≠ 0)
    (hB : 0 < B) (hnum : abs ((Lagrange.nodal s v).eval z) ≤ A)
    (hden : B ≤ abs ((Lagrange.nodal s v).eval R)) :
    abs ((R - z)⁻¹ - (poleApprox s v R).eval z) ≤ A / (B * |R - z|) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hnum
  have hR : 0 < abs ((Lagrange.nodal s v).eval R) := hB.trans_le hden
  have hz' : 0 < |R - z| := abs_pos.mpr hz
  rw [inv_sub_eval_poleApprox_nodal hN hz, abs_div, abs_mul]
  calc
    abs ((Lagrange.nodal s v).eval z) /
        (abs ((Lagrange.nodal s v).eval R) * |R - z|) ≤
      A / (abs ((Lagrange.nodal s v).eval R) * |R - z|) := by gcongr
    _ ≤ A / (B * |R - z|) := by gcongr

end CD005SimplePole


#print axioms CD005Quantile.abs_eval_nodal_le_exp_truncated_quantile
#print axioms CD005Quantile.integrableOn_logTruncationError_and_integral_le
#print axioms CD005Quantile.abs_eval_nodal_le_exp_quantile_of_modulus
#print axioms CD005Quantile.abs_eval_nodal_le_log_quantile_of_modulus
#print axioms CD005SimplePole.poleApprox_eq_interpolate
