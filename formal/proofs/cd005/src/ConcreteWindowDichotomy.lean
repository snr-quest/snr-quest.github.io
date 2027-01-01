import WindowCrudeBounds
import CompactDichotomyLower
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar
open CD005ScalarEnvelope CD005Envelope CD005Condenser

namespace CD005Envelope

/-- Concrete compact-window lower bound in the `maxRate` envelope, with the
transport-remainder base inequalities discharged from the window and from a
strict compact positive growth gap.  The constant `δ` is chosen small enough
for both the rate gap and the `(A,c)` domain gap. -/
theorem exists_delta_analyticE_log_lower_uniform_on_compact_window
    {s Xmax η : ℝ} {K : Set ℝ}
    (hsW : s ∈ Set.Icc sLo sHi)
    (hK : IsCompact K)
    (hdomK : ∀ c ∈ K, A s < c ∧ c < -1)
    (hPpos : ∀ c ∈ K, 0 < Iint (A s) c - Jint (A s) (R s) c)
    (hI : ContinuousOn (fun c => Iint (A s) c) K)
    (hJ : ContinuousOn (fun c => Jint (A s) (R s) c) K)
    (hη : 0 < η) (hXmax : 0 < Xmax) :
    ∃ δ : ℝ, 0 < δ ∧ δ * Xmax / 2 ≤ η / 4 ∧
      ∃ N0 C0 : ℕ, 0 < C0 ∧
        ∀ n : ℕ, N0 ≤ n → ∀ B : ℕ, 1 ≤ B → ∀ C : ℕ, C0 ≤ C →
          allowed C (Plan.mk n B) → x C (Plan.mk n B) ≤ Xmax →
          ∀ c ∈ K,
            -Real.sqrt (C : ℝ) *
                maxRate (Jint (A s) (R s) c)
                  (Iint (A s) c - Jint (A s) (R s) c) (x C (Plan.mk n B)) -
              η * Real.sqrt (C : ℝ) ≤
            Real.log (analyticE s n B) := by
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hsW.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hsW.2) (by norm_num)
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  let I0 : ℝ := Real.log (1 / poleRz (R s))
  have hI0pos : 0 < I0 := by
    dsimp only [I0]
    rw [log_one_div_poleRz hR1]
    exact arcoshLog_pos hR1
  have hy_le_pole := yBandMax_half_le_poleRz_window hsW
  have hpole_lt_one : poleRz (R s) < 1 := poleRz_lt_one hR1
  have hrpos : 0 < poleRz (R s) := poleRz_pos hR1
  by_cases hne : K.Nonempty
  · -- nonempty compact K: construct the small rate gap `δ` and `Jplus`
    have hPcont : ContinuousOn
        (fun c => Iint (A s) c - Jint (A s) (R s) c) K := hI.sub hJ
    obtain ⟨cmin, hcmin, hminP⟩ := hK.exists_isMinOn hne hPcont
    have hPmin_pos : 0 < Iint (A s) cmin - Jint (A s) (R s) cmin :=
      hPpos cmin hcmin
    obtain ⟨cmax, hcmax, hmaxJ⟩ := hK.exists_isMaxOn hne hJ
    have hJmax_lt : Jint (A s) (R s) cmax < I0 := by
      have hd := hdomK cmax hcmax
      dsimp only [I0]
      exact Jint_lt_log_one_div_poleRz hd.1 hd.2 hR1
    let Pmin : ℝ := Iint (A s) cmin - Jint (A s) (R s) cmin
    let Jmax : ℝ := Jint (A s) (R s) cmax
    let δ : ℝ := min (Pmin / 2) (min ((I0 - Jmax) / 2) (η / (4 * Xmax)))
    have hδpos : 0 < δ := by
      dsimp only [δ]
      apply lt_min
      · positivity
      · apply lt_min
        · linarith
        · positivity
    have hδP : ∀ c ∈ K, δ < Iint (A s) c - Jint (A s) (R s) c := by
      intro c hcK
      have hle : Pmin ≤ Iint (A s) c - Jint (A s) (R s) c := hminP hcK
      have hδle : δ ≤ Pmin / 2 := min_le_left _ _
      linarith
    have hδJ : Jmax + δ < I0 := by
      have hδle : δ ≤ (I0 - Jmax) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hδX : δ * Xmax / 2 ≤ η / 4 := by
      have hδle : δ ≤ η / (4 * Xmax) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hmul : δ * Xmax ≤ η / 4 := by
        calc δ * Xmax ≤ (η / (4 * Xmax)) * Xmax :=
              mul_le_mul_of_nonneg_right hδle hXmax.le
          _ = η / 4 := by field_simp [hXmax.ne']
      nlinarith
    let Jplus : ℝ := max 0 ((Jmax + δ + I0) / 2)
    have hJplus_nonneg : 0 ≤ Jplus := le_max_left _ _
    have hJplus_lt_I0 : Jplus < I0 := by
      dsimp only [Jplus]
      rw [max_lt_iff]
      constructor
      · exact hI0pos
      · linarith
    have hJplus : ∀ c ∈ K, Jint (A s) (R s) c + δ ≤ Jplus := by
      intro c hcK
      have hle : Jint (A s) (R s) c ≤ Jmax := hmaxJ hcK
      have hmid : (Jmax + δ + I0) / 2 ≤ Jplus := le_max_right _ _
      linarith
    have hpole : poleRz (R s) * Real.exp Jplus < 1 := by
      have hexp_lt : Real.exp Jplus < Real.exp I0 := Real.exp_lt_exp.mpr hJplus_lt_I0
      have hI0exp : Real.exp I0 = 1 / poleRz (R s) := by
        dsimp only [I0]
        exact Real.exp_log (by positivity)
      have hmul := mul_lt_mul_of_pos_left hexp_lt hrpos
      rw [hI0exp] at hmul
      have hcancel : poleRz (R s) * (1 / poleRz (R s)) = 1 := by
        field_simp [hrpos.ne']
      linarith
    have hy : yBandMax s / 2 * Real.exp Jplus < 1 := by
      have hexp_pos : 0 < Real.exp Jplus := Real.exp_pos _
      have hle : yBandMax s / 2 * Real.exp Jplus ≤ poleRz (R s) * Real.exp Jplus :=
        mul_le_mul_of_nonneg_right hy_le_pole hexp_pos.le
      linarith
    obtain ⟨N0, C0, hC0pos, hbound⟩ :=
      concrete_analyticE_log_lower_uniform_on_compact
        (s := s) (δ := δ) (Jplus := Jplus) (Xmax := Xmax) (η := η) (K := K)
        hs0 hs8 hK hδpos hdomK hδP hI hJ hJplus hJplus_nonneg hy hpole hη hδX
    exact ⟨δ, hδpos, hδX, N0, C0, hC0pos, hbound⟩
  · -- empty K: choose arbitrary small δ and Jplus = 0
    let δ : ℝ := min (1 / 2) (η / (4 * Xmax))
    have hδpos : 0 < δ := by
      dsimp only [δ]
      apply lt_min (by norm_num) (by positivity)
    have hδX : δ * Xmax / 2 ≤ η / 4 := by
      have hδle : δ ≤ η / (4 * Xmax) := min_le_right _ _
      have hmul : δ * Xmax ≤ η / 4 := by
        calc δ * Xmax ≤ (η / (4 * Xmax)) * Xmax :=
              mul_le_mul_of_nonneg_right hδle hXmax.le
          _ = η / 4 := by field_simp [hXmax.ne']
      nlinarith
    have hJplus : ∀ c ∈ K, Jint (A s) (R s) c + δ ≤ (0 : ℝ) := by
      intro c hcK
      exact (hne ⟨c, hcK⟩).elim
    have hpole : poleRz (R s) * Real.exp (0 : ℝ) < 1 := by
      simpa using hpole_lt_one
    have hy : yBandMax s / 2 * Real.exp (0 : ℝ) < 1 := by
      have hy' := yBandMax_window_crude hsW
      simp only [Real.exp_zero, mul_one]
      linarith
    obtain ⟨N0, C0, hC0pos, hbound⟩ :=
      concrete_analyticE_log_lower_uniform_on_compact
        (s := s) (δ := δ) (Jplus := 0) (Xmax := Xmax) (η := η) (K := K)
        hs0 hs8 hK hδpos hdomK (fun c hc => (hne ⟨c, hc⟩).elim) hI hJ
        hJplus le_rfl hy hpole hη hδX
    exact ⟨δ, hδpos, hδX, N0, C0, hC0pos, hbound⟩

end CD005Envelope
