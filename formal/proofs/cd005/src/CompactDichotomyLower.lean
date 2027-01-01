import TransportResDecay
import UniformDichotomyLower
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar
open CD005ScalarEnvelope CD005Envelope CD005Condenser

namespace CD005Envelope

/-- `epsBE B >= 2^{-B}` for `B >= 1`. -/
lemma epsBE_ge_half_pow {B : ℕ} (hB : 1 ≤ B) :
    (1 / 2 : ℝ) ^ B ≤ epsBE B := by
  have hpos : (0 : ℝ) < ((2 ^ B - 1 : ℕ) : ℝ) := by
    apply Nat.cast_pos.mpr
    have hpow : 0 < 2 ^ B := pow_pos (by norm_num) B
    have hge : 2 ≤ 2 ^ B := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
    omega
  have hle : ((2 ^ B - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B := by
    exact_mod_cast Nat.sub_le (2 ^ B) 1
  have h2 : ((1 / 2 : ℝ) ^ B) = ((2 : ℝ) ^ B)⁻¹ := by
    rw [one_div, inv_pow]
  rw [h2, epsBE]
  simpa only [one_div] using one_div_le_one_div_of_le hpos hle

/-- Uniform exponential decay of the quantization/polynomial error in the
second dichotomy channel, assuming a strict positive lower bound on the growth
rate `Pfun`. -/
lemma eventually_second_channel_error_dominated {Pmin δ C3 C4 : ℝ}
    (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) (hδP : δ < Pmin) :
    ∀ᶠ n : ℕ in atTop,
      (C3 + C4 * ((n : ℝ) + 1)) *
        Real.exp (-(((n : ℝ) + 2) * (Pmin - δ))) ≤ 1 / 2 := by
  have hPpos : 0 < Pmin - δ := sub_pos.mpr hδP
  have hbase : (1 : ℝ) * Real.exp (-(Pmin - δ)) < 1 := by
    rw [one_mul]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (CD005ScalarEnvelope.eventually_const_mul_poly_pow_exp_le
      (a := (1 : ℝ)) (r := -(Pmin - δ)) (C := C3 + C4) (ε := 1 / 2)
      (by norm_num) (by linarith) (by norm_num) hbase)
  refine Filter.eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  have hstep := hN n hn
  have hrewrite : (C3 + C4) * ((n : ℝ) + 2) * (1 : ℝ) ^ (n + 1) *
      Real.exp (((n : ℝ) + 2) * (-(Pmin - δ))) =
      (C3 + C4) * ((n : ℝ) + 2) *
        Real.exp (-(((n : ℝ) + 2) * (Pmin - δ))) := by
    rw [one_pow, mul_one]
    congr 2
    ring
  rw [hrewrite] at hstep
  have hcoef_nonneg : 0 ≤ Real.exp (-(((n : ℝ) + 2) * (Pmin - δ))) :=
    (Real.exp_pos _).le
  have hle : C3 + C4 * ((n : ℝ) + 1) ≤ (C3 + C4) * ((n : ℝ) + 2) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hle hcoef_nonneg
  exact hmul.trans hstep

/-- Concrete compact-`c` instantiation of the uniform dichotomy lower bound for
`analyticE`.  The only geometric inputs are the compact parameter set `K`, the
strict rate gap `δ < I-J`, continuity of `I,J`, and two explicit exponential
base inequalities controlling the transport remainder. -/
theorem concrete_analyticE_log_lower_uniform_on_compact
    {s δ Jplus Xmax η : ℝ} {K : Set ℝ}
    (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (hK : IsCompact K) (hδ : 0 < δ)
    (hdom : ∀ c ∈ K, A s < c ∧ c < -1)
    (hgap : ∀ c ∈ K, δ < Iint (A s) c - Jint (A s) (R s) c)
    (hI : ContinuousOn (fun c => Iint (A s) c) K)
    (hJ : ContinuousOn (fun c => Jint (A s) (R s) c) K)
    (hJplus : ∀ c ∈ K, Jint (A s) (R s) c + δ ≤ Jplus)
    (hJplus_nonneg : 0 ≤ Jplus)
    (hy : yBandMax s / 2 * Real.exp Jplus < 1)
    (hpole : poleRz (R s) * Real.exp Jplus < 1)
    (hη : 0 < η) (hδX : δ * Xmax / 2 ≤ η / 4) :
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
  -- common constants and common eventual cutoff from m6's compact dichotomy
  obtain ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hfam⟩ :=
    analyticE_dichotomy_uniform_on_compact hs0 hs8 hK hδ hdom hgap hI hJ
  -- uniform bound on the growth-rate gap from compactness
  have hPcont : ContinuousOn
      (fun c => Iint (A s) c - Jint (A s) (R s) c) K := hI.sub hJ
  have hPmin_exists : ∃ Pmin : ℝ, δ < Pmin ∧
      ∀ c ∈ K, Pmin ≤ Iint (A s) c - Jint (A s) (R s) c := by
    by_cases hne : K.Nonempty
    · obtain ⟨c0, hc0, hmin⟩ := hK.exists_isMinOn hne hPcont
      refine ⟨Iint (A s) c0 - Jint (A s) (R s) c0, hgap c0 hc0, ?_⟩
      intro c hc
      exact hmin hc
    · refine ⟨δ + 1, by linarith, ?_⟩
      intro c hc
      exact (hne ⟨c, hc⟩).elim
  obtain ⟨Pmin, hδPmin, hPmin⟩ := hPmin_exists
  -- `hErr1` uniformly on `K`
  have hErr1_uniform : ∀ᶠ n : ℕ in atTop, ∀ c ∈ K,
      C2 * ((n : ℝ) + 2) * transportRes s n *
        Real.exp (((n : ℝ) + 2) * (Jint (A s) (R s) c + δ)) ≤ 1 / 2 := by
    have hbase := transportRes_eventually_dominated (s := s) (J := Jplus - δ)
      (δ := δ) (C2 := C2) hs0 hs8 hC2 hδ
      (by simpa [sub_add_cancel] using hy)
      (by simpa [sub_add_cancel] using hpole)
    filter_upwards [hbase] with n hn c hcK
    have hJc := hJplus c hcK
    have hm_nonneg : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
    have hexp_le : Real.exp (((n : ℝ) + 2) * (Jint (A s) (R s) c + δ)) ≤
        Real.exp (((n : ℝ) + 2) * Jplus) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hJc hm_nonneg
    have htr_nonneg : 0 ≤ transportRes s n := transportRes_nonneg hs0 hs8 n
    have hcoef_nonneg : 0 ≤ C2 * ((n : ℝ) + 2) * transportRes s n := by positivity
    have hJeq : ((n : ℝ) + 2) * Jplus =
        ((n : ℝ) + 2) * ((Jplus - δ) + δ) := by ring
    have htarget := hn
    -- compare with the `Jplus - δ` bound
    calc C2 * ((n : ℝ) + 2) * transportRes s n *
          Real.exp (((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))
        ≤ C2 * ((n : ℝ) + 2) * transportRes s n *
            Real.exp (((n : ℝ) + 2) * Jplus) :=
          mul_le_mul_of_nonneg_left hexp_le hcoef_nonneg
      _ = C2 * ((n : ℝ) + 2) * transportRes s n *
            Real.exp (((n : ℝ) + 2) * ((Jplus - δ) + δ)) := by rw [hJeq]
      _ ≤ 1 / 2 := htarget
  -- `hErr2` uniformly on `K`
  have hErr2_uniform : ∀ᶠ n : ℕ in atTop, ∀ c ∈ K,
      (C3 + C4 * ((n : ℝ) + 1)) *
        Real.exp (-(((n : ℝ) + 2) *
          ((Iint (A s) c - Jint (A s) (R s) c) - δ))) ≤ 1 / 2 := by
    have hbase := eventually_second_channel_error_dominated
      (Pmin := Pmin) (δ := δ) (C3 := C3) (C4 := C4)
      hC3.le hC4.le hδPmin
    filter_upwards [hbase] with n hn c hcK
    have hPc_ge := hPmin c hcK
    have hm_nonneg : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
    have hexp_le : Real.exp (-(((n : ℝ) + 2) *
          ((Iint (A s) c - Jint (A s) (R s) c) - δ))) ≤
        Real.exp (-(((n : ℝ) + 2) * (Pmin - δ))) := by
      apply Real.exp_le_exp.mpr
      have h1 : Pmin - δ ≤
          (Iint (A s) c - Jint (A s) (R s) c) - δ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hm_nonneg
      linarith
    have hcoef_nonneg : 0 ≤ C3 + C4 * ((n : ℝ) + 1) := by positivity
    exact (mul_le_mul_of_nonneg_left hexp_le hcoef_nonneg).trans hn
  -- assemble via the uniform dichotomy-to-log theorem
  have hdich_uniform : ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → ∀ c, c ∈ K →
      (Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) ≤
          C1 * ((n : ℝ) + 2) * analyticE s n B +
            C2 * ((n : ℝ) + 2) * transportRes s n) ∨
      (Real.exp (((n : ℝ) + 2) *
          ((Iint (A s) c - Jint (A s) (R s) c) - δ)) ≤
          C3 * (1 + analyticE s n B / (epsBE B * gainNorm s)) +
            C4 * ((n : ℝ) + 1)) := by
    filter_upwards [hfam] with n hn B hB c hcK
    exact hn B hB c hcK
  exact CD005ScalarEnvelope.log_lower_of_dichotomy_or_uniform
    (E := fun n B => analyticE s n B)
    (K := K) (Jfun := fun c => Jint (A s) (R s) c)
    (Pfun := fun c => Iint (A s) c - Jint (A s) (R s) c)
    (δ := δ) (JM := Jplus) (gainNorm := gainNorm s) (Xmax := Xmax) (η := η)
    (epsErr := transportRes s) (epsQ := epsBE)
    hC1 hC2 hC3 hC4 hδ hJplus_nonneg hJplus
    (fun c hc => hgap c hc) (gainNorm_pos hs0 hs8) hη hδX
    (fun B hB => epsBE_ge_half_pow hB)
    hdich_uniform hErr1_uniform hErr2_uniform

end CD005Envelope
