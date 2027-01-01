import Probe16
import NearUniformity
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope CD005Condenser

namespace CD005Envelope

/-- The elementary two-channel lower bound used in the positivity proof,
retained quantitatively. -/
theorem analyticE_ge_elementary_min {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {n B : ℕ} (_hB : 1 ≤ B) :
    min (Real.sqrt (2 * s) / 2) (epsBE B * gainNorm s * (1 / 48)) ≤
      analyticE s n B := by
  apply le_analyticE
  intro c
  by_cases hsmall : (∑ k : Fin (n + 1), |c k|) ≤ 1 / 48
  · have hb := abs_approxE_sub_sqrt_le_small hs0 hs8 c hsmall
    have h1 : min (Real.sqrt (2 * s) / 2) (epsBE B * gainNorm s * (1 / 48)) ≤
        approxE s c := (min_le_left _ _).trans hb
    exact h1.trans (le_add_of_nonneg_right (quantE_nonneg s B c))
  · have hge : (1 / 48 : ℝ) ≤ ∑ k : Fin (n + 1), |c k| := le_of_not_ge hsmall
    have hquant : epsBE B * gainNorm s * (1 / 48) ≤ quantE s B c := by
      unfold quantE
      exact mul_le_mul_of_nonneg_left hge (lambda_nonneg s B)
    exact (min_le_right _ _).trans
      (hquant.trans (le_add_of_nonneg_left (approxE_nonneg s c)))

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma epsBE_ge_two_pow_neg {B : ℕ} (hB : 1 ≤ B) :
    ((2 : ℝ) ^ B)⁻¹ ≤ epsBE B := by
  have hpos : (0 : ℝ) < ((2 ^ B - 1 : ℕ) : ℝ) := by
    apply Nat.cast_pos.mpr
    have hpow : 0 < 2 ^ B := pow_pos (by norm_num) B
    have hge : 2 ≤ 2 ^ B := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
    omega
  have hle : ((2 ^ B - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B := by
    exact_mod_cast Nat.sub_le (2 ^ B) 1
  simpa only [epsBE, one_div] using one_div_le_one_div_of_le hpos hle

lemma neg_bits_log_two_le_log_epsBE {B : ℕ} (hB : 1 ≤ B) :
    -(B : ℝ) * Real.log 2 ≤ Real.log (epsBE B) := by
  have h := epsBE_ge_two_pow_neg hB
  have hpos : 0 < ((2 : ℝ) ^ B)⁻¹ := by positivity
  have hlog := Real.log_le_log hpos h
  rw [Real.log_inv, Real.log_pow] at hlog
  simpa [neg_mul] using hlog

lemma bits_log_two_le_of_allowed {C : ℕ} {p : Plan} (_hC : 0 < C)
    (hp : allowed C p) :
    (p.bits : ℝ) * Real.log 2 ≤ (C : ℝ) / (samples p : ℝ) * Real.log 2 := by
  have hsamples : 0 < samples p := by dsimp [samples]; omega
  have hle : (samples p : ℝ) * p.bits ≤ (C : ℝ) := by exact_mod_cast hp.2
  have hdiv : (p.bits : ℝ) ≤ (C : ℝ) / (samples p : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hsamples)]
    simpa [mul_comm] using hle
  exact mul_le_mul_of_nonneg_right hdiv log_two_pos'.le

lemma sqrt_mul_log_two_div_x {C : ℕ} (hC : 0 < C) (p : Plan) :
    Real.sqrt C * (Real.log 2 / x C p) =
      (C : ℝ) / (samples p : ℝ) * Real.log 2 := by
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hsqrt : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCr
  have hx : 0 < x C p := CD005Gap.x_pos hC p
  unfold x
  field_simp [hsqrt.ne']
  rw [Real.sq_sqrt hCr.le]

/-- Logarithmic form of the elementary bound, with the exact budget exponent
in the quantization channel. -/
theorem log_analyticE_ge_elementary_min {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {C : ℕ} (hC : 0 < C) {p : Plan} (hp : allowed C p) :
    min (Real.log (Real.sqrt (2 * s) / 2))
      (-((C : ℝ) / (samples p : ℝ) * Real.log 2) +
        Real.log (gainNorm s * (1 / 48))) ≤ Real.log (analyticE s p.n p.bits) := by
  have hB : 1 ≤ p.bits := by have := hp.1; omega
  have hd : 0 < Real.sqrt (2 * s) / 2 := by positivity
  have hq : 0 < epsBE p.bits * gainNorm s * (1 / 48) := by
    exact mul_pos (mul_pos (epsBE_pos hB) (gainNorm_pos hs0 hs8)) (by norm_num)
  have hbase := analyticE_ge_elementary_min (n := p.n) hs0 hs8 hB
  have hbits := neg_bits_log_two_le_log_epsBE hB
  have hallowed := bits_log_two_le_of_allowed hC hp
  have hk : 0 < gainNorm s * (1 / 48) :=
    mul_pos (gainNorm_pos hs0 hs8) (by norm_num)
  have hlogq : Real.log (epsBE p.bits * gainNorm s * (1 / 48)) =
      Real.log (epsBE p.bits) + Real.log (gainNorm s * (1 / 48)) := by
    rw [show epsBE p.bits * gainNorm s * (1 / 48) =
      epsBE p.bits * (gainNorm s * (1 / 48)) by ring]
    exact Real.log_mul (epsBE_pos hB).ne' hk.ne'
  have hBq : -((C : ℝ) / (samples p : ℝ) * Real.log 2) +
      Real.log (gainNorm s * (1 / 48)) ≤
        Real.log (epsBE p.bits * gainNorm s * (1 / 48)) := by
    rw [hlogq]
    linarith
  have hmin : min (Real.log (Real.sqrt (2 * s) / 2))
      (-((C : ℝ) / (samples p : ℝ) * Real.log 2) +
        Real.log (gainNorm s * (1 / 48))) ≤
      min (Real.log (Real.sqrt (2 * s) / 2))
        (Real.log (epsBE p.bits * gainNorm s * (1 / 48))) :=
    min_le_min le_rfl hBq
  have hlogmin : Real.log (min (Real.sqrt (2 * s) / 2)
      (epsBE p.bits * gainNorm s * (1 / 48))) =
      min (Real.log (Real.sqrt (2 * s) / 2))
        (Real.log (epsBE p.bits * gainNorm s * (1 / 48))) := by
    rcases le_total (Real.sqrt (2 * s) / 2)
      (epsBE p.bits * gainNorm s * (1 / 48)) with h | h
    · rw [min_eq_left h, min_eq_left (Real.log_le_log hd h)]
    · rw [min_eq_right h, min_eq_right (Real.log_le_log hq h)]
  have hlogbase := Real.log_le_log (lt_min hd hq) hbase
  rw [hlogmin] at hlogbase
  exact hmin.trans hlogbase

/-- The quantization envelope is a lower bound on `log analyticE` with an
arbitrarily small additive loss per `sqrt C`, uniformly over allowed plans. -/
theorem exists_budget_log_analyticE_ge_quant {s : ℝ} (hs0 : 0 < s)
    (hs8 : s < 1 / 8) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C → ∀ p : Plan, allowed C p →
      -Real.sqrt C * (Real.log 2 / x C p) - η * Real.sqrt C ≤
        Real.log (analyticE s p.n p.bits) := by
  let K : ℝ := (|Real.log (Real.sqrt (2 * s) / 2)| +
    |Real.log (gainNorm s * (1 / 48))|) / η + 1
  have hK : 0 < K := by positivity
  obtain ⟨C₀, hC₀, hC⟩ := CD005NearUniformity.exists_sqrt_gt K hK
  refine ⟨C₀, hC₀, ?_⟩
  intro C hCC p hp
  have hCpos : 0 < C := hC₀.trans_le hCC
  have hsqrt := hC C hCC
  have hlog := log_analyticE_ge_elementary_min hs0 hs8 hCpos hp
  have hKη : |Real.log (Real.sqrt (2 * s) / 2)| +
      |Real.log (gainNorm s * (1 / 48))| < η * Real.sqrt C := by
    have hdiv : (|Real.log (Real.sqrt (2 * s) / 2)| +
        |Real.log (gainNorm s * (1 / 48))|) / η < Real.sqrt C := by linarith
    simpa [mul_comm] using (div_lt_iff₀ hη).mp hdiv
  have hd : -η * Real.sqrt C ≤ Real.log (Real.sqrt (2 * s) / 2) := by
    have habs := neg_abs_le (Real.log (Real.sqrt (2 * s) / 2))
    have hle : |Real.log (Real.sqrt (2 * s) / 2)| ≤
        |Real.log (Real.sqrt (2 * s) / 2)| + |Real.log (gainNorm s * (1 / 48))| :=
      le_add_of_nonneg_right (abs_nonneg _)
    linarith
  have hk : -η * Real.sqrt C ≤ Real.log (gainNorm s * (1 / 48)) := by
    have habs := neg_abs_le (Real.log (gainNorm s * (1 / 48)))
    have hle : |Real.log (gainNorm s * (1 / 48))| ≤
        |Real.log (Real.sqrt (2 * s) / 2)| + |Real.log (gainNorm s * (1 / 48))| :=
      le_add_of_nonneg_left (abs_nonneg _)
    linarith
  have hxpos : 0 < x C p := CD005Gap.x_pos hCpos p
  have hq : (0 : ℝ) ≤ (C : ℝ) / (samples p : ℝ) * Real.log 2 := by
    have hs : 0 < samples p := by dsimp [samples]; omega
    positivity
  have htarget : -Real.sqrt C * (Real.log 2 / x C p) - η * Real.sqrt C =
      -((C : ℝ) / (samples p : ℝ) * Real.log 2) - η * Real.sqrt C := by
    rw [neg_mul, sqrt_mul_log_two_div_x hCpos]
  rw [htarget]
  by_cases hle : Real.log (Real.sqrt (2 * s) / 2) ≤
      -((C : ℝ) / (samples p : ℝ) * Real.log 2) + Real.log (gainNorm s * (1 / 48))
  · rw [min_eq_left hle] at hlog
    exact hlog.trans' (by linarith)
  · have hlt := lt_of_not_ge hle
    rw [min_eq_right hlt.le] at hlog
    exact hlog.trans' (by linarith)

end CD005Envelope

#print axioms CD005Envelope.exists_budget_log_analyticE_ge_quant
