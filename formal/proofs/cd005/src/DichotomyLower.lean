import ScalarEnvelope
import Mathlib.Analysis.Complex.CauchyIntegral
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar
open CD005ScalarEnvelope

namespace CD005ScalarEnvelope

/-- Elementary sublinear bound `log(C+2) <= eps * sqrt C` eventually. -/
lemma exists_log_succ_le_mul_sqrt {ε : ℝ} (hε : 0 < ε) :
    ∃ C0 : ℕ, 1 ≤ C0 ∧ ∀ C : ℕ, C0 ≤ C →
      Real.log ((C : ℝ) + 2) ≤ ε * Real.sqrt (C : ℝ) := by
  have hlitt := isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)
  have hsmall : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x‖ ≤ (ε / 4) * ‖x ^ (1 / 2 : ℝ)‖ :=
    (Asymptotics.isLittleO_iff.mp hlitt) (by positivity)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨N, hN⟩ := exists_nat_gt (max R (2 : ℝ))
  have hNgt2 : (2 : ℕ) < N := by
    have : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    exact_mod_cast this
  refine ⟨N, by omega, ?_⟩
  intro C hC
  have hCR : (C : ℝ) ≥ R := by
    have hC' : (N : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have hN' : R ≤ (N : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hN)
    linarith
  have hC2 : (C : ℝ) ≥ 2 := by
    have hN' : (2 : ℝ) ≤ (N : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hN)
    have hC' : (N : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    linarith
  have hxR : (C : ℝ) + 2 ≥ R := by linarith
  have hbound := hR ((C : ℝ) + 2) hxR
  have hargpos : 0 < (C : ℝ) + 2 := by linarith
  have hlognn : 0 ≤ Real.log ((C : ℝ) + 2) :=
    Real.log_nonneg (by linarith)
  have hrpow_nonneg : 0 ≤ ((C : ℝ) + 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg hargpos.le _
  have hrewrite1 : ‖Real.log ((C : ℝ) + 2)‖ = Real.log ((C : ℝ) + 2) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hlognn]
  have hrewrite2 : ‖((C : ℝ) + 2) ^ (1 / 2 : ℝ)‖ =
      Real.sqrt ((C : ℝ) + 2) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg, Real.sqrt_eq_rpow]
  rw [hrewrite1, hrewrite2] at hbound
  have hsqrt_le : Real.sqrt ((C : ℝ) + 2) ≤ 2 * Real.sqrt (C : ℝ) := by
    have hCpos : 0 ≤ (C : ℝ) := by positivity
    have hsq1 : Real.sqrt ((C : ℝ) + 2) ^ 2 = (C : ℝ) + 2 :=
      Real.sq_sqrt (by linarith)
    have hsq2 : (2 * Real.sqrt (C : ℝ)) ^ 2 = 4 * (C : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hCpos]
      norm_num
    have hle : Real.sqrt ((C : ℝ) + 2) ^ 2 ≤ (2 * Real.sqrt (C : ℝ)) ^ 2 := by
      rw [hsq1, hsq2]
      linarith
    by_contra hnot
    have hlt : 2 * Real.sqrt (C : ℝ) < Real.sqrt ((C : ℝ) + 2) := lt_of_not_ge hnot
    have hsq_lt : (2 * Real.sqrt (C : ℝ)) ^ 2 < Real.sqrt ((C : ℝ) + 2) ^ 2 := by
      nlinarith [Real.sqrt_nonneg ((C : ℝ) + 2), Real.sqrt_nonneg (C : ℝ)]
    linarith
  have hstep1 : (ε / 4) * Real.sqrt ((C : ℝ) + 2) ≤
      (ε / 4) * (2 * Real.sqrt (C : ℝ)) :=
    mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hstep2 : (ε / 4) * (2 * Real.sqrt (C : ℝ)) =
      (ε / 2) * Real.sqrt (C : ℝ) := by ring
  have hstep3 : (ε / 2) * Real.sqrt (C : ℝ) ≤ ε * Real.sqrt (C : ℝ) := by
    have hsq : 0 ≤ Real.sqrt (C : ℝ) := Real.sqrt_nonneg _
    nlinarith
  linarith [hbound, hstep1, hstep2, hstep3]


/-- The larger of the two dichotomy exponents at fixed `(J,P,x)`. -/
def maxRate (J P x : ℝ) : ℝ := max (J * x / 2) (Real.log 2 / x - P * x / 2)

/-- Pure arithmetic absorption for the approximation-dominated case. -/
lemma exp_bound_case1
    {Jc δ C1 M η sqrtC x Xmax : ℝ} {n Cnat : ℕ}
    (hC1pos : 0 < C1) (hsqrtpos : 0 < sqrtC) (hδpos : 0 < δ) (hηpos : 0 < η)
    (hmx : (n : ℝ) + 2 = x * sqrtC / 2 + 3 / 2)
    (hxX : x ≤ Xmax) (hδX : δ * Xmax / 2 ≤ η / 4)
    (hM : Jc * x / 2 ≤ M)
    (hmle : (n : ℝ) + 2 ≤ (Cnat : ℝ) + 2)
    (hConst1 : 3 * (Jc + δ) / 2 + |Real.log (2 * C1)| ≤
      (η / 4) * sqrtC)
    (hLogC : Real.log ((Cnat : ℝ) + 2) ≤ (η / 4) * sqrtC) :
    ((n : ℝ) + 2) * (Jc + δ) +
        Real.log (2 * C1 * ((n : ℝ) + 2)) ≤
      sqrtC * (M + η) := by
  have hmpos : 0 < (n : ℝ) + 2 := by positivity
  have h2C1 : 0 < 2 * C1 := by positivity
  have hlogm : Real.log (2 * C1 * ((n : ℝ) + 2)) ≤
      |Real.log (2 * C1)| + (η / 4) * sqrtC := by
    rw [Real.log_mul h2C1.ne' hmpos.ne']
    have habs : Real.log (2 * C1) ≤ |Real.log (2 * C1)| := le_abs_self _
    have hlogC2 : Real.log ((n : ℝ) + 2) ≤ Real.log ((Cnat : ℝ) + 2) :=
      Real.log_le_log hmpos hmle
    linarith
  have hδx : δ * x / 2 ≤ η / 4 := by
    have hδxX : δ * x / 2 ≤ δ * Xmax / 2 := by
      have h := mul_le_mul_of_nonneg_left hxX hδpos.le
      linarith
    linarith
  have hpiece : x * (Jc + δ) / 2 = Jc * x / 2 + δ * x / 2 := by ring
  have hmulM : sqrtC * (Jc * x / 2) ≤ sqrtC * M :=
    mul_le_mul_of_nonneg_left hM hsqrtpos.le
  have hmulδ : sqrtC * (δ * x / 2) ≤ sqrtC * (η / 4) :=
    mul_le_mul_of_nonneg_left hδx hsqrtpos.le
  have hcomb : ((n : ℝ) + 2) * (Jc + δ) +
      Real.log (2 * C1 * ((n : ℝ) + 2)) ≤
      sqrtC * (Jc * x / 2) + sqrtC * (δ * x / 2) +
        (3 * (Jc + δ) / 2 + |Real.log (2 * C1)|) +
        (η / 4) * sqrtC := by
    have hm : ((n : ℝ) + 2) * (Jc + δ) =
        sqrtC * (x * (Jc + δ) / 2) + 3 * (Jc + δ) / 2 := by
      rw [hmx]
      ring
    rw [hm]
    rw [hpiece]
    linarith [hlogm]
  have hsum1 : sqrtC * (Jc * x / 2) + sqrtC * (δ * x / 2) ≤
      sqrtC * M + sqrtC * (η / 4) := by linarith
  have hsum2 : 3 * (Jc + δ) / 2 + |Real.log (2 * C1)| ≤
      (η / 4) * sqrtC := hConst1
  have hstep : ((n : ℝ) + 2) * (Jc + δ) +
      Real.log (2 * C1 * ((n : ℝ) + 2)) ≤
      sqrtC * M + sqrtC * (η / 4) + (η / 4) * sqrtC +
        (η / 4) * sqrtC := by
    linarith [hcomb, hsum1, hsum2, hLogC]
  have hrew : sqrtC * M + sqrtC * (η / 4) + (η / 4) * sqrtC +
      (η / 4) * sqrtC = sqrtC * (M + 3 * η / 4) := by ring
  rw [hrew] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) hsqrtpos.le)


/-- Pure arithmetic absorption for the coefficient-growth-dominated case. -/
lemma exp_bound_case2
    {Pc δ gainNorm C3 M η sqrtC x Xmax : ℝ} {n B : ℕ}
    (_hC3pos : 0 < C3) (hsqrtpos : 0 < sqrtC) (hδpos : 0 < δ) (hηpos : 0 < η)
    (hPδ : δ < Pc)
    (hmx : (n : ℝ) + 2 = x * sqrtC / 2 + 3 / 2)
    (hxX : x ≤ Xmax) (hδX : δ * Xmax / 2 ≤ η / 4)
    (hM : Real.log 2 / x - Pc * x / 2 ≤ M)
    (hBlog : (B : ℝ) * Real.log 2 ≤ sqrtC * (Real.log 2 / x))
    (hGainAbs : |Real.log (gainNorm / (2 * C3))| ≤ (η / 4) * sqrtC) :
    (B : ℝ) * Real.log 2 - ((n : ℝ) + 2) * (Pc - δ) -
        Real.log (gainNorm / (2 * C3)) ≤ sqrtC * (M + η) := by
  have hδx : δ * x / 2 ≤ η / 4 := by
    have hδxX : δ * x / 2 ≤ δ * Xmax / 2 := by
      have h := mul_le_mul_of_nonneg_left hxX hδpos.le
      linarith
    linarith
  have hmterm : ((n : ℝ) + 2) * (Pc - δ) =
      sqrtC * (Pc * x / 2 - δ * x / 2) + 3 * (Pc - δ) / 2 := by
    rw [hmx]
    ring
  have h3nonneg : 0 ≤ 3 * (Pc - δ) / 2 := by linarith
  have hnegLog : -Real.log (gainNorm / (2 * C3)) ≤
      |Real.log (gainNorm / (2 * C3))| := by
    have h := le_abs_self (-Real.log (gainNorm / (2 * C3)))
    rwa [abs_neg] at h
  have hMulM : sqrtC * (Real.log 2 / x - Pc * x / 2) ≤ sqrtC * M :=
    mul_le_mul_of_nonneg_left hM hsqrtpos.le
  have hMulδ : sqrtC * (δ * x / 2) ≤ sqrtC * (η / 4) :=
    mul_le_mul_of_nonneg_left hδx hsqrtpos.le
  rw [hmterm]
  have hstep : (B : ℝ) * Real.log 2 -
      (sqrtC * (Pc * x / 2 - δ * x / 2) + 3 * (Pc - δ) / 2) -
      Real.log (gainNorm / (2 * C3)) ≤
      sqrtC * M + (η / 4) * sqrtC + (η / 4) * sqrtC := by
    have hExp : sqrtC * (Pc * x / 2 - δ * x / 2) =
        sqrtC * (Pc * x / 2) - sqrtC * (δ * x / 2) := by ring
    rw [hExp]
    linarith [hBlog, hMulM, hMulδ, hGainAbs, hnegLog, h3nonneg]
  have hrew : sqrtC * M + (η / 4) * sqrtC + (η / 4) * sqrtC =
      sqrtC * (M + η / 2) := by ring
  rw [hrew] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) hsqrtpos.le)


lemma log_lower_case1 {Eval m Jd C1 M η sqrtC : ℝ}
    (hC1 : 0 < C1) (hm : 0 < m)
    (hEge : Real.exp (-(m * Jd)) / (2 * (C1 * m)) ≤ Eval)
    (hExp : m * Jd + Real.log (2 * C1 * m) ≤ sqrtC * (M + η)) :
    -sqrtC * (M + η) ≤ Real.log Eval := by
  have hdenpos : 0 < 2 * (C1 * m) := by positivity
  have hprodpos : 0 < Real.exp (-(m * Jd)) / (2 * (C1 * m)) := by positivity
  have hlogval : Real.log (Real.exp (-(m * Jd)) / (2 * (C1 * m))) =
      -(m * Jd) - Real.log (2 * C1 * m) := by
    rw [Real.log_div (Real.exp_ne_zero _) hdenpos.ne', Real.log_exp]
    have hden : Real.log (2 * (C1 * m)) = Real.log (2 * C1 * m) := by
      congr 1; ring
    rw [hden]
  have hlog_le : Real.log (Real.exp (-(m * Jd)) / (2 * (C1 * m))) ≤
      Real.log Eval := Real.log_le_log hprodpos hEge
  rw [hlogval] at hlog_le
  linarith

lemma log_lower_case2 {Eval z gainNorm C3 epsQ M η sqrtC B : ℝ}
    (hC3 : 0 < C3) (hgain : 0 < gainNorm) (hQpos : 0 < epsQ)
    (hEge : (epsQ * gainNorm / (2 * C3)) * Real.exp z ≤ Eval)
    (hlogQ : -(B * Real.log 2) ≤ Real.log epsQ)
    (hExp : B * Real.log 2 - z - Real.log (gainNorm / (2 * C3)) ≤
      sqrtC * (M + η)) :
    -sqrtC * (M + η) ≤ Real.log Eval := by
  have hfracpos : 0 < epsQ * gainNorm / (2 * C3) := by positivity
  have hprodpos : 0 < (epsQ * gainNorm / (2 * C3)) * Real.exp z := by positivity
  have hlogprod : Real.log ((epsQ * gainNorm / (2 * C3)) * Real.exp z) =
      Real.log (gainNorm / (2 * C3)) + Real.log epsQ + z := by
    calc Real.log ((epsQ * gainNorm / (2 * C3)) * Real.exp z)
        = Real.log (epsQ * gainNorm / (2 * C3)) + Real.log (Real.exp z) := by
          rw [Real.log_mul hfracpos.ne' (Real.exp_ne_zero z)]
      _ = (Real.log (epsQ * gainNorm) - Real.log (2 * C3)) + z := by
          rw [Real.log_div (mul_ne_zero hQpos.ne' hgain.ne')
            (by positivity : (2 * C3 : ℝ) ≠ 0), Real.log_exp]
      _ = (Real.log epsQ + Real.log gainNorm) -
            (Real.log 2 + Real.log C3) + z := by
          rw [Real.log_mul hQpos.ne' hgain.ne',
            Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hC3.ne']
      _ = Real.log (gainNorm / (2 * C3)) + Real.log epsQ + z := by
          rw [Real.log_div hgain.ne' (by positivity : (2 * C3 : ℝ) ≠ 0)]
          rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hC3.ne']
          ring
  have hlog_le : Real.log ((epsQ * gainNorm / (2 * C3)) * Real.exp z) ≤
      Real.log Eval := Real.log_le_log hprodpos hEge
  rw [hlogprod] at hlog_le
  linarith

theorem log_lower_of_dichotomy_or
    {E : ℕ → ℕ → ℝ} {Jc Pc δ gainNorm Xmax η : ℝ}
    {epsErr : ℕ → ℝ} {epsQ : ℕ → ℝ} {C1 C2 C3 C4 : ℝ}
    (hC1 : 0 < C1) (_hC2 : 0 < C2) (hC3 : 0 < C3) (_hC4 : 0 < C4)
    (hJc : 0 < Jc) (hδ : 0 < δ) (hPδ : δ < Pc)
    (hgain : 0 < gainNorm) (hη : 0 < η) (_hXmax : 0 < Xmax)
    (hδX : δ * Xmax / 2 ≤ η / 4)
    (hQ : ∀ B : ℕ, 1 ≤ B → (1 / 2 : ℝ) ^ B ≤ epsQ B)
    (hdich : ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, 1 ≤ B →
      (Real.exp (-(((n : ℝ) + 2) * (Jc + δ))) ≤
          C1 * ((n : ℝ) + 2) * E n B +
            C2 * ((n : ℝ) + 2) * epsErr n) ∨
      (Real.exp (((n : ℝ) + 2) * (Pc - δ)) ≤
          C3 * (1 + E n B / (epsQ B * gainNorm)) +
            C4 * ((n : ℝ) + 1)))
    (hErr1 : ∀ᶠ n : ℕ in atTop,
      C2 * ((n : ℝ) + 2) * epsErr n *
        Real.exp (((n : ℝ) + 2) * (Jc + δ)) ≤ 1 / 2)
    (hErr2 : ∀ᶠ n : ℕ in atTop,
      (C3 + C4 * ((n : ℝ) + 1)) *
        Real.exp (-(((n : ℝ) + 2) * (Pc - δ))) ≤ 1 / 2) :
    ∃ N0 C0 : ℕ, 0 < C0 ∧
      ∀ n : ℕ, N0 ≤ n → ∀ B : ℕ, 1 ≤ B → ∀ C : ℕ, C0 ≤ C →
        allowed C (Plan.mk n B) → x C (Plan.mk n B) ≤ Xmax →
        -Real.sqrt (C : ℝ) * maxRate Jc Pc (x C (Plan.mk n B)) -
            η * Real.sqrt (C : ℝ) ≤
          Real.log (E n B) := by
  classical
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hdich.and (hErr1.and hErr2))
  let Bconst : ℝ :=
    |Real.log (2 * C1)| + |Real.log (gainNorm / (2 * C3))| +
      3 * (Jc + δ) / 2 + 1
  obtain ⟨Clog, _, hClogAll⟩ := exists_log_succ_le_mul_sqrt (ε := η / 4) (by positivity)
  have hLogEv : ∀ᶠ C : ℕ in atTop,
      Real.log ((C : ℝ) + 2) ≤ (η / 4) * Real.sqrt (C : ℝ) :=
    Filter.eventually_atTop.mpr ⟨Clog, fun C hC => hClogAll C hC⟩
  have hSqrtTend : Tendsto (fun C : ℕ => Real.sqrt (C : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hConstEv : ∀ᶠ C : ℕ in atTop,
      Bconst ≤ (η / 4) * Real.sqrt (C : ℝ) := by
    have h := hSqrtTend.eventually_ge_atTop (4 * Bconst / η)
    filter_upwards [h] with C hC
    have := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ η / 4)
    field_simp at this
    linarith
  have hCbig : ∀ᶠ C : ℕ in atTop,
      2 ≤ C ∧ Real.log ((C : ℝ) + 2) ≤ (η / 4) * Real.sqrt (C : ℝ) ∧
        Bconst ≤ (η / 4) * Real.sqrt (C : ℝ) :=
    (Filter.eventually_ge_atTop (2 : ℕ)).and (hLogEv.and hConstEv)
  obtain ⟨C0, hC0⟩ := Filter.eventually_atTop.mp hCbig
  refine ⟨N0, C0, by
    have := (hC0 C0 le_rfl).1
    omega, ?_⟩
  intro n hn B hB C hC hallow hxmax
  have hCprops := hC0 C hC
  have hCge2 : 2 ≤ C := hCprops.1
  have hlogC : Real.log ((C : ℝ) + 2) ≤ (η / 4) * Real.sqrt (C : ℝ) := hCprops.2.1
  have hBconstLe : Bconst ≤ (η / 4) * Real.sqrt (C : ℝ) := hCprops.2.2
  rcases hN0 n hn with ⟨hdichN, hErr1N, hErr2N⟩
  set p : Plan := Plan.mk n B with hp
  have hCreal : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hsqrtpos : 0 < Real.sqrt (C : ℝ) := Real.sqrt_pos.mpr hCreal
  have hBSnat : samples p * B ≤ C := by simpa [p] using hallow.2
  have hSleCnat : samples p ≤ C := by
    calc samples p = samples p * 1 := by rw [Nat.mul_one]
      _ ≤ samples p * B := Nat.mul_le_mul_left _ hB
      _ ≤ C := hBSnat
  have hnleC : n ≤ C := by
    have h : 2 * n + 1 ≤ C := by simpa [samples, p] using hSleCnat
    omega
  have hmleC : (n : ℝ) + 2 ≤ (C : ℝ) + 2 := by
    have : (n : ℝ) ≤ (C : ℝ) := by exact_mod_cast hnleC
    linarith
  have hmpos : 0 < (n : ℝ) + 2 := by positivity
  have hmx : (n : ℝ) + 2 = x C p * Real.sqrt (C : ℝ) / 2 + 3 / 2 := by
    have hS : (samples p : ℝ) = 2 * (n : ℝ) + 1 := by
      simp [p, samples]
    have hxeq : x C p = (samples p : ℝ) / Real.sqrt (C : ℝ) := rfl
    have hsquare : Real.sqrt (C : ℝ) * Real.sqrt (C : ℝ) = (C : ℝ) :=
      Real.mul_self_sqrt hCreal.le
    rw [hxeq]
    field_simp [hsqrtpos.ne']
    nlinarith [hS, hsquare]
  have hBSreal : (B : ℝ) * (samples p : ℝ) ≤ (C : ℝ) := by
    have h := hBSnat
    exact_mod_cast (by simpa [mul_comm] using h : (B * samples p : ℕ) ≤ C)
  have hBlog : (B : ℝ) * Real.log 2 / Real.sqrt (C : ℝ) ≤
      Real.log 2 / x C p := by
    have hxeq : x C p = (samples p : ℝ) / Real.sqrt (C : ℝ) := rfl
    rw [hxeq]
    rw [div_le_div_iff₀ hsqrtpos (div_pos (by
      exact_mod_cast (show 0 < samples p by simp [p, samples])) hsqrtpos)]
    have hsquare : Real.sqrt (C : ℝ) * Real.sqrt (C : ℝ) = (C : ℝ) :=
      Real.mul_self_sqrt hCreal.le
    have hBScomm : (B : ℝ) * (samples p : ℝ) ≤ (C : ℝ) := by
      simpa [mul_comm] using hBSreal
    have hmul := mul_le_mul_of_nonneg_left hBScomm log_two_pos.le
    field_simp [hsqrtpos.ne']
    nlinarith [hmul, hsquare]
  have hBconstParts : 3 * (Jc + δ) / 2 + |Real.log (2 * C1)| ≤ Bconst := by
    have h1 : 0 ≤ |Real.log (gainNorm / (2 * C3))| := abs_nonneg _
    have h2 : 0 ≤ (1 : ℝ) := by norm_num
    unfold Bconst
    linarith
  have hlogGainParts : |Real.log (gainNorm / (2 * C3))| ≤ Bconst := by
    have h1 : 0 ≤ |Real.log (2 * C1)| := abs_nonneg _
    have h2 : 0 ≤ 3 * (Jc + δ) / 2 := by positivity
    unfold Bconst
    linarith
  have hConst1 : 3 * (Jc + δ) / 2 + |Real.log (2 * C1)| ≤
      (η / 4) * Real.sqrt (C : ℝ) := hBconstParts.trans hBconstLe
  have hGainAbs : |Real.log (gainNorm / (2 * C3))| ≤
      (η / 4) * Real.sqrt (C : ℝ) := hlogGainParts.trans hBconstLe
  rcases hdichN B hB with hfirst | hsecond
  · -- Case 1
    have hA_le : C2 * ((n : ℝ) + 2) * epsErr n ≤
        (1 / 2) * Real.exp (-(((n : ℝ) + 2) * (Jc + δ))) := by
      have hEpos : 0 < Real.exp (((n : ℝ) + 2) * (Jc + δ)) := Real.exp_pos _
      have hdiv : C2 * ((n : ℝ) + 2) * epsErr n ≤
          (1 / 2) / Real.exp (((n : ℝ) + 2) * (Jc + δ)) :=
        (le_div_iff₀ hEpos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hErr1N)
      simpa [div_eq_mul_inv, ← Real.exp_neg] using hdiv
    have hEge_half : Real.exp (-(((n : ℝ) + 2) * (Jc + δ))) / 2 ≤
        C1 * ((n : ℝ) + 2) * E n B := by linarith
    have hEge' : Real.exp (-(((n : ℝ) + 2) * (Jc + δ))) /
        (2 * (C1 * ((n : ℝ) + 2))) ≤ E n B := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * (C1 * ((n : ℝ) + 2)))]
      nlinarith [hEge_half]
    have hExpIneq : ((n : ℝ) + 2) * (Jc + δ) +
        Real.log (2 * C1 * ((n : ℝ) + 2)) ≤
        Real.sqrt (C : ℝ) * (maxRate Jc Pc (x C p) + η) :=
      exp_bound_case1 hC1 hsqrtpos hδ hη hmx hxmax hδX
        (le_max_left _ _) hmleC hConst1 hlogC
    have hLog := log_lower_case1 (Eval := E n B) (m := (n : ℝ) + 2)
      (Jd := Jc + δ) (C1 := C1) (M := maxRate Jc Pc (x C p))
      (η := η) (sqrtC := Real.sqrt (C : ℝ)) hC1 hmpos hEge' hExpIneq
    convert hLog using 1
    ring
  · -- Case 2
    set Acoef : ℝ := C3 + C4 * ((n : ℝ) + 1) with hAcoef
    have hA_le : Acoef ≤ Real.exp (((n : ℝ) + 2) * (Pc - δ)) / 2 := by
      have hcancel : Real.exp (-(((n : ℝ) + 2) * (Pc - δ))) *
          Real.exp (((n : ℝ) + 2) * (Pc - δ)) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        rw [Real.exp_zero]
      have hmul := mul_le_mul_of_nonneg_right hErr2N
        (Real.exp_pos (((n : ℝ) + 2) * (Pc - δ))).le
      have hleft : Acoef * Real.exp (-(((n : ℝ) + 2) * (Pc - δ))) *
          Real.exp (((n : ℝ) + 2) * (Pc - δ)) = Acoef := by
        rw [mul_assoc, hcancel, mul_one]
      rw [hleft] at hmul
      simpa [div_eq_mul_inv, mul_comm] using hmul
    have hQbound := hQ B hB
    have hQpos : 0 < epsQ B := lt_of_lt_of_le (by positivity) hQbound
    have hEge : (epsQ B * gainNorm / (2 * C3)) *
        Real.exp (((n : ℝ) + 2) * (Pc - δ)) ≤ E n B := by
      have hsecond' : Real.exp (((n : ℝ) + 2) * (Pc - δ)) ≤
          Acoef + C3 * (E n B / (epsQ B * gainNorm)) := by
        rw [hAcoef]
        have : C3 * (1 + E n B / (epsQ B * gainNorm)) +
            C4 * ((n : ℝ) + 1) =
            C3 + C4 * ((n : ℝ) + 1) +
              C3 * (E n B / (epsQ B * gainNorm)) := by ring
        linarith
      have hhalf : Real.exp (((n : ℝ) + 2) * (Pc - δ)) / 2 ≤
          C3 * (E n B / (epsQ B * gainNorm)) := by linarith
      have hden : 0 < epsQ B * gainNorm := mul_pos hQpos hgain
      have hfac : 0 ≤ epsQ B * gainNorm / C3 := by positivity
      have hscaled := mul_le_mul_of_nonneg_left hhalf hfac
      have hright : (epsQ B * gainNorm / C3) *
          (C3 * (E n B / (epsQ B * gainNorm))) = E n B := by
        field_simp [hC3.ne', hden.ne']
      rw [hright] at hscaled
      have hleft : (epsQ B * gainNorm / C3) *
          (Real.exp (((n : ℝ) + 2) * (Pc - δ)) / 2) =
          (epsQ B * gainNorm / (2 * C3)) *
            Real.exp (((n : ℝ) + 2) * (Pc - δ)) := by ring
      rwa [hleft] at hscaled
    have hlogQ : -((B : ℝ) * Real.log 2) ≤ Real.log (epsQ B) := by
      have h := Real.log_le_log (by positivity : 0 < (1 / 2 : ℝ) ^ B) hQbound
      have hloghalfpow : Real.log ((1 / 2 : ℝ) ^ B) = -(B : ℝ) * Real.log 2 := by
        rw [Real.log_pow]
        have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
          rw [one_div, Real.log_inv]
        rw [hloghalf]
        ring
      linarith
    have hBlogMul : (B : ℝ) * Real.log 2 ≤
        Real.sqrt (C : ℝ) * (Real.log 2 / x C p) := by
      have hm := mul_le_mul_of_nonneg_left hBlog hsqrtpos.le
      have hcanc : Real.sqrt (C : ℝ) *
          ((B : ℝ) * Real.log 2 / Real.sqrt (C : ℝ)) = (B : ℝ) * Real.log 2 := by
        field_simp [hsqrtpos.ne']
      rwa [hcanc] at hm
    have hExpIneq : (B : ℝ) * Real.log 2 -
        ((n : ℝ) + 2) * (Pc - δ) - Real.log (gainNorm / (2 * C3)) ≤
        Real.sqrt (C : ℝ) * (maxRate Jc Pc (x C p) + η) :=
      exp_bound_case2 hC3 hsqrtpos hδ hη hPδ hmx hxmax hδX
        (le_max_right _ _) hBlogMul hGainAbs
    have hLog := log_lower_case2 (Eval := E n B)
      (z := ((n : ℝ) + 2) * (Pc - δ)) (gainNorm := gainNorm)
      (C3 := C3) (epsQ := epsQ B) (M := maxRate Jc Pc (x C p))
      (η := η) (sqrtC := Real.sqrt (C : ℝ)) (B := (B : ℝ))
      hC3 hgain hQpos hEge hlogQ hExpIneq
    convert hLog using 1
    ring


lemma branchE_le_maxRate {I J x : ℝ} (hx : 0 < x) :
    branchE I J x ≤ maxRate J (I - J) x := by
  rw [branchE_eq_half_mul_min hx]
  unfold maxRate
  rw [mul_min_of_nonneg J (2 * Real.log 2 / x ^ 2 - (I - J)) (by positivity : 0 ≤ x / 2)]
  have h1 : x / 2 * J = J * x / 2 := by ring
  have h2 : x / 2 * (2 * Real.log 2 / x ^ 2 - (I - J)) =
      Real.log 2 / x - (I - J) * x / 2 := by
    field_simp [hx.ne']
  rw [h1, h2]
  exact (min_le_left _ _).trans (le_max_left _ _)

lemma W_eq_maxRate_at_cOfRho {I J : ℝ → ℝ} {cLo cHi x : ℝ}
    (hle : cLo ≤ cHi) (hIcont : ContinuousOn I (Set.Icc cLo cHi))
    (hIeqJ_hi : I cHi = J cHi) (hx : 0 < x)
    (h1 : ¬ rhoOfX x ≤ J cHi) (h2 : rhoOfX x ≤ I cLo) :
    W I J cLo cHi x =
      maxRate (J (cOfRho I cLo cHi (rhoOfX x)))
        (I (cOfRho I cLo cHi (rhoOfX x)) - J (cOfRho I cLo cHi (rhoOfX x))) x := by
  have hIhi : I cHi ≤ rhoOfX x := by
    have hlt : I cHi < rhoOfX x := by
      rw [hIeqJ_hi]
      exact lt_of_not_ge h1
    exact hlt.le
  have hex : ∃ c ∈ Set.Icc cLo cHi, I c = rhoOfX x :=
    exists_I_eq_of_mem hle hIcont hIhi h2
  let d := cOfRho I cLo cHi (rhoOfX x)
  have hdmem : d ∈ Set.Icc cLo cHi := cOfRho_mem hex
  have hId : I d = rhoOfX x := I_cOfRho hex
  have hW : W I J cLo cHi x = x / 2 * J d := by
    unfold W mstar rhoOfX
    have h1' : ¬ 2 * Real.log 2 / x ^ 2 ≤ J cHi := by
      simpa only [rhoOfX] using h1
    have h2' : 2 * Real.log 2 / x ^ 2 ≤ I cLo := by
      simpa only [rhoOfX] using h2
    simp only [h1', h2', ↓reduceIte]
    change x / 2 * J (cOfRho I cLo cHi (rhoOfX x)) = x / 2 * J d
    rfl
  have hId' : I d = 2 * Real.log 2 / x ^ 2 := by simpa only [rhoOfX] using hId
  have hlog : Real.log 2 / x = (2 * Real.log 2 / x ^ 2) * x / 2 := by
    field_simp [hx.ne']
  have hsecond : Real.log 2 / x - (I d - J d) * x / 2 = J d * x / 2 := by
    rw [hId', hlog]
    ring
  unfold maxRate
  rw [hW, hsecond, max_self]
  dsimp only [d]
  ring


/-- Near its peak, the larger dichotomy exponent is within a linear error of
the target `branchE` tent. -/
lemma maxRate_le_branchE_add {I J x L : ℝ} (hI : 0 < I) (hx : 0 < x)
    (hL : 3 * I / 2 ≤ L) (hdX : |x - branchX I| < branchX I / 2) :
    maxRate J (I - J) x ≤ branchE I J x + L * |x - branchX I| := by
  have hX : 0 < branchX I := branchX_pos hI
  have hxlow : branchX I / 2 < x := by
    have h := (abs_lt.mp hdX).1
    linarith
  have hratio : (x + branchX I) / x ≤ 3 := by
    rw [div_le_iff₀ hx]
    linarith
  let A : ℝ := J * x / 2
  let B : ℝ := Real.log 2 / x - (I - J) * x / 2
  have hAB : A - B = I * (x - branchX I) * (x + branchX I) / (2 * x) := by
    have hlog := log_two_eq hI
    dsimp only [A, B]
    rw [hlog]
    field_simp [hx.ne']
    ring
  have hxXpos : 0 < x + branchX I := by linarith
  have hdenpos : 0 < 2 * x := by positivity
  have hratio_nonneg : 0 ≤ (x + branchX I) / x := by positivity
  have hAbs : |A - B| ≤ (3 * I / 2) * |x - branchX I| := by
    rw [hAB]
    have habs : |I * (x - branchX I) * (x + branchX I) / (2 * x)| =
        (I / 2) * |x - branchX I| * ((x + branchX I) / x) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hI, abs_of_pos hxXpos,
        abs_of_pos hdenpos]
      field_simp [hx.ne']
    rw [habs]
    have hfactor : |x - branchX I| * ((x + branchX I) / x) * (I / 2) ≤
        |x - branchX I| * 3 * (I / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hratio (abs_nonneg (x - branchX I))
      nlinarith [hI]
    nlinarith [hI, abs_nonneg (x - branchX I)]
  have hmaxmin : max A B = min A B + |A - B| := by
    rcases le_total A B with hle | hle
    · have hdiff : B - A = |A - B| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [max_eq_right hle, min_eq_left hle]
      linarith
    · have hdiff : A - B = |A - B| := (abs_of_nonneg (by linarith)).symm
      rw [max_eq_left hle, min_eq_right hle]
      linarith
  have hLabs : (3 * I / 2) * |x - branchX I| ≤ L * |x - branchX I| :=
    mul_le_mul_of_nonneg_right hL (abs_nonneg _)
  unfold maxRate branchE
  change max A B ≤ min A B + L * |x - branchX I|
  rw [hmaxmin]
  linarith

end CD005ScalarEnvelope
