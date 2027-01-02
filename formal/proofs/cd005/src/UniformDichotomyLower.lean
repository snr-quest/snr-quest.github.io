import UniformDichotomy
import DichotomyLower
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar
open CD005ScalarEnvelope
open CD005Envelope

namespace CD005ScalarEnvelope

/-- Uniform-in-`c` version of `log_lower_of_dichotomy_or`.  The same `N0` and
`C0` work for every condenser parameter `c` in an arbitrary set `K`. -/
theorem log_lower_of_dichotomy_or_uniform
    {E : ℕ → ℕ → ℝ} {K : Set ℝ} {Jfun Pfun : ℝ → ℝ}
    {δ JM gainNorm Xmax η : ℝ}
    {epsErr : ℕ → ℝ} {epsQ : ℕ → ℝ} {C1 C2 C3 C4 : ℝ}
    (hC1 : 0 < C1) (_hC2 : 0 < C2) (hC3 : 0 < C3) (_hC4 : 0 < C4)
    (hδ : 0 < δ) (hJM : 0 ≤ JM)
    (hJbound : ∀ c ∈ K, Jfun c + δ ≤ JM)
    (hPgap : ∀ c ∈ K, δ < Pfun c)
    (hgain : 0 < gainNorm) (hη : 0 < η) (hδX : δ * Xmax / 2 ≤ η / 4)
    (hQ : ∀ B : ℕ, 1 ≤ B → (1 / 2 : ℝ) ^ B ≤ epsQ B)
    (hdich : ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → ∀ c, c ∈ K →
      (Real.exp (-(((n : ℝ) + 2) * (Jfun c + δ))) ≤
          C1 * ((n : ℝ) + 2) * E n B +
            C2 * ((n : ℝ) + 2) * epsErr n) ∨
      (Real.exp (((n : ℝ) + 2) * (Pfun c - δ)) ≤
          C3 * (1 + E n B / (epsQ B * gainNorm)) +
            C4 * ((n : ℝ) + 1)))
    (hErr1 : ∀ᶠ n : ℕ in atTop, ∀ c ∈ K,
      C2 * ((n : ℝ) + 2) * epsErr n *
        Real.exp (((n : ℝ) + 2) * (Jfun c + δ)) ≤ 1 / 2)
    (hErr2 : ∀ᶠ n : ℕ in atTop, ∀ c ∈ K,
      (C3 + C4 * ((n : ℝ) + 1)) *
        Real.exp (-(((n : ℝ) + 2) * (Pfun c - δ))) ≤ 1 / 2) :
    ∃ N0 C0 : ℕ, 0 < C0 ∧
      ∀ n : ℕ, N0 ≤ n → ∀ B : ℕ, 1 ≤ B → ∀ C : ℕ, C0 ≤ C →
        allowed C (Plan.mk n B) → x C (Plan.mk n B) ≤ Xmax →
        ∀ c ∈ K,
          -Real.sqrt (C : ℝ) * maxRate (Jfun c) (Pfun c) (x C (Plan.mk n B)) -
              η * Real.sqrt (C : ℝ) ≤
            Real.log (E n B) := by
  classical
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hdich.and (hErr1.and hErr2))
  let Bconst : ℝ :=
    |Real.log (2 * C1)| + |Real.log (gainNorm / (2 * C3))| +
      3 * JM / 2 + 1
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
  intro n hn B hB C hC hallow hxmax c hcK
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
    have hS : (samples p : ℝ) = 2 * (n : ℝ) + 1 := by simp [p, samples]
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
  have hJcLe : Jfun c + δ ≤ JM := hJbound c hcK
  have hPδc : δ < Pfun c := hPgap c hcK
  have hBconstParts : 3 * (Jfun c + δ) / 2 + |Real.log (2 * C1)| ≤ Bconst := by
    have h1 : 0 ≤ |Real.log (gainNorm / (2 * C3))| := abs_nonneg _
    have h2 : 0 ≤ (1 : ℝ) := by norm_num
    have hJ3 : 3 * (Jfun c + δ) / 2 ≤ 3 * JM / 2 := by linarith
    unfold Bconst
    linarith
  have hlogGainParts : |Real.log (gainNorm / (2 * C3))| ≤ Bconst := by
    have h1 : 0 ≤ |Real.log (2 * C1)| := abs_nonneg _
    have h2 : 0 ≤ 3 * JM / 2 := by positivity
    unfold Bconst
    linarith
  have hConst1 : 3 * (Jfun c + δ) / 2 + |Real.log (2 * C1)| ≤
      (η / 4) * Real.sqrt (C : ℝ) := hBconstParts.trans hBconstLe
  have hGainAbs : |Real.log (gainNorm / (2 * C3))| ≤
      (η / 4) * Real.sqrt (C : ℝ) := hlogGainParts.trans hBconstLe
  have hErr1c := hErr1N c hcK
  have hErr2c := hErr2N c hcK
  rcases hdichN B hB c hcK with hfirst | hsecond
  · -- Case 1
    have hA_le : C2 * ((n : ℝ) + 2) * epsErr n ≤
        (1 / 2) * Real.exp (-(((n : ℝ) + 2) * (Jfun c + δ))) := by
      have hEpos : 0 < Real.exp (((n : ℝ) + 2) * (Jfun c + δ)) := Real.exp_pos _
      have hdiv : C2 * ((n : ℝ) + 2) * epsErr n ≤
          (1 / 2) / Real.exp (((n : ℝ) + 2) * (Jfun c + δ)) :=
        (le_div_iff₀ hEpos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hErr1c)
      simpa [div_eq_mul_inv, ← Real.exp_neg] using hdiv
    have hEge_half : Real.exp (-(((n : ℝ) + 2) * (Jfun c + δ))) / 2 ≤
        C1 * ((n : ℝ) + 2) * E n B := by linarith
    have hEge' : Real.exp (-(((n : ℝ) + 2) * (Jfun c + δ))) /
        (2 * (C1 * ((n : ℝ) + 2))) ≤ E n B := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * (C1 * ((n : ℝ) + 2)))]
      nlinarith [hEge_half]
    have hExpIneq : ((n : ℝ) + 2) * (Jfun c + δ) +
        Real.log (2 * C1 * ((n : ℝ) + 2)) ≤
        Real.sqrt (C : ℝ) * (maxRate (Jfun c) (Pfun c) (x C p) + η) :=
      exp_bound_case1 hC1 hsqrtpos hδ hη hmx hxmax hδX
        (le_max_left _ _) hmleC hConst1 hlogC
    have hLog := log_lower_case1 (Eval := E n B) (m := (n : ℝ) + 2)
      (Jd := Jfun c + δ) (C1 := C1) (M := maxRate (Jfun c) (Pfun c) (x C p))
      (η := η) (sqrtC := Real.sqrt (C : ℝ)) hC1 hmpos hEge' hExpIneq
    convert hLog using 1
    ring
  · -- Case 2
    set Acoef : ℝ := C3 + C4 * ((n : ℝ) + 1) with hAcoef
    have hA_le : Acoef ≤ Real.exp (((n : ℝ) + 2) * (Pfun c - δ)) / 2 := by
      have hcancel : Real.exp (-(((n : ℝ) + 2) * (Pfun c - δ))) *
          Real.exp (((n : ℝ) + 2) * (Pfun c - δ)) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        rw [Real.exp_zero]
      have hmul := mul_le_mul_of_nonneg_right hErr2c
        (Real.exp_pos (((n : ℝ) + 2) * (Pfun c - δ))).le
      have hleft : Acoef * Real.exp (-(((n : ℝ) + 2) * (Pfun c - δ))) *
          Real.exp (((n : ℝ) + 2) * (Pfun c - δ)) = Acoef := by
        rw [mul_assoc, hcancel, mul_one]
      rw [hleft] at hmul
      simpa [div_eq_mul_inv, mul_comm] using hmul
    have hQbound := hQ B hB
    have hQpos : 0 < epsQ B := lt_of_lt_of_le (by positivity) hQbound
    have hEge : (epsQ B * gainNorm / (2 * C3)) *
        Real.exp (((n : ℝ) + 2) * (Pfun c - δ)) ≤ E n B := by
      have hsecond' : Real.exp (((n : ℝ) + 2) * (Pfun c - δ)) ≤
          Acoef + C3 * (E n B / (epsQ B * gainNorm)) := by
        rw [hAcoef]
        have : C3 * (1 + E n B / (epsQ B * gainNorm)) +
            C4 * ((n : ℝ) + 1) =
            C3 + C4 * ((n : ℝ) + 1) +
              C3 * (E n B / (epsQ B * gainNorm)) := by ring
        linarith
      have hhalf : Real.exp (((n : ℝ) + 2) * (Pfun c - δ)) / 2 ≤
          C3 * (E n B / (epsQ B * gainNorm)) := by linarith
      have hden : 0 < epsQ B * gainNorm := mul_pos hQpos hgain
      have hfac : 0 ≤ epsQ B * gainNorm / C3 := by positivity
      have hscaled := mul_le_mul_of_nonneg_left hhalf hfac
      have hright : (epsQ B * gainNorm / C3) *
          (C3 * (E n B / (epsQ B * gainNorm))) = E n B := by
        field_simp [hC3.ne', hden.ne']
      rw [hright] at hscaled
      have hleft : (epsQ B * gainNorm / C3) *
          (Real.exp (((n : ℝ) + 2) * (Pfun c - δ)) / 2) =
          (epsQ B * gainNorm / (2 * C3)) *
            Real.exp (((n : ℝ) + 2) * (Pfun c - δ)) := by ring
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
        ((n : ℝ) + 2) * (Pfun c - δ) - Real.log (gainNorm / (2 * C3)) ≤
        Real.sqrt (C : ℝ) * (maxRate (Jfun c) (Pfun c) (x C p) + η) :=
      exp_bound_case2 hC3 hsqrtpos hδ hη hPδc hmx hxmax hδX
        (le_max_right _ _) hBlogMul hGainAbs
    have hLog := log_lower_case2 (Eval := E n B)
      (z := ((n : ℝ) + 2) * (Pfun c - δ)) (gainNorm := gainNorm)
      (C3 := C3) (epsQ := epsQ B) (M := maxRate (Jfun c) (Pfun c) (x C p))
      (η := η) (sqrtC := Real.sqrt (C : ℝ)) (B := (B : ℝ))
      hC3 hgain hQpos hEge hlogQ hExpIneq
    convert hLog using 1
    ring

end CD005ScalarEnvelope
