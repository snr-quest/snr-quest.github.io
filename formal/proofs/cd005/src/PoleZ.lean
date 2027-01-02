import EnvelopeTransport
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

/-!
# Chebyshev-series simple-pole approximants in the `z` variable

An explicit real-variable Chebyshev truncation of the Poisson kernel
`(ρ - cos θ)⁻¹` gives a polynomial approximant with geometric error and
an explicit sup bound.  Composing with the affine band map `xOfZ s` gives
a `z`-polynomial approximant of `(R s - z)⁻¹` on `[-1,1]` with explicit
band error and full-interval sup bound, ready for the numerator-pole
transport `exists_coeff_dualE_le_of_numerator_pole`.
-/

/-- Small root `r = ρ - √(ρ²-1)` of `r² - 2ρr + 1 = 0`. -/
def poleRz (ρ : ℝ) : ℝ := ρ - Real.sqrt (ρ ^ 2 - 1)

lemma sqrt_sq_sub_one_pos {ρ : ℝ} (hρ : 1 < ρ) :
    0 < Real.sqrt (ρ ^ 2 - 1) := by
  apply Real.sqrt_pos.mpr
  nlinarith

lemma poleRz_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < poleRz ρ := by
  have hs : Real.sqrt (ρ ^ 2 - 1) < ρ := by
    have hsq : (Real.sqrt (ρ ^ 2 - 1)) ^ 2 = ρ ^ 2 - 1 :=
      Real.sq_sqrt (by nlinarith)
    have hsnonneg : 0 ≤ Real.sqrt (ρ ^ 2 - 1) := Real.sqrt_nonneg _
    by_contra h
    have h' : ρ ≤ Real.sqrt (ρ ^ 2 - 1) := le_of_not_gt h
    nlinarith
  unfold poleRz
  linarith

lemma poleRz_mul_rho_add_sqrt {ρ : ℝ} (hρ : 1 < ρ) :
    poleRz ρ * (ρ + Real.sqrt (ρ ^ 2 - 1)) = 1 := by
  have hsq : (Real.sqrt (ρ ^ 2 - 1)) ^ 2 = ρ ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  unfold poleRz
  nlinarith

lemma poleRz_lt_one {ρ : ℝ} (hρ : 1 < ρ) : poleRz ρ < 1 := by
  have hs : 0 < Real.sqrt (ρ ^ 2 - 1) := sqrt_sq_sub_one_pos hρ
  have hmul : poleRz ρ * (ρ + Real.sqrt (ρ ^ 2 - 1)) = 1 :=
    poleRz_mul_rho_add_sqrt hρ
  have hpossum : 0 < ρ + Real.sqrt (ρ ^ 2 - 1) := by linarith
  have hr_eq : poleRz ρ = 1 / (ρ + Real.sqrt (ρ ^ 2 - 1)) := by
    field_simp [hpossum.ne']
    linarith
  rw [hr_eq, div_lt_one hpossum]
  linarith

lemma rho_eq_of_poleRz {ρ : ℝ} (hρ : 1 < ρ) :
    ρ = (1 + (poleRz ρ) ^ 2) / (2 * poleRz ρ) := by
  have hsq : (Real.sqrt (ρ ^ 2 - 1)) ^ 2 = ρ ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  have hr : poleRz ρ ≠ 0 := (poleRz_pos hρ).ne'
  have h2r : 2 * poleRz ρ * ρ = 1 + (poleRz ρ) ^ 2 := by
    unfold poleRz
    nlinarith
  calc ρ = (2 * poleRz ρ * ρ) / (2 * poleRz ρ) := by field_simp [hr]
    _ = (1 + (poleRz ρ) ^ 2) / (2 * poleRz ρ) := by rw [h2r]

lemma sqrt_eq_of_poleRz {ρ : ℝ} (hρ : 1 < ρ) :
    Real.sqrt (ρ ^ 2 - 1) = (1 - (poleRz ρ) ^ 2) / (2 * poleRz ρ) := by
  have hsq : (Real.sqrt (ρ ^ 2 - 1)) ^ 2 = ρ ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  have hr : poleRz ρ ≠ 0 := (poleRz_pos hρ).ne'
  have h2r : 2 * poleRz ρ * Real.sqrt (ρ ^ 2 - 1) = 1 - (poleRz ρ) ^ 2 := by
    unfold poleRz
    nlinarith
  calc Real.sqrt (ρ ^ 2 - 1) =
      (2 * poleRz ρ * Real.sqrt (ρ ^ 2 - 1)) / (2 * poleRz ρ) := by field_simp [hr]
    _ = (1 - (poleRz ρ) ^ 2) / (2 * poleRz ρ) := by rw [h2r]

lemma two_mul_cos_mul_cos (a b : ℝ) :
    2 * Real.cos a * Real.cos b = Real.cos (a + b) + Real.cos (a - b) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- Exact telescoping identity for the truncated Poisson kernel. -/
lemma cos_sum_identity (r : ℝ) (θ : ℝ) (N : ℕ) :
    (1 - 2 * r * Real.cos θ + r ^ 2) *
        (1 + 2 * ∑ k ∈ Finset.range N,
          r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) =
      1 - r ^ 2 - 2 * r ^ (N + 1) * Real.cos (((N + 1 : ℕ) : ℝ) * θ) +
        2 * r ^ (N + 2) * Real.cos ((N : ℝ) * θ) := by
  induction N with
  | zero =>
      simp [Real.cos_zero]
      ring_nf
  | succ N ih =>
      let f : ℕ → ℝ := fun k => r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)
      have hsum : (∑ k ∈ Finset.range (N + 1), f k) =
          (∑ k ∈ Finset.range N, f k) + f N := Finset.sum_range_succ f N
      rw [hsum]
      have hprod : 2 * Real.cos θ * Real.cos (((N + 1 : ℕ) : ℝ) * θ) =
          Real.cos (((N + 2 : ℕ) : ℝ) * θ) + Real.cos ((N : ℝ) * θ) := by
        have h := two_mul_cos_mul_cos θ (((N + 1 : ℕ) : ℝ) * θ)
        have h1 : θ + ((N + 1 : ℕ) : ℝ) * θ = ((N + 2 : ℕ) : ℝ) * θ := by
          push_cast; ring
        have h2 : θ - ((N + 1 : ℕ) : ℝ) * θ = -((N : ℝ) * θ) := by
          push_cast; ring
        rw [h1, h2, Real.cos_neg] at h
        linarith
      have hsplit : (1 + 2 * ((∑ k ∈ Finset.range N, f k) + f N)) =
          (1 + 2 * ∑ k ∈ Finset.range N, f k) + 2 * f N := by ring
      rw [hsplit, mul_add, ih]
      have hstep : (1 - 2 * r * Real.cos θ + r ^ 2) * (2 * f N) =
          2 * r ^ (N + 1) * Real.cos (((N + 1 : ℕ) : ℝ) * θ) -
            2 * r ^ (N + 2) *
              (2 * Real.cos θ * Real.cos (((N + 1 : ℕ) : ℝ) * θ)) +
            2 * r ^ (N + 3) * Real.cos (((N + 1 : ℕ) : ℝ) * θ) := by
        dsimp [f]
        ring
      rw [hstep, hprod]
      push_cast
      ring_nf

/-- Degree-`N` Chebyshev truncation of the Poisson kernel for `(ρ - x)⁻¹`. -/
def chebPolePoly (ρ : ℝ) (N : ℕ) : Polynomial ℝ :=
  Polynomial.C (1 / Real.sqrt (ρ ^ 2 - 1)) *
    (Polynomial.C 1 + Polynomial.C 2 *
      ∑ k ∈ Finset.range N,
        Polynomial.C ((poleRz ρ) ^ (k + 1)) *
          Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ)))

lemma chebPolePoly_eval (ρ : ℝ) (N : ℕ) (x : ℝ) :
    (chebPolePoly ρ N).eval x =
      1 / Real.sqrt (ρ ^ 2 - 1) *
        (1 + 2 * ∑ k ∈ Finset.range N,
          (poleRz ρ) ^ (k + 1) *
            (Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).eval x) := by
  unfold chebPolePoly
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_finsetSum]

lemma chebPolePoly_eval_cos (ρ : ℝ) (N : ℕ) (θ : ℝ) :
    (chebPolePoly ρ N).eval (Real.cos θ) =
      1 / Real.sqrt (ρ ^ 2 - 1) *
        (1 + 2 * ∑ k ∈ Finset.range N,
          (poleRz ρ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := by
  rw [chebPolePoly_eval]
  have hsum : ∀ k ∈ Finset.range N,
      (poleRz ρ) ^ (k + 1) *
          (Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).eval (Real.cos θ) =
        (poleRz ρ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
    intro k _
    rw [Polynomial.Chebyshev.T_real_cos]
    push_cast
    ring
  rw [Finset.sum_congr rfl hsum]

lemma sum_pow_succ_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, r ^ (k + 1)) ≤ r / (1 - r) := by
  have hgeom : (1 - r) * (∑ k ∈ Finset.range N, r ^ (k + 1)) = r - r ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
  have hpos : 0 < 1 - r := by linarith
  have hnonneg : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
  have hle : (1 - r) * (∑ k ∈ Finset.range N, r ^ (k + 1)) ≤ r := by
    rw [hgeom]
    linarith
  rw [le_div_iff₀ hpos]
  linarith

lemma chebPolePoly_natDegree_le (ρ : ℝ) (N : ℕ) :
    (chebPolePoly ρ N).natDegree ≤ N := by
  unfold chebPolePoly
  have hsum : (∑ k ∈ Finset.range N,
      Polynomial.C ((poleRz ρ) ^ (k + 1)) *
        Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).natDegree ≤ N := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ]
        have hterm : (Polynomial.C ((poleRz ρ) ^ (N + 1)) *
            Polynomial.Chebyshev.T ℝ (((N + 1 : ℕ) : ℤ))).natDegree ≤ N + 1 := by
          have h := Polynomial.natDegree_C_mul_le ((poleRz ρ) ^ (N + 1))
            (Polynomial.Chebyshev.T ℝ (((N + 1 : ℕ) : ℤ)))
          have hT : (Polynomial.Chebyshev.T ℝ (((N + 1 : ℕ) : ℤ))).natDegree = N + 1 := by
            rw [Polynomial.Chebyshev.natDegree_T]
            exact Int.natAbs_natCast (N + 1)
          omega
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (le_trans ih (Nat.le_succ N)) hterm)
  have hinner : (Polynomial.C 1 + Polynomial.C 2 *
      ∑ k ∈ Finset.range N,
        Polynomial.C ((poleRz ρ) ^ (k + 1)) *
          Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).natDegree ≤ N := by
    apply (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    apply (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C]
    simpa using hsum
  have h := Polynomial.natDegree_C_mul_le (1 / Real.sqrt (ρ ^ 2 - 1))
    (Polynomial.C 1 + Polynomial.C 2 *
      ∑ k ∈ Finset.range N,
        Polynomial.C ((poleRz ρ) ^ (k + 1)) *
          Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ)))
  exact h.trans hinner

/-- Exact product identity behind the truncated Poisson kernel. -/
lemma poisson_trunc_identity {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) (N : ℕ) :
    (ρ - Real.cos θ) *
        (1 + 2 * ∑ k ∈ Finset.range N,
          (poleRz ρ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) =
      Real.sqrt (ρ ^ 2 - 1) +
        (poleRz ρ) ^ N *
          ((poleRz ρ) * Real.cos ((N : ℝ) * θ) -
            Real.cos (((N + 1 : ℕ) : ℝ) * θ)) := by
  set r := poleRz ρ
  have hr : r ≠ 0 := (poleRz_pos hρ).ne'
  have hρeq : ρ = (1 + r ^ 2) / (2 * r) := rho_eq_of_poleRz hρ
  have hseq : Real.sqrt (ρ ^ 2 - 1) = (1 - r ^ 2) / (2 * r) := sqrt_eq_of_poleRz hρ
  have hden : ρ - Real.cos θ = (1 - 2 * r * Real.cos θ + r ^ 2) / (2 * r) := by
    rw [hρeq]
    field_simp [hr]
    ring
  have hid := cos_sum_identity r θ N
  rw [hden, hseq]
  have hpow1 : r ^ (N + 2) = r ^ N * r ^ 2 := by ring
  have hpow2 : r ^ (N + 1) = r ^ N * r := by ring
  calc ((1 - 2 * r * Real.cos θ + r ^ 2) / (2 * r)) *
        (1 + 2 * ∑ k ∈ Finset.range N,
          r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))
      = ((1 - 2 * r * Real.cos θ + r ^ 2) *
          (1 + 2 * ∑ k ∈ Finset.range N,
            r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))) / (2 * r) := by ring
    _ = (1 - r ^ 2 - 2 * r ^ (N + 1) * Real.cos (((N + 1 : ℕ) : ℝ) * θ) +
          2 * r ^ (N + 2) * Real.cos ((N : ℝ) * θ)) / (2 * r) := by rw [hid]
    _ = (1 - r ^ 2) / (2 * r) +
          r ^ N * (r * Real.cos ((N : ℝ) * θ) -
            Real.cos (((N + 1 : ℕ) : ℝ) * θ)) := by
        rw [hpow1, hpow2]
        field_simp [hr]
        ring


/-- Uniform explicit error bound for the Chebyshev truncation of `(ρ - x)⁻¹`. -/
lemma chebPole_error_bound {ρ : ℝ} (hρ : 1 < ρ) (N : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(ρ - x)⁻¹ - (chebPolePoly ρ N).eval x| ≤
      (poleRz ρ) ^ N * (1 + poleRz ρ) /
        (Real.sqrt (ρ ^ 2 - 1) * (ρ - 1)) := by
  set r := poleRz ρ
  set θ := Real.arccos x
  have hxcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hr0 : 0 ≤ r := (poleRz_pos hρ).le
  have hr1 : r < 1 := poleRz_lt_one hρ
  have hsqpos : 0 < Real.sqrt (ρ ^ 2 - 1) := sqrt_sq_sub_one_pos hρ
  have hcosle : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hum : 0 < ρ - Real.cos θ := by linarith [hρ, hcosle]
  have hid := poisson_trunc_identity hρ θ N
  have hP := chebPolePoly_eval_cos ρ N θ
  have hmul : (ρ - Real.cos θ) * (chebPolePoly ρ N).eval (Real.cos θ) =
      1 + r ^ N * (r * Real.cos ((N : ℝ) * θ) -
        Real.cos (((N + 1 : ℕ) : ℝ) * θ)) / Real.sqrt (ρ ^ 2 - 1) := by
    rw [hP]
    have h1 : (ρ - Real.cos θ) * (1 / Real.sqrt (ρ ^ 2 - 1) *
        (1 + 2 * ∑ k ∈ Finset.range N,
          r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))) =
        ((ρ - Real.cos θ) *
          (1 + 2 * ∑ k ∈ Finset.range N,
            r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))) /
          Real.sqrt (ρ ^ 2 - 1) := by ring
    rw [h1, hid, add_div, div_self hsqpos.ne']
  have hdiff : (ρ - Real.cos θ)⁻¹ - (chebPolePoly ρ N).eval (Real.cos θ) =
      -(r ^ N * (r * Real.cos ((N : ℝ) * θ) -
        Real.cos (((N + 1 : ℕ) : ℝ) * θ))) /
        (Real.sqrt (ρ ^ 2 - 1) * (ρ - Real.cos θ)) := by
    have hne : ρ - Real.cos θ ≠ 0 := hum.ne'
    have h1 : 1 - (ρ - Real.cos θ) * (chebPolePoly ρ N).eval (Real.cos θ) =
        -(r ^ N * (r * Real.cos ((N : ℝ) * θ) -
          Real.cos (((N + 1 : ℕ) : ℝ) * θ))) / Real.sqrt (ρ ^ 2 - 1) := by
      rw [hmul]
      ring
    calc (ρ - Real.cos θ)⁻¹ - (chebPolePoly ρ N).eval (Real.cos θ)
        = (1 - (ρ - Real.cos θ) * (chebPolePoly ρ N).eval (Real.cos θ)) /
            (ρ - Real.cos θ) := by field_simp [hne]
      _ = (-(r ^ N * (r * Real.cos ((N : ℝ) * θ) -
            Real.cos (((N + 1 : ℕ) : ℝ) * θ))) / Real.sqrt (ρ ^ 2 - 1)) /
            (ρ - Real.cos θ) := by rw [h1]
      _ = -(r ^ N * (r * Real.cos ((N : ℝ) * θ) -
            Real.cos (((N + 1 : ℕ) : ℝ) * θ))) /
            (Real.sqrt (ρ ^ 2 - 1) * (ρ - Real.cos θ)) := by
          field_simp [hne, hsqpos.ne']
  rw [← hxcos, hdiff]
  have hnum : r ^ N * |r * Real.cos ((N : ℝ) * θ) -
      Real.cos (((N + 1 : ℕ) : ℝ) * θ)| ≤ r ^ N * (1 + r) := by
    have hb : |r * Real.cos ((N : ℝ) * θ) -
        Real.cos (((N + 1 : ℕ) : ℝ) * θ)| ≤ 1 + r := by
      calc |r * Real.cos ((N : ℝ) * θ) -
            Real.cos (((N + 1 : ℕ) : ℝ) * θ)|
          ≤ |r * Real.cos ((N : ℝ) * θ)| +
              |Real.cos (((N + 1 : ℕ) : ℝ) * θ)| := abs_sub _ _
        _ = r * |Real.cos ((N : ℝ) * θ)| +
              |Real.cos (((N + 1 : ℕ) : ℝ) * θ)| := by
            rw [abs_mul, abs_of_nonneg hr0]
        _ ≤ r * 1 + 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_cos_le_one _
        _ = 1 + r := by ring
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hr0 N)
  have hden : Real.sqrt (ρ ^ 2 - 1) * (ρ - 1) ≤
      Real.sqrt (ρ ^ 2 - 1) * (ρ - Real.cos θ) := by
    apply mul_le_mul_of_nonneg_left _ hsqpos.le
    linarith
  rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hr0 N), abs_mul,
    abs_of_pos hsqpos, abs_of_pos hum]
  exact div_le_div₀ (mul_nonneg (pow_nonneg hr0 N) (by linarith)) hnum
    (by positivity) hden


/-- Crude exponential bound on Chebyshev polynomials on `[-M,M]`. -/
lemma abs_cheb_T_le_pow {x M : ℝ} (hx : |x| ≤ M) (hM : 1 ≤ M) :
    ∀ m : ℕ, |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| ≤ (4 * M) ^ m
  | 0 => by
      change |(Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval x| ≤ (4 * M) ^ 0
      rw [Polynomial.Chebyshev.T_zero]
      simp
  | 1 => by
      change |(Polynomial.Chebyshev.T ℝ (1 : ℤ)).eval x| ≤ (4 * M) ^ 1
      rw [Polynomial.Chebyshev.T_one]
      simp only [Polynomial.eval_X, pow_one]
      have h4 : M ≤ 4 * M := by linarith
      exact le_trans hx h4
  | m + 2 => by
      have hrec : (Polynomial.Chebyshev.T ℝ (((m + 2 : ℕ) : ℤ))).eval x =
          2 * x * (Polynomial.Chebyshev.T ℝ (((m + 1 : ℕ) : ℤ))).eval x -
            (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x := by
        simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      rw [hrec]
      have ih1 := abs_cheb_T_le_pow hx hM (m + 1)
      have ih0 := abs_cheb_T_le_pow hx hM m
      have hMpos : 0 < M := by linarith
      have hA4 : (4 : ℝ) ≤ 4 * M := by linarith
      have hApos : 0 < 4 * M := by linarith
      calc |2 * x * (Polynomial.Chebyshev.T ℝ (((m + 1 : ℕ) : ℤ))).eval x -
            (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x|
          ≤ |2 * x * (Polynomial.Chebyshev.T ℝ (((m + 1 : ℕ) : ℤ))).eval x| +
              |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| := abs_sub _ _
        _ = 2 * |x| *
              |(Polynomial.Chebyshev.T ℝ (((m + 1 : ℕ) : ℤ))).eval x| +
              |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| := by
            rw [abs_mul, abs_mul]
            norm_num
        _ ≤ 2 * M * (4 * M) ^ (m + 1) + (4 * M) ^ m := by
            gcongr
        _ ≤ (4 * M) ^ (m + 2) := by
            have hpow : (4 * M) ^ (m + 2) = (4 * M) ^ 2 * (4 * M) ^ m := by
              rw [pow_add]
              ring
            rw [hpow]
            have h1 : 2 * M * (4 * M) ^ (m + 1) =
                (2 * M * (4 * M)) * (4 * M) ^ m := by
              rw [pow_succ]
              ring
            rw [h1]
            have h2 : 2 * M * (4 * M) + 1 ≤ (4 * M) ^ 2 := by
              nlinarith [hMpos]
            have h3 : 0 ≤ (4 * M) ^ m := pow_nonneg hApos.le m
            nlinarith

/-- Explicit sup bound for the Chebyshev-pole approximant on `[-M,M]`. -/
lemma chebPole_sup_bound {ρ : ℝ} (hρ : 1 < ρ) (N : ℕ) {x M : ℝ}
    (hx : |x| ≤ M) (hM : 1 ≤ M) :
    |(chebPolePoly ρ N).eval x| ≤
      (1 / Real.sqrt (ρ ^ 2 - 1)) *
        (1 + 2 * ∑ k ∈ Finset.range N,
          (poleRz ρ) ^ (k + 1) * (4 * M) ^ (k + 1)) := by
  rw [chebPolePoly_eval]
  have hr0 : 0 ≤ poleRz ρ := (poleRz_pos hρ).le
  have hsqpos : 0 < Real.sqrt (ρ ^ 2 - 1) := sqrt_sq_sub_one_pos hρ
  have hsum : |∑ k ∈ Finset.range N,
      (poleRz ρ) ^ (k + 1) *
        (Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).eval x| ≤
      ∑ k ∈ Finset.range N, (poleRz ρ) ^ (k + 1) * (4 * M) ^ (k + 1) := by
    calc |∑ k ∈ Finset.range N,
          (poleRz ρ) ^ (k + 1) *
            (Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).eval x|
        ≤ ∑ k ∈ Finset.range N,
            |(poleRz ρ) ^ (k + 1) *
              (Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range N,
            (poleRz ρ) ^ (k + 1) *
              |(Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).eval x| := by
          apply Finset.sum_congr rfl
          intro k _
          rw [abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
      _ ≤ ∑ k ∈ Finset.range N, (poleRz ρ) ^ (k + 1) * (4 * M) ^ (k + 1) := by
          apply Finset.sum_le_sum
          intro k _
          exact mul_le_mul_of_nonneg_left (abs_cheb_T_le_pow hx hM (k + 1))
            (pow_nonneg hr0 _)
  have hS : |1 + 2 * ∑ k ∈ Finset.range N,
      (poleRz ρ) ^ (k + 1) *
        (Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).eval x| ≤
      1 + 2 * ∑ k ∈ Finset.range N, (poleRz ρ) ^ (k + 1) * (4 * M) ^ (k + 1) := by
    calc |1 + 2 * ∑ k ∈ Finset.range N,
          (poleRz ρ) ^ (k + 1) *
            (Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).eval x|
        ≤ 1 + |2 * ∑ k ∈ Finset.range N,
            (poleRz ρ) ^ (k + 1) *
              (Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).eval x| := by
          simpa using abs_add_le (1 : ℝ) (2 * ∑ k ∈ Finset.range N,
            (poleRz ρ) ^ (k + 1) *
              (Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).eval x)
      _ = 1 + 2 * |∑ k ∈ Finset.range N,
            (poleRz ρ) ^ (k + 1) *
              (Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ))).eval x| := by
          rw [abs_mul]
          norm_num
      _ ≤ 1 + 2 * ∑ k ∈ Finset.range N, (poleRz ρ) ^ (k + 1) * (4 * M) ^ (k + 1) := by
          linarith
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (ρ ^ 2 - 1))]
  exact mul_le_mul_of_nonneg_left hS (by positivity)

/-- The `z`-variable pole approximant for `(R s - z)⁻¹`. -/
def poleApproxZ (s : ℝ) (N : ℕ) : Polynomial ℝ := chebPolePoly (R s) N

lemma poleApproxZ_natDegree_le (s : ℝ) (N : ℕ) :
    (poleApproxZ s N).natDegree ≤ N :=
  chebPolePoly_natDegree_le (R s) N

lemma poleApproxZ_band_error {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) (N : ℕ)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    |(R s - z)⁻¹ - (poleApproxZ s N).eval z| ≤
      (poleRz (R s)) ^ N * (1 + poleRz (R s)) /
        (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1)) :=
  chebPole_error_bound (R_gt_one hs0 hs) N hz

lemma poleApproxZ_sup_bound {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) (N : ℕ)
    {z M : ℝ} (hz : |z| ≤ M) (hM : 1 ≤ M) :
    |(poleApproxZ s N).eval z| ≤
      (1 / Real.sqrt ((R s) ^ 2 - 1)) *
        (1 + 2 * ∑ k ∈ Finset.range N,
          (poleRz (R s)) ^ (k + 1) * (4 * M) ^ (k + 1)) :=
  chebPole_sup_bound (R_gt_one hs0 hs) N hz hM

#print axioms CD005Envelope.chebPole_sup_bound
#print axioms CD005Envelope.chebPole_error_bound
#print axioms CD005Envelope.poleApproxZ_band_error
#print axioms CD005Envelope.poleApproxZ_sup_bound
#print axioms CD005Envelope.poleApproxZ_natDegree_le
