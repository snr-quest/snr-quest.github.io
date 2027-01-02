import EnvelopeTransport
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology Function
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

/-!
# Chebyshev coefficient representation of z-polynomials

Every real polynomial `P` of degree `≤ n` is `Qfun s c` for some cosine
coefficient vector `c : Fin (n+1) → ℝ`, and its coefficient `ℓ¹` norm is
controlled by the supremum of `P` on `[A s, R s]`.  Consequently any
polynomial approximation of the actual target on the cosine band with an
explicit bound on the full interval gives a dual-objective upper bound.
-/

lemma chebyshevTSequence_leadingCoeff_isUnit (i : ℕ) :
    IsUnit ((Polynomial.Chebyshev.chebyshevTSequence ℝ) i).leadingCoeff := by
  rw [show (Polynomial.Chebyshev.chebyshevTSequence ℝ) i =
      Polynomial.Chebyshev.T ℝ (i : ℤ) from rfl]
  rw [Polynomial.Chebyshev.leadingCoeff_T]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))

/-- Chebyshev basis expansion of any polynomial with `natDegree ≤ n`. -/
lemma exists_cheb_coeffs (n : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ n) :
    ∃ a : Fin (n + 1) → ℝ,
      ∀ X : ℝ, P.eval X =
        ∑ k : Fin (n + 1), a k *
          (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval X := by
  classical
  let S : Polynomial.Sequence ℝ := Polynomial.Chebyshev.chebyshevTSequence ℝ
  let hCoeff : ∀ i, IsUnit (S i).leadingCoeff :=
    fun i => chebyshevTSequence_leadingCoeff_isUnit i
  let B : Module.Basis ℕ ℝ (Polynomial ℝ) := S.basis hCoeff
  let aF : ℕ →₀ ℝ := B.repr P
  let s : Finset ℕ := aF.support
  have hB : ∀ i, B i = Polynomial.Chebyshev.T ℝ (i : ℤ) := by
    intro i
    dsimp [B, S]
    rw [Polynomial.Sequence.basis_eq_self]
    rfl
  have hsum : ∑ i ∈ s, aF i • B i = P := by
    have h := B.linearCombination_repr (x := P)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    simpa [s, aF, smul_eq_mul] using h
  have hpair : Set.Pairwise {i | i ∈ s ∧ (fun j => aF j • B j) i ≠ 0}
      (Ne on fun i => (fun j => aF j • B j) i |>.degree) := by
    intro i hi j hj hij
    have hne_i : aF i ≠ 0 := Finsupp.mem_support_iff.mp hi.1
    have hne_j : aF j ≠ 0 := Finsupp.mem_support_iff.mp hj.1
    have hdeg_i : (aF i • B i).degree = (i : WithBot ℕ) := by
      have h1 : aF i • B i = Polynomial.C (aF i) * Polynomial.Chebyshev.T ℝ (i : ℤ) := by
        rw [← hB i]; exact (Polynomial.smul_eq_C_mul (aF i) (p := B i))
      rw [h1, Polynomial.degree_C_mul hne_i, Polynomial.Chebyshev.degree_T]
      simp
    have hdeg_j : (aF j • B j).degree = (j : WithBot ℕ) := by
      have h1 : aF j • B j = Polynomial.C (aF j) * Polynomial.Chebyshev.T ℝ (j : ℤ) := by
        rw [← hB j]; exact (Polynomial.smul_eq_C_mul (aF j) (p := B j))
      rw [h1, Polynomial.degree_C_mul hne_j, Polynomial.Chebyshev.degree_T]
      simp
    rw [Function.onFun, hdeg_i, hdeg_j]
    exact_mod_cast hij
  have hsupset : ∀ i ∈ s, i ≤ n := by
    intro i hi
    by_contra hgt
    have hgt' : n < i := Nat.lt_of_not_ge hgt
    have hdegSum : (∑ j ∈ s, aF j • B j).degree = s.sup (fun j => (aF j • B j).degree) := by
      apply Polynomial.degree_sum_eq_of_disjoint
      intro j hj k hk hjk
      exact hpair hj hk hjk
    have hmem : (fun j => aF j • B j) i ≠ 0 := by
      have hne_i : aF i ≠ 0 := Finsupp.mem_support_iff.mp hi
      exact smul_ne_zero hne_i (B.ne_zero i)
    have hle : (aF i • B i).degree ≤ (∑ j ∈ s, aF j • B j).degree := by
      rw [hdegSum]
      exact Finset.le_sup (f := fun j => (aF j • B j).degree) hi
    have hTi : (aF i • B i).degree = (i : WithBot ℕ) := by
      have hne_i : aF i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have h1 : aF i • B i = Polynomial.C (aF i) * Polynomial.Chebyshev.T ℝ (i : ℤ) := by
        rw [← hB i]; exact (Polynomial.smul_eq_C_mul (aF i) (p := B i))
      rw [h1, Polynomial.degree_C_mul hne_i, Polynomial.Chebyshev.degree_T]
      simp
    have hPdeg : P.degree ≤ (n : WithBot ℕ) := by
      calc P.degree ≤ (P.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
        _ ≤ (n : WithBot ℕ) := by exact_mod_cast hdeg
    rw [hsum] at hle
    have hle' : (i : WithBot ℕ) ≤ (n : WithBot ℕ) := by
      rw [← hTi]
      exact hle.trans hPdeg
    have : i ≤ n := by exact_mod_cast hle'
    omega
  have hzero : ∀ i, i ∉ Finset.range (n + 1) → aF i = 0 := by
    intro i hi
    by_contra hne
    have hi_s : i ∈ s := Finsupp.mem_support_iff.mpr hne
    have hle := hsupset i hi_s
    exact hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  let a : Fin (n + 1) → ℝ := fun k => aF k.val
  refine ⟨a, ?_⟩
  intro X
  have heval := congrArg (fun q : Polynomial ℝ => q.eval X) hsum
  rw [Polynomial.eval_finsetSum] at heval
  simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_C_mul] at heval
  have hsub : s ⊆ Finset.range (n + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hsupset i hi))
  have hzero' : ∀ i ∈ Finset.range (n + 1), i ∉ s →
      aF i * (B i).eval X = 0 := by
    intro i _ hni
    rw [Finsupp.notMem_support_iff.mp hni, zero_mul]
  have hsum2 : ∑ i ∈ s, aF i * (B i).eval X =
      ∑ i ∈ Finset.range (n + 1), aF i * (B i).eval X :=
    Finset.sum_subset hsub hzero'
  rw [← heval, hsum2]
  rw [← Fin.sum_univ_eq_sum_range (fun i => aF i * (B i).eval X) (n + 1)]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [a]
  rw [hB i]

/-- Affine reparametrisation of an arbitrary polynomial to the cosine cover. -/
lemma exists_Qfun_coeffs {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ n) :
    ∃ c : Fin (n + 1) → ℝ, ∀ z : ℝ, P.eval z = Qfun s c z := by
  classical
  let zs : ℝ := zScale s
  let xm : ℝ := xMid s
  let A0 : Polynomial ℝ :=
    P.comp (Polynomial.C (1 / zs) * Polynomial.X + Polynomial.C (-(xm / zs)))
  have hAeval : ∀ X : ℝ, A0.eval X = P.eval ((X - xm) / zs) := by
    intro X
    dsimp [A0]
    rw [Polynomial.eval_comp]
    congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring_nf
  have hAdeg : A0.natDegree ≤ n := by
    have hcomp : A0.natDegree ≤ P.natDegree *
        (Polynomial.C (1 / zs) * Polynomial.X + Polynomial.C (-(xm / zs))).natDegree :=
      Polynomial.natDegree_comp_le
    have hlin : (Polynomial.C (1 / zs) * Polynomial.X +
        Polynomial.C (-(xm / zs))).natDegree ≤ 1 := by
      have h1 : (Polynomial.C (1 / zs) * Polynomial.X).natDegree ≤ 1 := by
        simpa using (Polynomial.natDegree_C_mul_X_pow_le (1 / zs) 1)
      have h2 : (Polynomial.C (-(xm / zs))).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_C]
        exact zero_le_one
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
    calc A0.natDegree ≤ P.natDegree * 1 := le_trans hcomp (Nat.mul_le_mul_left _ hlin)
      _ = P.natDegree := Nat.mul_one _
      _ ≤ n := hdeg
  obtain ⟨a, ha⟩ := exists_cheb_coeffs n A0 hAdeg
  refine ⟨a, ?_⟩
  intro z
  have h1 : P.eval z = A0.eval (xOfZ s z) := by
    rw [hAeval]
    have hz : (xOfZ s z - xm) / zs = z := by
      dsimp [xm, zs]
      exact zOfX_xOfZ hs0 hs z
    rw [hz]
  calc P.eval z = A0.eval (xOfZ s z) := h1
    _ = ∑ k : Fin (n + 1), a k *
          (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (xOfZ s z) := ha _
    _ = Qfun s a z := by
      rfl

/-- Coefficient `ℓ¹` bound transferred from the full interval `[A s, R s]`. -/
lemma sum_abs_coeff_le_of_Qfun_eq {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) (P : Polynomial ℝ)
    (heq : ∀ z : ℝ, P.eval z = Qfun s c z) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ z ∈ Set.Icc (A s) (R s), |P.eval z| ≤ M) :
    (∑ k : Fin (n + 1), |c k|) ≤ 2 * (n + 1 : ℝ) * M := by
  apply sum_abs_coeff_le_of_Q_bound hs0 hs c hM
  intro z hz
  rw [← heq z]
  exact hP z hz

/-- `approxE` bound from a uniform band error of a represented polynomial. -/
lemma approxE_le_of_poly {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) (P : Polynomial ℝ)
    (heq : ∀ z : ℝ, P.eval z = Qfun s c z)
    {ε Mw : ℝ} (hε : 0 ≤ ε) (hMw : 0 ≤ Mw)
    (hweight : ∀ z ∈ Set.Icc (-1 : ℝ) 1, weightedQ s z ≤ Mw)
    (hband : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |target s z - P.eval z| ≤ ε) :
    approxE s c ≤ Real.sqrt (2 * Mw) * ε := by
  have hcont_t : ContinuousOn (fun z : ℝ =>
      (target s z - Qfun s c z) ^ 2 * weightedQ s z) (Set.Icc (-1 : ℝ) 1) := by
    have h1 : ContinuousOn (fun z : ℝ => target s z - Qfun s c z)
        (Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_target hs0 hs).sub (continuousOn_Qfun hs0 hs c)
    exact (h1.pow 2).mul (continuous_weightedQ hs0 hs)
  have hint_t : IntervalIntegrable
      (fun z : ℝ => (target s z - Qfun s c z) ^ 2 * weightedQ s z)
      MeasureTheory.volume (-1 : ℝ) 1 :=
    hcont_t.intervalIntegrable
  have hconst_int : IntervalIntegrable (fun _ : ℝ => ε ^ 2 * Mw)
      MeasureTheory.volume (-1 : ℝ) 1 := intervalIntegrable_const
  have hle : (∫ z in (-1 : ℝ)..1, (target s z - Qfun s c z) ^ 2 * weightedQ s z) ≤
      ∫ _z in (-1 : ℝ)..1, ε ^ 2 * Mw := by
    apply intervalIntegral.integral_mono_on (by norm_num) hint_t hconst_int
    intro z hz
    have hdiff : |target s z - Qfun s c z| ≤ ε := by
      rw [← heq z]
      exact hband z hz
    have hsqz : (target s z - Qfun s c z) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hw : weightedQ s z ≤ Mw := hweight z hz
    have hw0 : 0 ≤ weightedQ s z := (weightedQ_pos hs0 hs hz).le
    exact mul_le_mul hsqz hw hw0 (sq_nonneg ε)
  have hconst_eval : (∫ _z in (-1 : ℝ)..1, ε ^ 2 * Mw) = 2 * Mw * ε ^ 2 := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hsq : approxE s c ^ 2 ≤ 2 * Mw * ε ^ 2 := by
    rw [approxE_sq_eq hs0 hs c]
    rw [← hconst_eval]
    exact hle
  have hsq2 : Real.sqrt (approxE s c ^ 2) ≤ Real.sqrt (2 * Mw * ε ^ 2) := by
    exact Real.sqrt_le_sqrt hsq
  have hleft : Real.sqrt (approxE s c ^ 2) = approxE s c := by
    exact Real.sqrt_sq (approxE_nonneg s c)
  have h2 : Real.sqrt (2 * Mw * ε ^ 2) = Real.sqrt (2 * Mw) * ε := by
    rw [show 2 * Mw * ε ^ 2 = (2 * Mw) * ε ^ 2 by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε]
  rw [hleft, h2] at hsq2
  exact hsq2

/-- `quantE` bound from a represented polynomial with full-interval sup bound. -/
lemma quantE_le_of_poly {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n B : ℕ}
    (c : Fin (n + 1) → ℝ) (P : Polynomial ℝ)
    (heq : ∀ z : ℝ, P.eval z = Qfun s c z) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ z ∈ Set.Icc (A s) (R s), |P.eval z| ≤ M) :
    quantE s B c ≤ epsBE B * gainNorm s * (2 * (n + 1 : ℝ) * M) := by
  unfold quantE
  apply mul_le_mul_of_nonneg_left _ (lambda_nonneg s B)
  exact sum_abs_coeff_le_of_Qfun_eq hs0 hs c P heq hM hP

/-- Any polynomial approximation of the actual target on the cosine band, with
an explicit full-interval supremum bound, gives a cosine coefficient vector
whose dual objective is bounded in the exact `approxE + quantE` form. -/
theorem exists_coeff_dualE_le_of_poly {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8)
    {n B : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree ≤ n)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hband : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |target s z - P.eval z| ≤ ε)
    (hsup : ∀ z ∈ Set.Icc (A s) (R s), |P.eval z| ≤ M) :
    ∃ (c : Fin (n + 1) → ℝ) (Cw : ℝ), 0 ≤ Cw ∧
      dualE s B c ≤ Cw * ε + epsBE B * gainNorm s * (2 * (n + 1 : ℝ) * M) := by
  obtain ⟨m, Mw, hm, hMwpos, hMw⟩ := weightedQ_bounds hs0 hs
  obtain ⟨c, hc⟩ := exists_Qfun_coeffs hs0 hs P hdeg
  refine ⟨c, Real.sqrt (2 * Mw), Real.sqrt_nonneg _, ?_⟩
  have hMwb : 0 ≤ Mw := hMwpos.le
  have hweight : ∀ z ∈ Set.Icc (-1 : ℝ) 1, weightedQ s z ≤ Mw :=
    fun z hz => (hMw z hz).2
  have happ := approxE_le_of_poly hs0 hs c P hc hε hMwb hweight hband
  have hq := quantE_le_of_poly (B := B) hs0 hs c P hc hM hsup
  unfold dualE
  linarith

/-- The same bound for the analytic radius `sInf (range (dualE s B ·))`. -/
theorem exists_coeff_analyticE_le_of_poly {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8)
    {n B : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree ≤ n)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hband : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |target s z - P.eval z| ≤ ε)
    (hsup : ∀ z ∈ Set.Icc (A s) (R s), |P.eval z| ≤ M) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧
      analyticE s n B ≤ Cw * ε + epsBE B * gainNorm s * (2 * (n + 1 : ℝ) * M) := by
  obtain ⟨c, Cw, hCw, hdual⟩ :=
    exists_coeff_dualE_le_of_poly hs0 hs P hdeg hε hM hband hsup
  exact ⟨Cw, hCw, analyticE_le_dualE s n B c |>.trans hdual⟩

#print axioms CD005Envelope.exists_cheb_coeffs
#print axioms CD005Envelope.exists_Qfun_coeffs
#print axioms CD005Envelope.exists_coeff_dualE_le_of_poly
#print axioms CD005Envelope.exists_coeff_analyticE_le_of_poly
