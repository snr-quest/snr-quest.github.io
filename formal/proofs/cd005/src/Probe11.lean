import Probe10
import PoleZ
import ActualTransport
import PolynomialL2SupBound
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

/-!
# Lower transport: from `dualE` to `ModelPoleApprox`

For fixed `s ∈ (0,1/8)`, `n`, `B ≥ 1` and a coefficient vector
`coef : Fin (n+1) → ℝ`, we build a polynomial `P` of degree `≤ n`
approximating the model pole `(R s - z)⁻¹` on `[-1,1]` with error

    C1 * (n+2) * dualE s B coef + C2 * (n+2) * epsRes(s,n),

where `epsRes(s,n)` is the explicit exponential remainder

    308000/3 * (yBandMax s / 2)^(n+1)
      + (3072 / zScale s) * poleRz (R s)^(n+1) * (1 + poleRz (R s))
          / (sqrt ((R s)^2 - 1) * (R s - 1)),

and satisfying the left-plate bound

    C3 * (1 + dualE s B coef / (epsBE B * gainNorm s)) + C4 * (n+1)
      on [A s, -1] (hence on [A s, c] for every c < -1).
-/

/-- The Chebyshev polynomial in `z` attached to a cosine coefficient vector. -/
def polyOfCoeffs (s : ℝ) {n : ℕ} (coef : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ k : Fin (n + 1), Polynomial.C (coef k) *
    (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).comp
      (Polynomial.C (xMid s) + Polynomial.C (zScale s) * Polynomial.X)

lemma polyOfCoeffs_eval (s : ℝ) {n : ℕ} (coef : Fin (n + 1) → ℝ) (z : ℝ) :
    (polyOfCoeffs s coef).eval z = Qfun s coef z := by
  unfold polyOfCoeffs Qfun chebPoly
  change (Polynomial.evalRingHom z) (∑ k : Fin (n + 1), Polynomial.C (coef k) *
    (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).comp
      (Polynomial.C (xMid s) + Polynomial.C (zScale s) * Polynomial.X)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, xOfZ]

lemma polyOfCoeffs_natDegree_le (s : ℝ) {n : ℕ} (coef : Fin (n + 1) → ℝ) :
    (polyOfCoeffs s coef).natDegree ≤ n := by
  unfold polyOfCoeffs
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_comp_le).trans ?_
  have hT : (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).natDegree ≤ k.val := by
    rw [Polynomial.Chebyshev.natDegree_T]
    exact le_of_eq (Int.natAbs_natCast k.val)
  have haff : (Polynomial.C (xMid s) + Polynomial.C (zScale s) * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [max_le_iff]
    constructor
    · rw [Polynomial.natDegree_C]
      norm_num
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
  calc (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).natDegree *
        (Polynomial.C (xMid s) + Polynomial.C (zScale s) * Polynomial.X).natDegree
      ≤ k.val * 1 := Nat.mul_le_mul hT haff
    _ = k.val := by ring
    _ ≤ n := Nat.lt_succ_iff.mp k.isLt

lemma epsBE_pos {B : ℕ} (hB : 1 ≤ B) : 0 < epsBE B := by
  unfold epsBE
  apply one_div_pos.mpr
  apply Nat.cast_pos.mpr
  have hpow : 0 < 2 ^ B := pow_pos (by norm_num) B
  have hge : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  omega

/-- If a polynomial `Qref` of degree `≤ n+1` approximates `target s` within
`eref` on the cosine band, then the polynomial `Qfun s coef` (viewed as a
polynomial of degree `≤ n` in `z`) approximates `target s` within
`eref + (n+2) * (2 eref + sqrt 2 * l2err s coef)`. -/
lemma sup_target_sub_Qfun_le
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {n : ℕ} (coef : Fin (n + 1) → ℝ)
    (Qref : Polynomial ℝ) (hQrefdeg : Qref.natDegree ≤ n + 1)
    {eref : ℝ} (heref : 0 ≤ eref)
    (hQrefband : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |target s z - Qref.eval z| ≤ eref) :
    ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |target s z - Qfun s coef z| ≤
        eref + ((n : ℝ) + 2) * (2 * eref + Real.sqrt 2 * l2err s coef) := by
  set l2 : ℝ := l2err s coef with hl2def
  set Pc : Polynomial ℝ := polyOfCoeffs s coef with hPc
  have hPceval : ∀ z : ℝ, Pc.eval z = Qfun s coef z := fun z => polyOfCoeffs_eval s coef z
  have hcont_ref : ContinuousOn (fun z : ℝ => (target s z - Qref.eval z) ^ 2) (Set.Icc (-1 : ℝ) 1) := by
    have h := (continuousOn_target hs0 hs8).sub Qref.continuous.continuousOn
    exact h.pow 2
  have hint_ref : IntervalIntegrable (fun z : ℝ => (target s z - Qref.eval z) ^ 2)
      volume (-1) 1 := hcont_ref.intervalIntegrable
  have href_sq : ∫ z in (-1 : ℝ)..1, (target s z - Qref.eval z) ^ 2 ≤ 2 * eref ^ 2 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => eref ^ 2) volume (-1) 1 :=
      intervalIntegrable_const
    have hmono : ∫ z in (-1 : ℝ)..1, (target s z - Qref.eval z) ^ 2 ≤
        ∫ _z in (-1 : ℝ)..1, eref ^ 2 := by
      apply intervalIntegral.integral_mono_on (by norm_num) hint_ref hconst
      intro z hz
      have h := pow_le_pow_left₀ (abs_nonneg (target s z - Qref.eval z)) (hQrefband z hz) 2
      simpa [sq_abs] using h
    rw [intervalIntegral.integral_const] at hmono
    norm_num at hmono ⊢
    exact hmono
  have hcont_tgt : ContinuousOn (fun z : ℝ => (target s z - Pc.eval z) ^ 2) (Set.Icc (-1 : ℝ) 1) := by
    have h := (continuousOn_target hs0 hs8).sub Pc.continuous.continuousOn
    exact h.pow 2
  have hint_tgt : IntervalIntegrable (fun z : ℝ => (target s z - Pc.eval z) ^ 2)
      volume (-1) 1 := hcont_tgt.intervalIntegrable
  have hint_diff_cont : Continuous (fun z : ℝ => Pc.eval z - Qref.eval z) :=
    Pc.continuous.sub Qref.continuous
  have hint_diff : IntervalIntegrable (fun z : ℝ => (Pc.eval z - Qref.eval z) ^ 2)
      volume (-1) 1 := (hint_diff_cont.pow 2).intervalIntegrable (-1) 1
  have hpoint_sq : ∀ z ∈ Set.Icc (-1 : ℝ) 1, (Pc.eval z - Qref.eval z) ^ 2 ≤
      2 * (target s z - Qref.eval z) ^ 2 + 2 * (target s z - Pc.eval z) ^ 2 := by
    intro z hz
    have h : Pc.eval z - Qref.eval z =
        (target s z - Qref.eval z) - (target s z - Pc.eval z) := by ring
    rw [h]
    nlinarith [sq_nonneg ((target s z - Qref.eval z) + (target s z - Pc.eval z))]
  have hint_rhs : IntervalIntegrable
      (fun z : ℝ => 2 * (target s z - Qref.eval z) ^ 2 + 2 * (target s z - Pc.eval z) ^ 2)
      volume (-1) 1 :=
    (hint_ref.const_mul 2).add (hint_tgt.const_mul 2)
  have hdiff_sq : ∫ z in (-1 : ℝ)..1, (Pc.eval z - Qref.eval z) ^ 2 ≤
      2 * (∫ z in (-1 : ℝ)..1, (target s z - Qref.eval z) ^ 2) +
        2 * (∫ z in (-1 : ℝ)..1, (target s z - Pc.eval z) ^ 2) := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_diff hint_rhs hpoint_sq
    rw [intervalIntegral.integral_add (hint_ref.const_mul 2) (hint_tgt.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have htgt_eq : ∫ z in (-1 : ℝ)..1, (target s z - Pc.eval z) ^ 2 = l2 ^ 2 := by
    rw [hl2def, l2err_sq]
    apply intervalIntegral.integral_congr
    intro z hz
    dsimp only
    rw [hPceval]
  have hdiff_sq2 : ∫ z in (-1 : ℝ)..1, (Pc.eval z - Qref.eval z) ^ 2 ≤
      4 * eref ^ 2 + 2 * l2 ^ 2 := by
    have h := hdiff_sq
    rw [htgt_eq] at h
    have h2 := mul_le_mul_of_nonneg_left href_sq (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hsqrt_diff : Real.sqrt (∫ z in (-1 : ℝ)..1, (Pc.eval z - Qref.eval z) ^ 2) ≤
      2 * eref + Real.sqrt 2 * l2 := by
    have hnonneg : 0 ≤ 2 * eref + Real.sqrt 2 * l2 := by
      have := Real.sqrt_nonneg 2
      have := l2err_nonneg s coef
      positivity
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hl2_nonneg' : 0 ≤ l2 := by rw [hl2def]; exact l2err_nonneg s coef
    have hcross : 0 ≤ 4 * Real.sqrt 2 * eref * l2 := by
      exact mul_nonneg (mul_nonneg (by positivity) heref) hl2_nonneg'
    nlinarith [hdiff_sq2, hsq2, hcross]
  have hnik : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |Pc.eval z - Qref.eval z| ≤ ((n : ℝ) + 2) * (2 * eref + Real.sqrt 2 * l2) := by
    intro z hz
    have hPdeg : (Pc - Qref).natDegree ≤ (n + 1) := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (polyOfCoeffs_natDegree_le s coef).trans (by omega)
      · exact hQrefdeg
    have h := CD005Legendre.abs_eval_le_of_l2_expansion (n + 1) (Pc - Qref) hPdeg hz
    have hint_eq : CD005Legendre.intPoly ((Pc - Qref) * (Pc - Qref)) =
        ∫ z' in (-1 : ℝ)..1, (Pc.eval z' - Qref.eval z') ^ 2 := by
      unfold CD005Legendre.intPoly
      apply intervalIntegral.integral_congr
      intro z' hz'
      simp only [Polynomial.eval_mul, Polynomial.eval_sub]
      ring
    rw [hint_eq, Polynomial.eval_sub] at h
    have hNcast : (((n + 1 : ℕ)) : ℝ) + 1 = (n : ℝ) + 2 := by
      push_cast; ring
    rw [hNcast] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsqrt_diff (by positivity))
  intro z hz
  rw [← hPceval z]
  have h1 : target s z - Pc.eval z =
      (target s z - Qref.eval z) + (Qref.eval z - Pc.eval z) := by ring
  have hstep1 : |target s z - Pc.eval z| ≤
      |target s z - Qref.eval z| + |Pc.eval z - Qref.eval z| := by
    rw [h1]
    exact (abs_add_le _ _).trans (le_of_eq (by rw [abs_sub_comm (Qref.eval z) (Pc.eval z)]))
  have hstep2 : |target s z - Qref.eval z| + |Pc.eval z - Qref.eval z| ≤
      eref + ((n : ℝ) + 2) * (2 * eref + Real.sqrt 2 * l2) :=
    add_le_add (hQrefband z hz) (hnik z hz)
  exact hstep1.trans hstep2

theorem exists_modelPoleApprox_of_dualE
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    ∃ C1 C2 C3 C4 : ℝ,
      0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧
      ∀ {n : ℕ} {B : ℕ}, 1 ≤ B → ∀ (coef : Fin (n + 1) → ℝ),
        ∃ (P : Polynomial ℝ), P.natDegree ≤ n ∧
          (∀ z ∈ Set.Icc (-1 : ℝ) 1,
            |(R s - z)⁻¹ - P.eval z| ≤
              C1 * ((n : ℝ) + 2) * dualE s B coef +
              C2 * ((n : ℝ) + 2) *
                ((308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
                  (3072 / zScale s) *
                    ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
                      (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))))) ∧
          (∀ z ∈ Set.Icc (A s) (-1 : ℝ),
            |P.eval z| ≤
              C3 * (1 + dualE s B coef / (epsBE B * gainNorm s)) +
              C4 * ((n : ℝ) + 1)) := by
  obtain ⟨mw0, Mw0, hmw0, hMw0, hw0⟩ := weightedQ_bounds hs0 hs8
  have hsmw0 : 0 < Real.sqrt mw0 := Real.sqrt_pos.mpr hmw0
  have hzs0 : 0 < zScale s := zScale_pos hs0 hs8
  set C1 : ℝ := (zScale s / 3072) * Real.sqrt 2 / Real.sqrt mw0 with hC1
  set C2 : ℝ := 3 * (zScale s / 3072) with hC2
  set C3 : ℝ := zScale s / 3072 with hC3
  set C4 : ℝ := 38500 * (zScale s / 3072) with hC4
  have hC1pos : 0 < C1 := by rw [hC1]; positivity
  have hC2pos : 0 < C2 := by rw [hC2]; positivity
  have hC3pos : 0 < C3 := by rw [hC3]; positivity
  have hC4pos : 0 < C4 := by rw [hC4]; positivity
  have hscale_pos : 0 < zScale s / 3072 := div_pos hzs0 (by norm_num)
  refine ⟨C1, C2, C3, C4, hC1pos, hC2pos, hC3pos, hC4pos, ?_⟩
  intro n B hB coef
  have hzs : 0 < zScale s := hzs0
  have hzsne : zScale s ≠ 0 := hzs.ne'
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  have hRz_pos : ∀ z ∈ Set.Icc (-1 : ℝ) 1, 0 < R s - z := fun z hz =>
    R_sub_pos hs0 hs8 hz
  -- abbreviations
  have hN1 : 1 ≤ n + 1 := by omega
  set epsg : ℝ := (308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) with hepsg
  set epsp : ℝ := (poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
      (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1)) with hepsp
  set poleCoeff : ℝ := 3072 / zScale s with hpole
  set epsRes : ℝ := epsg + poleCoeff * epsp with hepsRes
  have hepsg_nonneg : 0 ≤ epsg := by
    rw [hepsg]
    have hbm_nonneg : 0 ≤ yBandMax s := by
      rw [yBandMax_eq hs0 hs8]
      linarith [Real.cos_le_one (π / 8 + π * s)]
    have : 0 ≤ yBandMax s / 2 := div_nonneg hbm_nonneg (by norm_num)
    positivity
  have hepsp_nonneg : 0 ≤ epsp := by
    rw [hepsp]
    have hr0 : 0 ≤ poleRz (R s) := (poleRz_pos hR1).le
    have hsq : 0 < Real.sqrt ((R s) ^ 2 - 1) := sqrt_sq_sub_one_pos hR1
    have hR1' : 0 < R s - 1 := by linarith
    apply div_nonneg
    · exact mul_nonneg (pow_nonneg hr0 (n + 1)) (by linarith)
    · positivity
  have hpole_nonneg : 0 ≤ poleCoeff := by
    rw [hpole]; positivity
  have hepsRes_nonneg : 0 ≤ epsRes := by
    rw [hepsRes]
    exact add_nonneg hepsg_nonneg (mul_nonneg hpole_nonneg hepsp_nonneg)
  -- data from target transport
  obtain ⟨hQgdegN, hQgband, hQgplate⟩ := target_transport_poly_two s hs0 hs8 (n + 1) hN1
  have hQgdeg : (Qg s (n + 1)).natDegree ≤ n := by
    have h := hQgdegN
    omega
  -- reference polynomial
  set Qref : Polynomial ℝ := Polynomial.C poleCoeff * poleApproxZ s (n + 1) + Qg s (n + 1) with hQref
  have hQrefdeg : Qref.natDegree ≤ (n + 1) := by
    rw [hQref]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact poleApproxZ_natDegree_le s (n + 1)
    · exact hQgdegN.trans (Nat.sub_le _ _)
  have hQrefband : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |target s z - Qref.eval z| ≤ epsRes := by
    intro z hz
    have hRz : R s - z ≠ 0 := (hRz_pos z hz).ne'
    have hid : target s z - Qref.eval z =
        (target s z - poleCoeff / (R s - z) - (Qg s (n + 1)).eval z) +
          poleCoeff * ((R s - z)⁻¹ - (poleApproxZ s (n + 1)).eval z) := by
      rw [hQref, hpole]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      field_simp [hRz]
      ring
    have h1 : |target s z - poleCoeff / (R s - z) - (Qg s (n + 1)).eval z| ≤ epsg := by
      rw [hpole, hepsg]
      simpa using hQgband z hz
    have h2 : |poleCoeff * ((R s - z)⁻¹ - (poleApproxZ s (n + 1)).eval z)| ≤
        poleCoeff * epsp := by
      rw [abs_mul, abs_of_nonneg hpole_nonneg]
      apply mul_le_mul_of_nonneg_left _ hpole_nonneg
      rw [hepsp]
      simpa using poleApproxZ_band_error hs0 hs8 (n + 1) hz
    rw [hid]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [hepsRes]
  -- l2 bound for the polynomial attached to coef (constant `mw0` from `s`)
  set l2 : ℝ := l2err s coef with hl2def
  have hl2_nonneg : 0 ≤ l2 := l2err_nonneg s coef
  have hmw_le : Real.sqrt mw0 * l2 ≤ approxE s coef := by
    have hsq := (approxE_sq_weighted_bounds hs0 hs8 coef hmw0 hMw0 hw0).1
    have hsqrt := Real.sqrt_le_sqrt hsq
    have hleft : Real.sqrt (mw0 * l2 ^ 2) = Real.sqrt mw0 * l2 := by
      rw [Real.sqrt_mul hmw0.le]
      congr 1
      exact Real.sqrt_sq hl2_nonneg
    have hright : Real.sqrt (approxE s coef ^ 2) = approxE s coef :=
      Real.sqrt_sq (approxE_nonneg s coef)
    rwa [hleft, hright] at hsqrt
  have hl2_le : l2 ≤ dualE s B coef / Real.sqrt mw0 := by
    have h1 : l2 ≤ approxE s coef / Real.sqrt mw0 := by
      rw [le_div_iff₀ hsmw0]
      rw [mul_comm]
      exact hmw_le
    have h2 : approxE s coef ≤ dualE s B coef := by
      rw [dualE]
      have hq : 0 ≤ quantE s B coef := by
        unfold quantE
        exact mul_nonneg (lambda_nonneg s B) (Finset.sum_nonneg (fun k _ => abs_nonneg _))
      linarith
    exact h1.trans (div_le_div_of_nonneg_right h2 hsmw0.le)
  -- sup bound for the coefficients polynomial from the Nikolskii inequality
  have hPcband : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |target s z - Qfun s coef z| ≤
        epsRes + ((n : ℝ) + 2) * (2 * epsRes + Real.sqrt 2 * l2) := by
    have hQrefdeg' : Qref.natDegree ≤ n + 1 := by omega
    have h := sup_target_sub_Qfun_le hs0 hs8 coef Qref hQrefdeg' hepsRes_nonneg hQrefband
    simpa [hl2def] using h
  set Pc : Polynomial ℝ := polyOfCoeffs s coef with hPc
  have hPceval : ∀ z : ℝ, Pc.eval z = Qfun s coef z := fun z => polyOfCoeffs_eval s coef z
  have hPcbandP : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |target s z - Pc.eval z| ≤
        epsRes + ((n : ℝ) + 2) * (2 * epsRes + Real.sqrt 2 * l2) := by
    intro z hz
    rw [hPceval]
    exact hPcband z hz
  -- the transported polynomial
  set P0 : Polynomial ℝ :=
    Polynomial.C (zScale s / 3072) * (Pc - Qg s (n + 1)) with hP0def
  have hP0eval : ∀ z : ℝ, P0.eval z =
      (zScale s / 3072) * (Pc.eval z - (Qg s (n + 1)).eval z) := by
    intro z
    rw [hP0def]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
  have hP0deg : P0.natDegree ≤ n := by
    rw [hP0def]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact polyOfCoeffs_natDegree_le s coef
    · exact hQgdeg
  refine ⟨P0, hP0deg, ?_, ?_⟩
  · intro z hz
    have hRz : R s - z ≠ 0 := (hRz_pos z hz).ne'
    have hid : (R s - z)⁻¹ - P0.eval z =
        (zScale s / 3072) *
          ((target s z - Pc.eval z) -
            (target s z - (3072 / zScale s) / (R s - z) - (Qg s (n + 1)).eval z)) := by
      rw [hP0eval]
      field_simp [hRz, hzsne]
      ring
    have hrem : |target s z - (3072 / zScale s) / (R s - z) - (Qg s (n + 1)).eval z| ≤ epsg := by
      rw [hepsg]
      simpa using hQgband z hz
    have htri : |(target s z - Pc.eval z) -
          (target s z - (3072 / zScale s) / (R s - z) - (Qg s (n + 1)).eval z)| ≤
        |target s z - Pc.eval z| +
          |target s z - (3072 / zScale s) / (R s - z) - (Qg s (n + 1)).eval z| := by
      have := abs_sub (target s z - Pc.eval z)
        (target s z - (3072 / zScale s) / (R s - z) - (Qg s (n + 1)).eval z)
      simpa [sub_sub_sub_cancel_right] using this
    have hstep : |(R s - z)⁻¹ - P0.eval z| ≤ (zScale s / 3072) *
        ((epsRes + ((n : ℝ) + 2) * (2 * epsRes + Real.sqrt 2 * l2)) + epsg) := by
      rw [hid, abs_mul, abs_of_pos hscale_pos]
      apply mul_le_mul_of_nonneg_left ?_ hscale_pos.le
      calc |(target s z - Pc.eval z) -
              (target s z - (3072 / zScale s) / (R s - z) - (Qg s (n + 1)).eval z)|
          ≤ |target s z - Pc.eval z| +
              |target s z - (3072 / zScale s) / (R s - z) - (Qg s (n + 1)).eval z| := htri
        _ ≤ (epsRes + ((n : ℝ) + 2) * (2 * epsRes + Real.sqrt 2 * l2)) + epsg :=
            add_le_add (hPcbandP z hz) hrem
    -- compare the scalar factor with C1, C2
    have hm2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hlin : |(R s - z)⁻¹ - P0.eval z| ≤ (zScale s / 3072) *
        (3 * ((n : ℝ) + 2) * epsRes + ((n : ℝ) + 2) * Real.sqrt 2 * l2) := by
      refine hstep.trans ?_
      apply mul_le_mul_of_nonneg_left ?_ hscale_pos.le
      have h1 : epsRes + ((n : ℝ) + 2) * (2 * epsRes + Real.sqrt 2 * l2) + epsg =
          (1 + 2 * ((n : ℝ) + 2)) * epsRes + ((n : ℝ) + 2) * Real.sqrt 2 * l2 + epsg := by
        ring
      rw [h1]
      have h2 : (1 + 2 * ((n : ℝ) + 2)) * epsRes + ((n : ℝ) + 2) * Real.sqrt 2 * l2 + epsg
          ≤ 3 * ((n : ℝ) + 2) * epsRes + ((n : ℝ) + 2) * Real.sqrt 2 * l2 := by
        have heps : epsg ≤ epsRes := by
          rw [hepsRes]; linarith [mul_nonneg hpole_nonneg hepsp_nonneg]
        have hm1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have hA_le : epsRes ≤ ((n : ℝ) + 1) * epsRes := by
          have := mul_le_mul_of_nonneg_right hm1 hepsRes_nonneg
          simpa using this
        have hchain : epsg ≤ ((n : ℝ) + 1) * epsRes := le_trans heps hA_le
        calc (1 + 2 * ((n : ℝ) + 2)) * epsRes + ((n : ℝ) + 2) * Real.sqrt 2 * l2 + epsg
            ≤ (1 + 2 * ((n : ℝ) + 2)) * epsRes + ((n : ℝ) + 2) * Real.sqrt 2 * l2 +
                ((n : ℝ) + 1) * epsRes := by linarith [hchain]
          _ = 3 * ((n : ℝ) + 2) * epsRes + ((n : ℝ) + 2) * Real.sqrt 2 * l2 := by ring
      exact h2
    have hl2term : (zScale s / 3072) *
        (3 * ((n : ℝ) + 2) * epsRes + ((n : ℝ) + 2) * Real.sqrt 2 * l2) ≤
        C1 * ((n : ℝ) + 2) * dualE s B coef + C2 * ((n : ℝ) + 2) * epsRes := by
      have h1 : (zScale s / 3072) * (((n : ℝ) + 2) * Real.sqrt 2 * l2) ≤
          C1 * ((n : ℝ) + 2) * dualE s B coef := by
        rw [hC1]
        have hl2' : l2 ≤ dualE s B coef / Real.sqrt mw0 := hl2_le
        have hcoef : 0 ≤ (zScale s / 3072) * (((n : ℝ) + 2) * Real.sqrt 2) := by positivity
        calc (zScale s / 3072) * (((n : ℝ) + 2) * Real.sqrt 2 * l2)
            = ((zScale s / 3072) * (((n : ℝ) + 2) * Real.sqrt 2)) * l2 := by ring
          _ ≤ ((zScale s / 3072) * (((n : ℝ) + 2) * Real.sqrt 2)) *
                (dualE s B coef / Real.sqrt mw0) :=
              mul_le_mul_of_nonneg_left hl2' hcoef
          _ = ((zScale s / 3072) * Real.sqrt 2 / Real.sqrt mw0) *
                ((n : ℝ) + 2) * dualE s B coef := by ring
      have h2 : (zScale s / 3072) * (3 * ((n : ℝ) + 2) * epsRes) =
          C2 * ((n : ℝ) + 2) * epsRes := by
        rw [hC2]; ring
      calc (zScale s / 3072) *
            (3 * ((n : ℝ) + 2) * epsRes + ((n : ℝ) + 2) * Real.sqrt 2 * l2)
          = (zScale s / 3072) * (((n : ℝ) + 2) * Real.sqrt 2 * l2) +
              (zScale s / 3072) * (3 * ((n : ℝ) + 2) * epsRes) := by ring
        _ ≤ C1 * ((n : ℝ) + 2) * dualE s B coef + C2 * ((n : ℝ) + 2) * epsRes := by
            rw [h2]; exact add_le_add h1 le_rfl
    exact hlin.trans hl2term
  · intro z hz
    have hzR : z ∈ Set.Icc (A s) (R s) := by
      constructor
      · exact hz.1
      · have : (-1 : ℝ) ≤ R s := by linarith
        linarith [hz.2]
    have hlam_pos : 0 < epsBE B * gainNorm s :=
      mul_pos (epsBE_pos hB) (gainNorm_pos hs0 hs8)
    have hzSup_nonneg : 0 ≤ zSup s coef := zSup_nonneg hs0 hs8 (n := n) (c := coef)
    have hquant_ge := quantE_ge_zSup (s := s) (n := n) (B := B) hs0 hs8 coef
    have hquant_le : quantE s B coef ≤ dualE s B coef := by
      rw [dualE]
      linarith [approxE_nonneg s coef]
    have hzSup_le : zSup s coef ≤ dualE s B coef / (epsBE B * gainNorm s) := by
      have h : epsBE B * gainNorm s * zSup s coef ≤ dualE s B coef :=
        le_trans hquant_ge hquant_le
      rw [le_div_iff₀ hlam_pos]
      rw [mul_comm]
      exact h
    have hQc : |Pc.eval z| ≤ zSup s coef := by
      rw [hPceval]
      exact abs_Q_le_zSup hs0 hs8 coef hzR
    have hQgz : |(Qg s (n + 1)).eval z| ≤ 38500 * (((n + 1 : ℕ)) : ℝ) := hQgplate z hzR
    have hP0val : |P0.eval z| = (zScale s / 3072) * |Pc.eval z - (Qg s (n + 1)).eval z| := by
      rw [hP0eval, abs_mul, abs_of_pos hscale_pos]
    have htri : |Pc.eval z - (Qg s (n + 1)).eval z| ≤ |Pc.eval z| + |(Qg s (n + 1)).eval z| :=
      abs_sub _ _
    have hbound : |Pc.eval z| + |(Qg s (n + 1)).eval z| ≤
        zSup s coef + 38500 * (((n + 1 : ℕ)) : ℝ) := by
      linarith [hQc, hQgz]
    have hstep : |P0.eval z| ≤ (zScale s / 3072) *
        (zSup s coef + 38500 * (((n + 1 : ℕ)) : ℝ)) := by
      rw [hP0val]
      exact mul_le_mul_of_nonneg_left (htri.trans hbound) hscale_pos.le
    have hstep2 : |P0.eval z| ≤
        C3 * (1 + dualE s B coef / (epsBE B * gainNorm s)) + C4 * ((n : ℝ) + 1) := by
      refine hstep.trans ?_
      have h1 : (zScale s / 3072) * zSup s coef ≤
          C3 * (1 + dualE s B coef / (epsBE B * gainNorm s)) := by
        rw [hC3]
        have hzle := hzSup_le
        have hnonneg : 0 ≤ dualE s B coef / (epsBE B * gainNorm s) := by
          apply div_nonneg _ hlam_pos.le
          rw [dualE]
          have hq : 0 ≤ quantE s B coef := by
            unfold quantE
            exact mul_nonneg (lambda_nonneg s B) (Finset.sum_nonneg (fun k _ => abs_nonneg _))
          linarith [approxE_nonneg s coef]
        have h2 : zSup s coef ≤ 1 + dualE s B coef / (epsBE B * gainNorm s) := by
          linarith
        exact mul_le_mul_of_nonneg_left h2 hscale_pos.le
      rw [show (zScale s / 3072) * (zSup s coef + 38500 * (((n + 1 : ℕ)) : ℝ)) =
        (zScale s / 3072) * zSup s coef + (zScale s / 3072) * (38500 * (((n + 1 : ℕ)) : ℝ)) by ring]
      rw [show (zScale s / 3072) * (38500 * (((n + 1 : ℕ)) : ℝ)) = C4 * ((n : ℝ) + 1) by
        rw [hC4]
        push_cast
        ring]
      linarith [h1]
    exact hstep2

end CD005Envelope
