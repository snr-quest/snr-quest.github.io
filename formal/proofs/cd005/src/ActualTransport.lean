import CoeffRep
import LagrangeLower
import PoleZ
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

/-!
# Actually-target transport interfaces

Two complementary transport statements for the nonconstant numerator
`hnum s z = (R s - z) * target s z`:

1. `exists_coeff_dualE_le_of_numerator_pole`: a polynomial approximation of
   `hnum` on `[-1,1]` and `[A,R]`, multiplied by a polynomial approximation of
   the simple pole `(R-z)^{-1}`, yields a cosine coefficient vector `c` with an
   explicit `dualE` bound.
2. `one_le_actual_plate_certificate`: the finite-`m` two-plate Lagrange
   certificate transfers from the model pole to the actual target once the
   numerator is approximated by a polynomial on both plates and at `R`.
-/

lemma A_lt_neg_one {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 8) : A s < -1 := by
  have hx : 0 < xMid s := (xMid_pos_and_lt_one hs0 hs).1
  have hzs : 0 < zScale s := zScale_pos hs0 hs
  have hzs_lt : zScale s < 1 := by
    unfold zScale
    have hsin1 : Real.sin (π / 8) ≤ π / 8 := Real.sin_le (by positivity)
    have hsin2 : Real.sin (π * s) ≤ 1 := Real.sin_le_one _
    have hsin1_nonneg : 0 ≤ Real.sin (π / 8) :=
      le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    nlinarith [Real.pi_le_four]
  have hratio : 1 < (1 + xMid s) / zScale s := by
    rw [lt_div_iff₀ hzs]
    linarith
  rw [A_eq_scalarA]
  have hneg : -(1 + xMid s) / zScale s = -((1 + xMid s) / zScale s) := by ring
  rw [hneg]
  linarith

lemma target_sub_mul_eq {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8)
    (Q P0 : Polynomial ℝ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    target s z - (Q * P0).eval z =
      (hnum s z - Q.eval z) / (R s - z) +
        Q.eval z * ((R s - z)⁻¹ - P0.eval z) := by
  have hRz : R s - z ≠ 0 := (R_sub_pos hs0 hs hz).ne'
  have ht : target s z = hnum s z / (R s - z) := target_eq_hnum_div hs0 hs hz
  rw [Polynomial.eval_mul, ht]
  field_simp [hRz]
  ring

/-- Product transport: numerator plus pole approximants give a `dualE`
upper bound on the actual cosine band. -/
theorem exists_coeff_dualE_le_of_numerator_pole
    {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {nQ nP n B : ℕ}
    (Q P0 : Polynomial ℝ) (hQdeg : Q.natDegree ≤ nQ)
    (hPdeg : P0.natDegree ≤ nP) (hn : nQ + nP ≤ n)
    {εQ εP HQ HP : ℝ} (hεQ : 0 ≤ εQ) (hεP : 0 ≤ εP)
    (hHQ : 0 ≤ HQ) (hHP : 0 ≤ HP)
    (hQband : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |hnum s z - Q.eval z| ≤ εQ)
    (hQR : ∀ z ∈ Set.Icc (A s) (R s), |Q.eval z| ≤ HQ)
    (hPband : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |(R s - z)⁻¹ - P0.eval z| ≤ εP)
    (hPR : ∀ z ∈ Set.Icc (A s) (R s), |P0.eval z| ≤ HP) :
    ∃ (c : Fin (n + 1) → ℝ) (Cw : ℝ), 0 ≤ Cw ∧
      dualE s B c ≤ Cw * (εQ / (R s - 1) + HQ * εP) +
        epsBE B * gainNorm s * (2 * (n + 1 : ℝ) * (HQ * HP)) := by
  have hReg : 1 < R s := R_gt_one hs0 hs
  have hA_R : A s < R s := by
    have hA := (A_neg_R_pos hs0 hs).1
    linarith
  have hR1pos : 0 < R s - 1 := by linarith
  let ε : ℝ := εQ / (R s - 1) + HQ * εP
  have hε : 0 ≤ ε := add_nonneg (div_nonneg hεQ hR1pos.le) (mul_nonneg hHQ hεP)
  have hdeg : (Q * P0).natDegree ≤ n :=
    (Polynomial.natDegree_mul_le).trans (by omega)
  have hband : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |target s z - (Q * P0).eval z| ≤ ε := by
    intro z hz
    rw [target_sub_mul_eq hs0 hs Q P0 hz]
    have hRz : 0 < R s - z := R_sub_pos hs0 hs hz
    have hRz_ge : R s - 1 ≤ R s - z := by linarith [hz.2]
    have h1 : |(hnum s z - Q.eval z) / (R s - z)| ≤ εQ / (R s - 1) := by
      rw [abs_div, abs_of_pos hRz]
      exact div_le_div₀ (le_trans (abs_nonneg _) (hQband z hz)) (hQband z hz)
        hR1pos hRz_ge
    have hQle : |Q.eval z| ≤ HQ := by
      apply hQR z
      constructor
      · have hAle := A_lt_neg_one hs0 hs
        linarith [hz.1]
      · linarith [hz.2, hReg]
    have h2 : |Q.eval z * ((R s - z)⁻¹ - P0.eval z)| ≤ HQ * εP := by
      rw [abs_mul]
      exact mul_le_mul hQle (hPband z hz) (abs_nonneg _) hHQ
    calc |(hnum s z - Q.eval z) / (R s - z) +
            Q.eval z * ((R s - z)⁻¹ - P0.eval z)|
        ≤ |(hnum s z - Q.eval z) / (R s - z)| +
            |Q.eval z * ((R s - z)⁻¹ - P0.eval z)| := abs_add_le _ _
      _ ≤ εQ / (R s - 1) + HQ * εP := add_le_add h1 h2
  have hsup : ∀ z ∈ Set.Icc (A s) (R s), |(Q * P0).eval z| ≤ HQ * HP := by
    intro z hz
    rw [Polynomial.eval_mul, abs_mul]
    exact mul_le_mul (hQR z hz) (hPR z hz) (abs_nonneg _) hHQ
  obtain ⟨c, Cw, hCw, hdual⟩ :=
    exists_coeff_dualE_le_of_poly hs0 hs (Q * P0) hdeg hε (mul_nonneg hHQ hHP)
      hband hsup
  exact ⟨c, Cw, hCw, hdual⟩

/-- Concrete instantiation of the numerator-pole transport with the explicit
Chebyshev-series pole approximant `poleApproxZ s N`. -/
theorem exists_coeff_dualE_le_of_numerator_chebPole
    {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {nQ N n B : ℕ}
    (Q : Polynomial ℝ) (hQdeg : Q.natDegree ≤ nQ) (hn : nQ + N ≤ n)
    {εQ HQ Mz : ℝ} (hεQ : 0 ≤ εQ) (hHQ : 0 ≤ HQ) (hMz : 1 ≤ Mz)
    (hzM : ∀ z ∈ Set.Icc (A s) (R s), |z| ≤ Mz)
    (hQband : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |hnum s z - Q.eval z| ≤ εQ)
    (hQR : ∀ z ∈ Set.Icc (A s) (R s), |Q.eval z| ≤ HQ) :
    ∃ (c : Fin (n + 1) → ℝ) (Cw : ℝ), 0 ≤ Cw ∧
      dualE s B c ≤ Cw * (εQ / (R s - 1) +
          HQ * ((poleRz (R s)) ^ N * (1 + poleRz (R s)) /
            (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1)))) +
        epsBE B * gainNorm s * (2 * (n + 1 : ℝ) *
          (HQ * ((1 / Real.sqrt ((R s) ^ 2 - 1)) *
            (1 + 2 * ∑ k ∈ Finset.range N,
              (poleRz (R s)) ^ (k + 1) * (4 * Mz) ^ (k + 1))))) := by
  have hρ : 1 < R s := R_gt_one hs0 hs
  have hrpos : 0 ≤ poleRz (R s) := (poleRz_pos hρ).le
  have hsqpos : 0 < Real.sqrt ((R s) ^ 2 - 1) := sqrt_sq_sub_one_pos hρ
  have hR1 : 0 < R s - 1 := by linarith
  let εP : ℝ := (poleRz (R s)) ^ N * (1 + poleRz (R s)) /
      (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1))
  let HP : ℝ := (1 / Real.sqrt ((R s) ^ 2 - 1)) *
      (1 + 2 * ∑ k ∈ Finset.range N,
        (poleRz (R s)) ^ (k + 1) * (4 * Mz) ^ (k + 1))
  have hεP : 0 ≤ εP := by
    dsimp [εP]
    apply div_nonneg
    · exact mul_nonneg (pow_nonneg hrpos N) (by linarith)
    · positivity
  have hHP : 0 ≤ HP := by
    dsimp [HP]
    apply mul_nonneg (by positivity)
    have hsum : 0 ≤ ∑ k ∈ Finset.range N,
        (poleRz (R s)) ^ (k + 1) * (4 * Mz) ^ (k + 1) :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg hrpos _) (by positivity))
    linarith
  obtain ⟨c, Cw, hCw, hdual⟩ :=
    exists_coeff_dualE_le_of_numerator_pole hs0 hs Q (poleApproxZ s N)
      hQdeg (poleApproxZ_natDegree_le s N) hn hεQ hεP hHQ hHP hQband hQR
      (fun z hz => poleApproxZ_band_error hs0 hs N hz)
      (fun z hz => poleApproxZ_sup_bound hs0 hs N (hzM z hz) hMz)
  exact ⟨c, Cw, hCw, hdual⟩

/-- Finite-`m` two-plate Lagrange certificate for the actual target
`hnum s z / (R s - z)`, obtained by approximating `hnum` with a polynomial
`Q` on both plates and bounding `|Q(R s)|` from below. -/
theorem one_le_actual_plate_certificate {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8)
    {c : ℝ} (hAc : A s < c) (hc1 : c < -1)
    {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v)
    (Psel : Fin m → Prop) [DecidablePred Psel]
    (hRight : ∀ i, Psel i → v i ∈ Set.Icc (-1 : ℝ) 1)
    (hLeft : ∀ i, ¬ Psel i → v i ∈ Set.Icc (A s) c)
    {P Q : Polynomial ℝ} (hPdeg : P.natDegree + 1 < m) (hQdeg : Q.natDegree < m)
    {ε M εQ HQ Aprod BR BL hRmin : ℝ}
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hεQ : 0 ≤ εQ) (hHQ : 0 ≤ HQ)
    (hBR : 0 < BR) (hBL : 0 < BL) (hA : 0 ≤ Aprod) (hRminpos : 0 < hRmin)
    (hPband : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |target s z - P.eval z| ≤ ε)
    (hPleft : ∀ z ∈ Set.Icc (A s) c, |P.eval z| ≤ M)
    (hQband : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |hnum s z - Q.eval z| ≤ εQ)
    (hQleft : ∀ z ∈ Set.Icc (A s) c, |Q.eval z| ≤ HQ)
    (hQR : hRmin ≤ |Q.eval (R s)|)
    (hnumprod : ∀ i, |∏ j ∈ Finset.univ.erase i, (R s - v j)| ≤ Aprod)
    (hdenR : ∀ i, Psel i → BR ≤ |∏ j ∈ Finset.univ.erase i, (v i - v j)|)
    (hdenL : ∀ i, ¬ Psel i → BL ≤ |∏ j ∈ Finset.univ.erase i, (v i - v j)|) :
    hRmin ≤ m * (Aprod / BR) * ((R s + 1) * ε + εQ) +
      m * (Aprod / BL) * ((R s - A s) * M + HQ) := by
  have hReg : 1 < R s := R_gt_one hs0 hs
  have hAR : A s < R s := by
    have hA := (A_neg_R_pos hs0 hs).1
    linarith
  have hRne : Q.eval (R s) ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero] at hQR
    linarith
  let Hp : Polynomial ℝ := Q + (Polynomial.X - Polynomial.C (R s)) * P
  have hHpdeg : Hp.degree < m := by
    have hnat : Hp.natDegree < m := by
      have h1 : Hp.natDegree ≤
          max Q.natDegree ((Polynomial.X - Polynomial.C (R s)) * P).natDegree :=
        Polynomial.natDegree_add_le _ _
      have h2 : ((Polynomial.X - Polynomial.C (R s)) * P).natDegree ≤
          (Polynomial.X - Polynomial.C (R s)).natDegree + P.natDegree :=
        Polynomial.natDegree_mul_le
      have h3 : (Polynomial.X - Polynomial.C (R s)).natDegree = 1 := by
        rw [Polynomial.natDegree_X_sub_C]
      omega
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hnat)
  let H : Polynomial ℝ := Polynomial.C ((Q.eval (R s))⁻¹) * Hp
  have hHdeg : H.degree < m := by
    have : H.degree = Hp.degree := by
      dsimp [H]
      rw [Polynomial.degree_C_mul (inv_ne_zero hRne)]
    rwa [this]
  have hR_not_node : ∀ i : Fin m, R s ≠ v i := by
    intro i
    by_cases hPi : Psel i
    · have hmem := hRight i hPi
      linarith [hmem.2, hReg]
    · have hmem := hLeft i hPi
      linarith [hmem.2, hReg]
  have hHR : H.eval (R s) = 1 := by
    dsimp [H, Hp]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    have hsub : (Q + (Polynomial.X - Polynomial.C (R s)) * P).eval (R s) =
        Q.eval (R s) := by
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [hsub]
    exact inv_mul_cancel₀ hRne
  have hright_node : ∀ i, Psel i →
      |H.eval (v i)| ≤ ((R s + 1) * ε + εQ) / hRmin := by
    intro i hPi
    have hvi := hRight i hPi
    have hRvi : 0 < R s - v i := by linarith [hvi.2, hReg]
    have hHpval : Hp.eval (v i) =
        (Q.eval (v i) - hnum s (v i)) +
          (R s - v i) * (target s (v i) - P.eval (v i)) := by
      have ht : target s (v i) = hnum s (v i) / (R s - v i) :=
        target_eq_hnum_div hs0 hs hvi
      dsimp [Hp]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [ht]
      field_simp [hRvi.ne']
      ring
    have hbound : |Hp.eval (v i)| ≤ (R s + 1) * ε + εQ := by
      rw [hHpval]
      have h1 : |(Q.eval (v i) - hnum s (v i))| ≤ εQ := by
        rw [abs_sub_comm]
        exact hQband (v i) hvi
      have h2 : |(R s - v i) * (target s (v i) - P.eval (v i))| ≤
          (R s + 1) * ε := by
        rw [abs_mul, abs_of_pos hRvi]
        have hfac : R s - v i ≤ R s + 1 := by linarith [hvi.1]
        exact mul_le_mul hfac (hPband (v i) hvi) (abs_nonneg _) (by linarith [hReg])
      calc |(Q.eval (v i) - hnum s (v i)) +
              (R s - v i) * (target s (v i) - P.eval (v i))|
          ≤ |Q.eval (v i) - hnum s (v i)| +
              |(R s - v i) * (target s (v i) - P.eval (v i))| := abs_add_le _ _
        _ ≤ εQ + (R s + 1) * ε := add_le_add h1 h2
        _ = (R s + 1) * ε + εQ := by ring
    have hHval : H.eval (v i) = (Q.eval (R s))⁻¹ * Hp.eval (v i) := by
      dsimp [H]; rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hHval, abs_mul, abs_inv]
    have hinvle : |Q.eval (R s)|⁻¹ ≤ hRmin⁻¹ := by
      apply inv_anti₀ hRminpos hQR
    calc |Q.eval (R s)|⁻¹ * |Hp.eval (v i)|
        ≤ hRmin⁻¹ * ((R s + 1) * ε + εQ) :=
          mul_le_mul hinvle hbound (abs_nonneg _) (by positivity)
      _ = ((R s + 1) * ε + εQ) / hRmin := by rw [inv_mul_eq_div]
  have hleft_node : ∀ i, ¬ Psel i →
      |H.eval (v i)| ≤ ((R s - A s) * M + HQ) / hRmin := by
    intro i hni
    have hvi := hLeft i hni
    have hRvi : 0 < R s - v i := by linarith [hvi.2, hc1, hReg]
    have hHpval : Hp.eval (v i) =
        -(R s - v i) * P.eval (v i) + Q.eval (v i) := by
      dsimp [Hp]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    have hbound : |Hp.eval (v i)| ≤ (R s - A s) * M + HQ := by
      rw [hHpval]
      have h1 : |-(R s - v i) * P.eval (v i)| ≤ (R s - A s) * M := by
        rw [abs_mul, abs_neg, abs_of_pos hRvi]
        have hfac : R s - v i ≤ R s - A s := by linarith [hvi.1]
        exact mul_le_mul hfac (hPleft (v i) hvi) (abs_nonneg _) (by linarith)
      have h2 : |Q.eval (v i)| ≤ HQ := hQleft (v i) hvi
      calc |-(R s - v i) * P.eval (v i) + Q.eval (v i)|
          ≤ |-(R s - v i) * P.eval (v i)| + |Q.eval (v i)| := abs_add_le _ _
        _ ≤ (R s - A s) * M + HQ := add_le_add h1 h2
    have hHval : H.eval (v i) = (Q.eval (R s))⁻¹ * Hp.eval (v i) := by
      dsimp [H]; rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hHval, abs_mul, abs_inv]
    have hinvle : |Q.eval (R s)|⁻¹ ≤ hRmin⁻¹ := inv_anti₀ hRminpos hQR
    calc |Q.eval (R s)|⁻¹ * |Hp.eval (v i)|
        ≤ hRmin⁻¹ * ((R s - A s) * M + HQ) :=
          mul_le_mul hinvle hbound (abs_nonneg _) (by positivity)
      _ = ((R s - A s) * M + HQ) / hRmin := by rw [inv_mul_eq_div]
  have hcert := CD005Lagrange.one_le_exponential_plate_certificate
    (m := m) (v := v) hv (H := H) hHdeg (z := R s) hR_not_node hHR Psel
    (ε := ((R s + 1) * ε + εQ) / hRmin)
    (M := ((R s - A s) * M + HQ) / hRmin)
    (A := Aprod) (BR := BR) (BL := BL)
    (div_nonneg (add_nonneg (mul_nonneg (by linarith [hReg]) hε) hεQ) hRminpos.le)
    (div_nonneg (add_nonneg (mul_nonneg (by linarith) hM) hHQ) hRminpos.le)
    hBR hBL hA hright_node hleft_node hnumprod hdenR hdenL
  have hpos : (hRmin : ℝ) * 1 ≤
      hRmin * (m * (Aprod / BR) * (((R s + 1) * ε + εQ) / hRmin) +
        m * (Aprod / BL) * (((R s - A s) * M + HQ) / hRmin)) := by
    nlinarith [hcert]
  have hmul : hRmin * (m * (Aprod / BR) * (((R s + 1) * ε + εQ) / hRmin) +
        m * (Aprod / BL) * (((R s - A s) * M + HQ) / hRmin)) =
      m * (Aprod / BR) * ((R s + 1) * ε + εQ) +
        m * (Aprod / BL) * ((R s - A s) * M + HQ) := by
    field_simp [hRminpos.ne']
  simpa [mul_one, hmul] using hpos

/-- Plate bounds for the polynomial `H_p = Q + (X - R) P`, the residual of the
actual target after multiplying by `R - z`.  These are exactly the boundary
inputs of the continuum two-constant line inequality. -/
lemma actual_poly_plate_bounds {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8)
    {c : ℝ} (hc1 : c < -1) (P Q : Polynomial ℝ)
    {ε M εQ HQ : ℝ} (_hε : 0 ≤ ε) (_hM : 0 ≤ M) (_hεQ : 0 ≤ εQ) (_hHQ : 0 ≤ HQ)
    (hPband : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |target s z - P.eval z| ≤ ε)
    (hPleft : ∀ z ∈ Set.Icc (A s) c, |P.eval z| ≤ M)
    (hQband : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |hnum s z - Q.eval z| ≤ εQ)
    (hQleft : ∀ z ∈ Set.Icc (A s) c, |Q.eval z| ≤ HQ) :
    let Hp : Polynomial ℝ := Q + (Polynomial.X - Polynomial.C (R s)) * P
    (∀ z ∈ Set.Icc (-1 : ℝ) 1, |Hp.eval z| ≤ (R s + 1) * ε + εQ) ∧
      (∀ z ∈ Set.Icc (A s) c, |Hp.eval z| ≤ (R s - A s) * M + HQ) ∧
      Hp.eval (R s) = Q.eval (R s) ∧
      Hp.natDegree ≤ max Q.natDegree (P.natDegree + 1) := by
  intro Hp
  have hReg : 1 < R s := R_gt_one hs0 hs
  have hAR : A s < R s := by
    have hA := (A_neg_R_pos hs0 hs).1
    linarith
  constructor
  · intro z hz
    have hRz : 0 < R s - z := R_sub_pos hs0 hs hz
    have hval : Hp.eval z =
        (Q.eval z - hnum s z) + (R s - z) * (target s z - P.eval z) := by
      have ht : target s z = hnum s z / (R s - z) := target_eq_hnum_div hs0 hs hz
      dsimp [Hp]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [ht]
      field_simp [hRz.ne']
      ring
    rw [hval]
    have h1 : |Q.eval z - hnum s z| ≤ εQ := by
      rw [abs_sub_comm]
      exact hQband z hz
    have h2 : |(R s - z) * (target s z - P.eval z)| ≤ (R s + 1) * ε := by
      rw [abs_mul, abs_of_pos hRz]
      have hfac : R s - z ≤ R s + 1 := by linarith [hz.1]
      exact mul_le_mul hfac (hPband z hz) (abs_nonneg _) (by linarith [hReg])
    calc |(Q.eval z - hnum s z) + (R s - z) * (target s z - P.eval z)|
        ≤ |Q.eval z - hnum s z| + |(R s - z) * (target s z - P.eval z)| :=
          abs_add_le _ _
      _ ≤ εQ + (R s + 1) * ε := add_le_add h1 h2
      _ = (R s + 1) * ε + εQ := by ring
  constructor
  · intro z hz
    have hRz : 0 < R s - z := by
      have hzc : z ≤ c := hz.2
      linarith
    have hval : Hp.eval z = -(R s - z) * P.eval z + Q.eval z := by
      dsimp [Hp]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [hval]
    have h1 : |-(R s - z) * P.eval z| ≤ (R s - A s) * M := by
      rw [abs_mul, abs_neg, abs_of_pos hRz]
      have hfac : R s - z ≤ R s - A s := by linarith [hz.1]
      exact mul_le_mul hfac (hPleft z hz) (abs_nonneg _) (by linarith)
    have h2 : |Q.eval z| ≤ HQ := hQleft z hz
    calc |-(R s - z) * P.eval z + Q.eval z|
        ≤ |-(R s - z) * P.eval z| + |Q.eval z| := abs_add_le _ _
      _ ≤ (R s - A s) * M + HQ := add_le_add h1 h2
  constructor
  · dsimp [Hp]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  · dsimp [Hp]
    have h1 : Hp.natDegree ≤
        max Q.natDegree ((Polynomial.X - Polynomial.C (R s)) * P).natDegree :=
      Polynomial.natDegree_add_le _ _
    have h2 : ((Polynomial.X - Polynomial.C (R s)) * P).natDegree ≤
        (Polynomial.X - Polynomial.C (R s)).natDegree + P.natDegree :=
      Polynomial.natDegree_mul_le
    have h3 : (Polynomial.X - Polynomial.C (R s)).natDegree = 1 := by
      rw [Polynomial.natDegree_X_sub_C]
    have hfac2 : ((Polynomial.X - Polynomial.C (R s)) * P).natDegree ≤
        P.natDegree + 1 := by
      calc ((Polynomial.X - Polynomial.C (R s)) * P).natDegree
          ≤ (Polynomial.X - Polynomial.C (R s)).natDegree + P.natDegree := h2
        _ = P.natDegree + 1 := by rw [h3]; omega
    exact h1.trans (max_le (le_max_left _ _) (hfac2.trans (le_max_right _ _)))

#print axioms CD005Envelope.exists_coeff_dualE_le_of_numerator_pole
#print axioms CD005Envelope.one_le_actual_plate_certificate
#print axioms CD005Envelope.actual_poly_plate_bounds
#print axioms CD005Envelope.exists_coeff_dualE_le_of_numerator_chebPole
