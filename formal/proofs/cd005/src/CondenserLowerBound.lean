import LagrangeLower
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

open CD005Lagrange

/-- Explicit nodal-product lower bound for constrained approximation of the
simple pole `1/(R-x)` on `[-1,1]` by polynomials `P` of degree `< m - 1`.
On the right plate, `P` has uniform error `ε`; on the left plate `[A,c]`,
`P` is bounded by `M`.  The nodal-product hypotheses are the exact finite-`m`
input supplied by the quantile/equilibrium construction. -/
theorem one_le_pole_plate_certificate {m : ℕ} {A c R : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R)
    {v : Fin m → ℝ} (hv : Function.Injective v)
    (Psel : Fin m → Prop) [DecidablePred Psel]
    (hRight : ∀ i, Psel i → v i ∈ Set.Icc (-1 : ℝ) 1)
    (hLeft : ∀ i, ¬ Psel i → v i ∈ Set.Icc A c)
    {P : Polynomial ℝ} (hdeg : P.natDegree + 1 < m)
    {ε M Aprod BR BL : ℝ}
    (hε0 : 0 ≤ ε) (hM0 : 0 ≤ M) (hBR : 0 < BR) (hBL : 0 < BL)
    (hA : 0 ≤ Aprod)
    (hPerr : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(R - x)⁻¹ - P.eval x| ≤ ε)
    (hPbound : ∀ x ∈ Set.Icc A c, |P.eval x| ≤ M)
    (hnum : ∀ i, |∏ j ∈ Finset.univ.erase i, (R - v j)| ≤ Aprod)
    (hdenR : ∀ i, Psel i →
      BR ≤ |∏ j ∈ Finset.univ.erase i, (v i - v j)|)
    (hdenL : ∀ i, ¬ Psel i →
      BL ≤ |∏ j ∈ Finset.univ.erase i, (v i - v j)|) :
    1 ≤ m * (Aprod / BR) * ((R + 1) * ε) +
      m * (Aprod / BL) * (1 + (R - A) * M) := by
  let H : Polynomial ℝ := 1 + (Polynomial.X - Polynomial.C R) * P
  have hHdeg : H.degree < m := by
    have hnat : H.natDegree < m := by
      have hsub : H.natDegree ≤
          max (1 : ℕ) (((Polynomial.X - Polynomial.C R) * P).natDegree) := by
        dsimp [H]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (by simp) le_rfl)
      have hmul : ((Polynomial.X - Polynomial.C R) * P).natDegree ≤
          (Polynomial.X - Polynomial.C R).natDegree + P.natDegree :=
        Polynomial.natDegree_mul_le
      have hlin : (Polynomial.X - Polynomial.C R).natDegree = 1 := by
        rw [Polynomial.natDegree_X_sub_C]
      omega
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hnat)
  have hz : ∀ i : Fin m, R ≠ v i := by
    intro i
    by_cases hPi : Psel i
    · have hmem := hRight i hPi
      have hle : v i ≤ 1 := hmem.2
      linarith
    · have hmem := hLeft i hPi
      have hle : v i ≤ c := hmem.2
      linarith
  have hHR : H.eval R = 1 := by
    dsimp [H]
    simp
  have hright_bound : ∀ i, Psel i → |H.eval (v i)| ≤ (R + 1) * ε := by
    intro i hPi
    have hmem := hRight i hPi
    have hx1 : -1 ≤ v i := hmem.1
    have hx2 : v i ≤ 1 := hmem.2
    have hRsub : 0 < R - v i := by linarith
    have heval : H.eval (v i) = (R - v i) * ((R - v i)⁻¹ - P.eval (v i)) := by
      dsimp [H]
      have hne : R - v i ≠ 0 := ne_of_gt hRsub
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hne]
      ring
    rw [heval, abs_mul, abs_of_pos hRsub]
    have hfac : R - v i ≤ R + 1 := by linarith
    have hperr := hPerr (v i) ⟨hx1, hx2⟩
    nlinarith [mul_le_mul_of_nonneg_left hperr hRsub.le]
  have hleft_bound : ∀ i, ¬ Psel i → |H.eval (v i)| ≤ 1 + (R - A) * M := by
    intro i hni
    have hmem := hLeft i hni
    have hxA : A ≤ v i := hmem.1
    have hxc : v i ≤ c := hmem.2
    have hRsub : 0 < R - v i := by linarith
    have hfac : R - v i ≤ R - A := by linarith
    have hpbound := hPbound (v i) hmem
    have heval : H.eval (v i) = 1 - (R - v i) * P.eval (v i) := by
      dsimp [H]
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [heval]
    have htri : |1 - (R - v i) * P.eval (v i)| ≤
        1 + |R - v i| * |P.eval (v i)| := by
      calc
        |1 - (R - v i) * P.eval (v i)|
            ≤ |1| + |(R - v i) * P.eval (v i)| := by
              simpa using abs_sub 1 ((R - v i) * P.eval (v i))
        _ = 1 + |R - v i| * |P.eval (v i)| := by
              rw [abs_one, abs_mul]
    have hprod : |R - v i| * |P.eval (v i)| ≤ (R - A) * M := by
      rw [abs_of_pos hRsub]
      exact mul_le_mul hfac hpbound (abs_nonneg _) (by linarith)
    linarith
  have hε0' : 0 ≤ (R + 1) * ε := by positivity
  have hM0' : 0 ≤ 1 + (R - A) * M := by
    have hRA : 0 < R - A := by linarith
    nlinarith
  exact one_le_exponential_plate_certificate hv hHdeg hz hHR Psel
    hε0' hM0' hBR hBL hA hright_bound hleft_bound hnum hdenR hdenL

end CD005Condenser

#print axioms CD005Condenser.one_le_pole_plate_certificate
