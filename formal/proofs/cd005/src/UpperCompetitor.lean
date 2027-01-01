import UpperInterp
set_option linter.all false

noncomputable section

namespace CD005Upper

open CD005Condenser CD005Envelope LCD005_SamplingPhaseTransition
open Real Filter MeasureTheory

/-- Global bound for the model-pole interpolant on `[A,R]`, with the
exponential rate `Iint - Jint`: the band error uses the nodal bound at `1`
and the lower nodal bound at `R`, while the terminal piece `[R-1,R]` uses the
mean-value bound `poleInterp_tail_bound`. -/
lemma poleInterp_global_bound {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR2 : (2 : ℝ) ≤ R) (hM : condenserMass A c = 1)
    (hIJ : Jint A R c ≤ Iint A c) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Icc A R,
      |(poleInterp A c hAc hc1 R n).eval z| ≤
        4 * ((n + 1 : ℕ) : ℝ) *
          Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) := by
  intro η hη
  have hR1 : (1 : ℝ) < R := by linarith
  have hη2 : 0 < η / 2 := by linarith
  have hsup := nodal_sup_bound hAc hc1 hM hR1 hIJ (η / 2) hη2
  have hlow := nodal_R_lower hAc hc1 hM hR1 (η / 2) hη2
  filter_upwards [hsup, hlow] with n hsupn hlown
  intro z hz
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hDpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hDge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    rw [hcast]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hI := glp_sub_c_one hAc hc1
  have hJ := glp_sub_R_one hAc hc1 hR1
  have hIcR : globalLogPotential A c c - globalLogPotential A c R = Iint A c - Jint A R c := by
    linarith
  have hq : 0 < Iint A c - Jint A R c + η := by linarith
  have hEpos : 0 < Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) :=
    Real.exp_pos _
  have hEge1 : (1 : ℝ) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) := by
    have h0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η) :=
      mul_nonneg hDpos.le hq.le
    simpa using (Real.exp_le_exp.mpr h0)
  have hquot_eq :
      Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c + η / 2)) /
        Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c R - η / 2)) =
        Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) := by
    rw [← Real.exp_sub]
    congr 1
    have h1 : ((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c + η / 2) -
        ((n + 1 : ℕ) : ℝ) * (globalLogPotential A c R - η / 2) =
        ((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c - globalLogPotential A c R + η) := by ring
    rw [h1, hIcR]
  have hNRpos : 0 < (Lagrange.nodal (Finset.range n)
      (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R :=
    nodal_eval_R_pos hAc hc1 hR1 n
  have hNRabs : |(Lagrange.nodal (Finset.range n)
      (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R| =
      (Lagrange.nodal (Finset.range n)
      (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R :=
    abs_of_pos hNRpos
  have hratio : |(Lagrange.nodal (Finset.range n)
      (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z| /
      (Lagrange.nodal (Finset.range n)
      (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R ≤
        Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) := by
    have hnum := hsupn z hz
    have hden : Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c R - η / 2)) ≤
        (Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R := by
      rw [← hNRabs]
      simpa [hcast] using hlown
    rw [div_le_iff₀ hNRpos]
    have hEq : Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c + η / 2)) =
        Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) *
          Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c R - η / 2)) := by
      rw [← hquot_eq]
      field_simp [Real.exp_pos _ |>.ne']
    calc |(Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
        ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c + η / 2)) := hnum
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) *
            Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c R - η / 2)) := hEq
      _ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) *
            (Lagrange.nodal (Finset.range n)
            (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R :=
          mul_le_mul_of_nonneg_left hden hEpos.le
  by_cases hzle : z ≤ R - 1
  · have hzR : z ≠ R := by linarith [hzle]
    have hIz := poleInterp_eval_ne hAc hc1 hR1 n hzR
    have hRzpos : 0 < R - z := by linarith [hzle]
    rw [hIz, abs_div, abs_of_pos hRzpos]
    have hqabs : |(Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z /
        (Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R| ≤
        Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) := by
      rw [abs_div, abs_of_pos hNRpos]
      exact hratio
    have hnum_bound : |1 - (Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z /
        (Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R| ≤
        1 + Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) := by
      have htri : |1 - (Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z /
          (Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R| ≤
          |(1 : ℝ)| + |(Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z /
          (Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R| := by
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans (by simp)
      rw [abs_one] at htri
      linarith
    have hfrac_le : |1 - (Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z /
        (Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R| /
        (R - z) ≤
        2 * Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) := by
      have hle1 : (1 : ℝ) ≤ R - z := by linarith [hzle]
      have hnonneg : 0 ≤ |1 - (Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z /
          (Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R| :=
        abs_nonneg _
      have hdiv_le : |1 - (Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z /
          (Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R| /
          (R - z) ≤ |1 - (Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z /
          (Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R| / 1 :=
        div_le_div_of_nonneg_left hnonneg (by norm_num) hle1
      rw [div_one] at hdiv_le
      have h2E : 1 + Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) ≤
          2 * Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) := by linarith
      exact hdiv_le.trans (hnum_bound.trans h2E)
    have hfin : 2 * Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) ≤
        4 * ((n + 1 : ℕ) : ℝ) *
          Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) := by
      have h4D : (2 : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_right h4D hEpos.le
      linarith [show (4 * ((n + 1 : ℕ) : ℝ)) *
          Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) =
        4 * ((n + 1 : ℕ) : ℝ) *
          Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) by ring]
    exact hfrac_le.trans hfin
  · have hzgt : R - 1 < z := lt_of_not_ge hzle
    have htail := poleInterp_tail_bound hAc hc1 hR1 hR2 n ⟨hzgt.le, hz.2⟩
    have hden : (1 : ℝ) ≤ R - 1 := by linarith
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have htail2 : |(poleInterp A c hAc hc1 R n).eval z| ≤ (n : ℝ) := by
      refine htail.trans ?_
      exact div_le_self hnn (by linarith)
    have hnleD : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [hcast]; linarith
    have hDle : ((n + 1 : ℕ) : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) *
        Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) := by
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) := by linarith
      have h2 : 4 * ((n + 1 : ℕ) : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) *
          Real.exp (((n + 1 : ℕ) : ℝ) * (Iint A c - Jint A R c + η)) := by
        have := mul_le_mul_of_nonneg_left hEge1 (by positivity : (0 : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ))
        simpa using this
      linarith
    exact htail2.trans (hnleD.trans hDle)


/-- Polynomial assembly for one fixed condenser branch: the model pole plus
the Taylor remainder gives a degree-`n` polynomial approximation with explicit
band error `ε_n` and sup bound `M_n` on `[A s, R s]`, hence a coefficient
vector whose dual objective is controlled by `Cw * ε_n + epsBE B * gainNorm s *
(2 (n+1) M_n)`. -/
lemma exists_coeff_dualE_poly_bound {s c Mw : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (hA : CD005Envelope.A s < c) (hc1 : c < -1)
    (hR2 : (2 : ℝ) ≤ CD005Envelope.R s)
    (hM : condenserMass (CD005Envelope.A s) c = 1)
    (hIJ : Jint (CD005Envelope.A s) (CD005Envelope.R s) c ≤
      Iint (CD005Envelope.A s) c)
    (hMw : 0 ≤ Mw)
    (hweight : ∀ z ∈ Set.Icc (-1 : ℝ) 1, weightedQ s z ≤ Mw) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, 1 ≤ n → ∀ B : ℕ,
      ∃ (coef : Fin (n + 1) → ℝ),
        dualE s B coef ≤
          Real.sqrt (2 * Mw) * ((3072 / zScale s) *
              Real.exp (((n + 1 : ℕ) : ℝ) *
                (-Jint (CD005Envelope.A s) (CD005Envelope.R s) c + 2 * η)) +
            (308000 / 3 : ℝ) * (yBandMax s / 2) ^ n) +
          epsBE B * gainNorm s *
            (2 * ((n + 1 : ℕ) : ℝ) *
              ((3072 / zScale s) *
                  (4 * ((n + 1 : ℕ) : ℝ) *
                    Real.exp (((n + 1 : ℕ) : ℝ) *
                      (Iint (CD005Envelope.A s) c -
                        Jint (CD005Envelope.A s) (CD005Envelope.R s) c + η))) +
                38500 * (n : ℝ))) := by
  intro η hη
  have hR1 : (1 : ℝ) < CD005Envelope.R s := by linarith
  have hbandN := band_nodal_bound hA hc1 hM η hη
  have hlowN := nodal_R_lower hA hc1 hM hR1 η hη
  have hsupN := poleInterp_global_bound hA hc1 hR2 hM hIJ η hη
  filter_upwards [hbandN, hlowN, hsupN] with n hbn hln hgn
  intro hn1 B
  obtain ⟨hQgdeg, hQgband, hQgplate⟩ := target_transport_poly_two s hs0 hs8 n hn1
  have hzsc : 0 < zScale s := zScale_pos hs0 hs8
  set Cs : ℝ := 3072 / zScale s with hCsdef
  have hCs : 0 < Cs := by rw [hCsdef]; positivity
  have hRgt : (1 : ℝ) < CD005Envelope.R s := by linarith
  have hyb0 : 0 ≤ yBandMax s / 2 := by
    have hpos : 0 < yBandMax s := by
      unfold yBandMax
      have hRpos : 0 < CD005Envelope.R s + 1 := by linarith
      exact mul_pos hzsc hRpos
    positivity
  set Np : Polynomial ℝ := Lagrange.nodal (Finset.range n)
    (fun k => globalQuantile hA hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) with hNpdef
  have hNpos : 0 < Np.eval (CD005Envelope.R s) := by
    rw [hNpdef]
    exact nodal_eval_R_pos hA hc1 hR1 n
  have hNabs : |Np.eval (CD005Envelope.R s)| = Np.eval (CD005Envelope.R s) :=
    abs_of_pos hNpos
  set P : Polynomial ℝ :=
    Polynomial.C Cs *
      poleInterp (CD005Envelope.A s) c hA hc1 (CD005Envelope.R s) n + Qg s n with hPdef
  have hdeg1 : (Polynomial.C Cs *
      poleInterp (CD005Envelope.A s) c hA hc1 (CD005Envelope.R s) n).natDegree ≤ n := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have hCdeg : (Polynomial.C Cs).natDegree = 0 := Polynomial.natDegree_C _
    rw [hCdeg, zero_add]
    exact poleInterp_natDegree_le hA hc1 (R := CD005Envelope.R s) n
  have hdeg2 : (Qg s n).natDegree ≤ n := le_trans hQgdeg (Nat.sub_le n 1)
  have hPdeg : P.natDegree ≤ n := by
    rw [hPdef]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hdeg1 hdeg2)
  have hJ := glp_sub_R_one hA hc1 hR1
  set E : ℝ := Real.exp (((n + 1 : ℕ) : ℝ) *
    (-Jint (CD005Envelope.A s) (CD005Envelope.R s) c + 2 * η)) with hEdef
  have hEpos : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  have hratio : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |Np.eval z| / Np.eval (CD005Envelope.R s) ≤ E := by
    intro z hz
    have hb := hbn z hz
    have hl : Real.exp (((n + 1 : ℕ) : ℝ) *
        (globalLogPotential (CD005Envelope.A s) c (CD005Envelope.R s) - η)) ≤
        Np.eval (CD005Envelope.R s) := by
      rw [← hNabs]
      exact hln
    have hEq : Real.exp (((n + 1 : ℕ) : ℝ) *
        (globalLogPotential (CD005Envelope.A s) c 1 + η)) =
        E * Real.exp (((n + 1 : ℕ) : ℝ) *
          (globalLogPotential (CD005Envelope.A s) c (CD005Envelope.R s) - η)) := by
      rw [hEdef, ← Real.exp_add]
      congr 1
      have hglp : globalLogPotential (CD005Envelope.A s) c 1 =
          globalLogPotential (CD005Envelope.A s) c (CD005Envelope.R s) -
            Jint (CD005Envelope.A s) (CD005Envelope.R s) c := by linarith
      rw [hglp]
      ring
    rw [div_le_iff₀ hNpos]
    calc |Np.eval z|
        ≤ Real.exp (((n + 1 : ℕ) : ℝ) *
            (globalLogPotential (CD005Envelope.A s) c 1 + η)) := hb
      _ = E * Real.exp (((n + 1 : ℕ) : ℝ) *
            (globalLogPotential (CD005Envelope.A s) c (CD005Envelope.R s) - η)) := hEq
      _ ≤ E * Np.eval (CD005Envelope.R s) := by
        exact mul_le_mul_of_nonneg_left hl hEpos.le
  -- band error
  have hband : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |target s z - P.eval z| ≤
        Cs * E + (308000 / 3 : ℝ) * (yBandMax s / 2) ^ n := by
    intro z hz
    have hzR : z ≠ CD005Envelope.R s := by linarith [hz.2]
    have hRzpos : 0 < CD005Envelope.R s - z := by linarith [hz.2, hRgt]
    have hQg := hQgband z hz
    have hIpole0 := poleInterp_eval_ne hA hc1 hR1 n hzR
    have hIpole : (poleInterp (CD005Envelope.A s) c hA hc1 (CD005Envelope.R s) n).eval z =
        (1 - Np.eval z / Np.eval (CD005Envelope.R s)) / (CD005Envelope.R s - z) := by
      simpa [hNpdef] using hIpole0
    have hdiff_id : Cs / (CD005Envelope.R s - z) -
        Cs * (poleInterp (CD005Envelope.A s) c hA hc1 (CD005Envelope.R s) n).eval z =
        Cs * ((Np.eval z / Np.eval (CD005Envelope.R s)) / (CD005Envelope.R s - z)) := by
      rw [hIpole]
      field_simp [hRzpos.ne', hNpos.ne']
      ring
    have hpiece_abs : |Cs * ((Np.eval z / Np.eval (CD005Envelope.R s)) /
        (CD005Envelope.R s - z))| ≤ Cs * E := by
      rw [abs_mul, abs_of_pos hCs]
      apply mul_le_mul_of_nonneg_left _ hCs.le
      rw [abs_div, abs_of_pos hRzpos, abs_div, hNabs]
      have hRzge1 : (1 : ℝ) ≤ CD005Envelope.R s - z := by linarith [hz.2, hR2]
      have hnonneg : 0 ≤ |Np.eval z| / Np.eval (CD005Envelope.R s) := by positivity
      have hdiv := div_le_div_of_nonneg_left hnonneg (by norm_num : (0:ℝ) < 1) hRzge1
      rw [div_one] at hdiv
      exact hdiv.trans (hratio z hz)
    have htri : |target s z - P.eval z| ≤
        |target s z - Cs / (CD005Envelope.R s - z) - (Qg s n).eval z| +
        |Cs / (CD005Envelope.R s - z) -
          Cs * (poleInterp (CD005Envelope.A s) c hA hc1 (CD005Envelope.R s) n).eval z| := by
      have hre : target s z - P.eval z =
          (target s z - Cs / (CD005Envelope.R s - z) - (Qg s n).eval z) +
          (Cs / (CD005Envelope.R s - z) -
            Cs * (poleInterp (CD005Envelope.A s) c hA hc1 (CD005Envelope.R s) n).eval z) := by
        rw [hPdef]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      rw [hre]
      exact abs_add_le _ _
    have hQg' : |target s z - Cs / (CD005Envelope.R s - z) - (Qg s n).eval z| ≤
        (308000 / 3 : ℝ) * (yBandMax s / 2) ^ n := by
      simpa [hCsdef] using hQg
    rw [hdiff_id] at htri
    linarith
  -- sup bound
  have hsup : ∀ z ∈ Set.Icc (CD005Envelope.A s) (CD005Envelope.R s),
      |P.eval z| ≤
        Cs * (4 * ((n + 1 : ℕ) : ℝ) *
          Real.exp (((n + 1 : ℕ) : ℝ) *
            (Iint (CD005Envelope.A s) c -
              Jint (CD005Envelope.A s) (CD005Envelope.R s) c + η))) +
        38500 * (n : ℝ) := by
    intro z hz
    have hg := hgn z hz
    have hq := hQgplate z hz
    have hval : P.eval z =
        Cs * (poleInterp (CD005Envelope.A s) c hA hc1 (CD005Envelope.R s) n).eval z +
        (Qg s n).eval z := by
      rw [hPdef]; simp [Polynomial.eval_add, Polynomial.eval_mul]
    rw [hval]
    have htri := abs_add_le
      (Cs * (poleInterp (CD005Envelope.A s) c hA hc1 (CD005Envelope.R s) n).eval z)
      ((Qg s n).eval z)
    have hmul : |Cs * (poleInterp (CD005Envelope.A s) c hA hc1 (CD005Envelope.R s) n).eval z| =
        Cs * |(poleInterp (CD005Envelope.A s) c hA hc1 (CD005Envelope.R s) n).eval z| := by
      rw [abs_mul, abs_of_pos hCs]
    rw [hmul] at htri
    have h1 := mul_le_mul_of_nonneg_left hg hCs.le
    linarith
  have hε0 : 0 ≤ Cs * E + (308000 / 3 : ℝ) * (yBandMax s / 2) ^ n := by
    have hpow : 0 ≤ (yBandMax s / 2) ^ n := pow_nonneg hyb0 n
    positivity
  have hM0 : 0 ≤ Cs * (4 * ((n + 1 : ℕ) : ℝ) *
      Real.exp (((n + 1 : ℕ) : ℝ) *
        (Iint (CD005Envelope.A s) c -
          Jint (CD005Envelope.A s) (CD005Envelope.R s) c + η))) +
    38500 * (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    positivity
  obtain ⟨coef, hcoef⟩ := exists_Qfun_coeffs hs0 hs8 P hPdeg
  have happ := approxE_le_of_poly hs0 hs8 coef P hcoef hε0 hMw hweight hband
  have hq := quantE_le_of_poly (B := B) hs0 hs8 coef P hcoef hM0 hsup
  refine ⟨coef, ?_⟩
  have hgoal : approxE s coef + quantE s B coef ≤
      Real.sqrt (2 * Mw) * (Cs * E + (308000 / 3 : ℝ) * (yBandMax s / 2) ^ n) +
        epsBE B * gainNorm s *
          (2 * ((n + 1 : ℕ) : ℝ) *
            (Cs * (4 * ((n + 1 : ℕ) : ℝ) *
              Real.exp (((n + 1 : ℕ) : ℝ) *
                (Iint (CD005Envelope.A s) c -
                  Jint (CD005Envelope.A s) (CD005Envelope.R s) c + η))) +
              38500 * (n : ℝ))) := by
    have hq' : quantE s B coef ≤
        epsBE B * gainNorm s *
          (2 * ((n + 1 : ℕ) : ℝ) *
            (Cs * (4 * ((n + 1 : ℕ) : ℝ) *
              Real.exp (((n + 1 : ℕ) : ℝ) *
                (Iint (CD005Envelope.A s) c -
                  Jint (CD005Envelope.A s) (CD005Envelope.R s) c + η))) +
              38500 * (n : ℝ))) := by
      refine hq.trans ?_
      have hlam : 0 ≤ epsBE B * gainNorm s :=
        mul_nonneg (epsBE_nonneg B) (gainNorm_nonneg s)
      apply mul_le_mul_of_nonneg_left _ hlam
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
    linarith
  rw [dualE]
  simpa [hCsdef, hEdef] using hgoal

end CD005Upper
