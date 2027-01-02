import Probe5
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

def hTaylor (k : ℕ) : ℂ := ((Nat.factorial k : ℂ)⁻¹) * iteratedDeriv k HfunC 0

lemma hTaylor_norm_le (k : ℕ) : ‖hTaylor k‖ ≤ 77000 / (7 / 5 : ℝ) ^ k := by
  unfold hTaylor
  rw [norm_mul, norm_inv]
  have hfac : ‖(Nat.factorial k : ℂ)‖ = (Nat.factorial k : ℝ) := by simp
  rw [hfac]
  have hlc := cauchy_iteratedDeriv_bound k
  calc (Nat.factorial k : ℝ)⁻¹ * ‖iteratedDeriv k HfunC 0‖
      ≤ (Nat.factorial k : ℝ)⁻¹ * ((Nat.factorial k : ℝ) * 77000 / (7 / 5 : ℝ) ^ k) := by
        apply mul_le_mul_of_nonneg_left hlc (by positivity)
    _ = 77000 / (7 / 5 : ℝ) ^ k := by
        have hpos : (Nat.factorial k : ℝ) ≠ 0 := by positivity
        field_simp [hpos]

def PH (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C ((hTaylor k).re) * Polynomial.X ^ k

lemma PH_eval (N : ℕ) (y : ℝ) :
    (PH N).eval y = ∑ k ∈ Finset.range (N + 1), (hTaylor k).re * y ^ k := by
  unfold PH
  change (Polynomial.evalRingHom y) (∑ k ∈ Finset.range (N + 1),
    Polynomial.C ((hTaylor k).re) * Polynomial.X ^ k) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Polynomial.eval_mul, Polynomial.eval_pow]

lemma PH_natDegree_le (N : ℕ) : (PH N).natDegree ≤ N := by
  unfold PH
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  have hk' : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hk'

lemma HfunC_hasSum_taylor {y : ℝ} (hy : |y| < 7 / 5) :
    HasSum (fun k : ℕ => hTaylor k * (y : ℂ) ^ k) (HfunC (y : ℂ)) := by
  have hy7 : ‖(y : ℂ)‖ < 7 / 5 := by simpa [Complex.norm_real] using hy
  have hdiff : DifferentiableOn ℂ HfunC (Metric.ball (0 : ℂ) (7 / 5 : ℝ)) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (HfunC_analyticAt (le_of_lt hz)).differentiableAt.differentiableWithinAt
  have hmem : (y : ℂ) ∈ Metric.ball (0 : ℂ) (7 / 5 : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right]; exact hy7
  have h := Complex.hasSum_taylorSeries_on_ball hdiff hmem
  refine h.congr_fun ?_
  intro k
  simp only [smul_eq_mul, hTaylor]
  ring

lemma complex_term_im (z : ℂ) (t : ℝ) :
    z * (t : ℂ) - (((z.re * t : ℝ)) : ℂ) = Complex.I * (((z.im * t : ℝ)) : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

lemma HfunC_taylor_error {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) (N : ℕ) :
    ‖HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ)‖ ≤
      2 * (77000 / (1 - y / (7 / 5 : ℝ))) * (y / (7 / 5 : ℝ)) ^ (N + 1) := by
  have hy7 : |y| < 7 / 5 := by rw [abs_of_pos hy0]; linarith
  have hratio0 : (0 : ℝ) ≤ y / (7 / 5 : ℝ) := by positivity
  have hreal : y / (7 / 5 : ℝ) < 1 := by
    have h57 : y / (7 / 5 : ℝ) = y * 5 / 7 := by field_simp
    rw [h57]; nlinarith
  have hρne : (7 / 5 : ℝ) ≠ 0 := by norm_num
  set M : ℕ := N + 1 with hM
  have hsum := HfunC_hasSum_taylor hy7
  let low : ℂ := ∑ k ∈ Finset.range M, hTaylor k * (y : ℂ) ^ k
  have hsplit : HasSum (fun k : ℕ => hTaylor (k + M) * (y : ℂ) ^ (k + M))
      (HfunC (y : ℂ) - low) := by
    have h' := (hasSum_nat_add_iff' (f := fun k : ℕ => hTaylor k * (y : ℂ) ^ k)
      (g := HfunC (y : ℂ)) M).mpr hsum
    simpa [low] using h'
  -- tail norm bound
  have htail_term : ∀ k : ℕ, ‖hTaylor (k + M) * (y : ℂ) ^ (k + M)‖ ≤
      77000 * (y / (7 / 5 : ℝ)) ^ (k + M) := by
    intro k
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    calc ‖hTaylor (k + M)‖ * y ^ (k + M)
        ≤ (77000 / (7 / 5 : ℝ) ^ (k + M)) * y ^ (k + M) :=
          mul_le_mul_of_nonneg_right (hTaylor_norm_le (k + M)) (pow_nonneg hy0.le _)
      _ = 77000 * (y / (7 / 5 : ℝ)) ^ (k + M) := by
          simp only [div_eq_mul_inv, mul_pow, inv_pow]
          ring
  have hgeo0 : Summable (fun k : ℕ => (77000 * (y / (7 / 5 : ℝ)) ^ M) *
      (y / (7 / 5 : ℝ)) ^ k) :=
    (summable_geometric_of_lt_one hratio0 hreal).mul_left _
  have hgeo : Summable (fun k : ℕ => 77000 * (y / (7 / 5 : ℝ)) ^ (k + M)) := by
    convert hgeo0 using 1
    ext k
    rw [pow_add]
    ring
  have hnormsum : Summable (fun k : ℕ => ‖hTaylor (k + M) * (y : ℂ) ^ (k + M)‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) htail_term hgeo
  have htail_norm : ‖HfunC (y : ℂ) - low‖ ≤
      77000 * (y / (7 / 5 : ℝ)) ^ M / (1 - y / (7 / 5 : ℝ)) := by
    rw [← hsplit.tsum_eq]
    calc ‖∑' k : ℕ, hTaylor (k + M) * (y : ℂ) ^ (k + M)‖
        ≤ ∑' k : ℕ, ‖hTaylor (k + M) * (y : ℂ) ^ (k + M)‖ :=
            norm_tsum_le_tsum_norm hnormsum
      _ ≤ ∑' k : ℕ, 77000 * (y / (7 / 5 : ℝ)) ^ (k + M) :=
            hnormsum.tsum_le_tsum htail_term hgeo
      _ = 77000 * (y / (7 / 5 : ℝ)) ^ M / (1 - y / (7 / 5 : ℝ)) := by
            have hcongr : (fun k : ℕ => 77000 * (y / (7 / 5 : ℝ)) ^ (k + M)) =
                fun k : ℕ => (77000 * (y / (7 / 5 : ℝ)) ^ M) *
                  (y / (7 / 5 : ℝ)) ^ k := by
              ext k; rw [pow_add]; ring
            rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hratio0 hreal]
            simp only [div_eq_mul_inv]
  -- pure imaginary difference low - P
  set Pval : ℝ := ∑ k ∈ Finset.range M, (hTaylor k).re * y ^ k with hPval
  have hP_eq : (PH N).eval y = Pval := by
    rw [PH_eval, hPval, hM]
  have hlow_sub : low - ((Pval : ℝ) : ℂ) =
      Complex.I * (((∑ k ∈ Finset.range M, (hTaylor k).im * y ^ k : ℝ)) : ℂ) := by
    have hterm : ∀ k : ℕ, hTaylor k * (y : ℂ) ^ k - ((((hTaylor k).re * y ^ k : ℝ)) : ℂ) =
        Complex.I * ((((hTaylor k).im * y ^ k : ℝ)) : ℂ) := by
      intro k
      have hyk : (y : ℂ) ^ k = ((y ^ k : ℝ) : ℂ) := by push_cast; ring
      rw [hyk]
      exact complex_term_im (hTaylor k) (y ^ k)
    calc low - ((Pval : ℝ) : ℂ)
        = (∑ k ∈ Finset.range M, hTaylor k * (y : ℂ) ^ k) -
            (∑ k ∈ Finset.range M, (((hTaylor k).re * y ^ k : ℝ) : ℂ)) := by
            unfold low
            congr 1
            rw [hPval, Complex.ofReal_sum]
      _ = ∑ k ∈ Finset.range M,
            (hTaylor k * (y : ℂ) ^ k - ((((hTaylor k).re * y ^ k : ℝ)) : ℂ)) :=
            (Finset.sum_sub_distrib ..).symm
      _ = ∑ k ∈ Finset.range M,
            Complex.I * ((((hTaylor k).im * y ^ k : ℝ)) : ℂ) :=
            Finset.sum_congr rfl (fun k _ => hterm k)
      _ = Complex.I * (((∑ k ∈ Finset.range M, (hTaylor k).im * y ^ k : ℝ)) : ℂ) := by
            rw [Complex.ofReal_sum, Finset.mul_sum]
  have hHreal : HfunC (y : ℂ) = (((y / q (Real.arccos (1 - y)) : ℝ)) : ℂ) := by
    unfold HfunC
    simpa [Complex.ofReal_div] using Ffun_arccos hy0 hy2
  have himH : Complex.im (HfunC (y : ℂ)) = 0 := by rw [hHreal]; simp
  have him_low : Complex.im low = ∑ k ∈ Finset.range M, (hTaylor k).im * y ^ k := by
    unfold low
    rw [Complex.im_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Complex.mul_im]
    have hyk : (y : ℂ) ^ k = ((y ^ k : ℝ) : ℂ) := by push_cast; ring
    rw [hyk, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  have hT_eq : (∑ k ∈ Finset.range M, (hTaylor k).im * y ^ k) =
      - Complex.im (HfunC (y : ℂ) - low) := by
    rw [Complex.sub_im, himH, him_low]
    ring
  have hlow_sub_norm : ‖low - (((PH N).eval y : ℝ) : ℂ)‖ ≤ ‖HfunC (y : ℂ) - low‖ := by
    rw [hP_eq, hlow_sub]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hT_eq, abs_neg]
    exact Complex.abs_im_le_norm _
  have hsplit_norm : HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ) =
      (HfunC (y : ℂ) - low) + (low - (((PH N).eval y : ℝ) : ℂ)) := by ring
  have hfinal : ‖HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ)‖ ≤
      2 * (77000 * (y / (7 / 5 : ℝ)) ^ M / (1 - y / (7 / 5 : ℝ))) := by
    rw [hsplit_norm]
    calc ‖(HfunC (y : ℂ) - low) + (low - (((PH N).eval y : ℝ) : ℂ))‖
        ≤ ‖HfunC (y : ℂ) - low‖ + ‖low - (((PH N).eval y : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖HfunC (y : ℂ) - low‖ + ‖HfunC (y : ℂ) - low‖ :=
            add_le_add (le_refl ‖HfunC (y : ℂ) - low‖) hlow_sub_norm
      _ = 2 * ‖HfunC (y : ℂ) - low‖ := by ring
      _ ≤ 2 * (77000 * (y / (7 / 5 : ℝ)) ^ M / (1 - y / (7 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_left htail_norm (by norm_num)
  refine hfinal.trans_eq ?_
  rw [hM]
  ring

end CD005Envelope
