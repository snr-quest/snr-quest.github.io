import Probe9
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

/-!
# Radius-2 Taylor estimates and the linear plate bound

Using `‖HfunC‖ ≤ 77000` on the whole disk `‖y‖ < 2`, the Taylor coefficients
satisfy `‖hTaylor k‖ ≤ 77000 / 2^k`.  Consequently the truncation `PH N` is
bounded by `O(N)` on `|y| ≤ 2`, so the analytic remainder polynomial `Qg s N`
has a **linear** plate bound `≤ 38500 * N` on `[A s, R s]` (instead of the
previous geometric `(10/7)^N`).  This closes the round-2 numerator plate-bound
obligation in the form `C_s exp(eta N)` for every `eta > 0`.
-/

lemma HfunC_hasSum_taylor_two {y : ℝ} (hy : |y| < 2) :
    HasSum (fun k : ℕ => hTaylor k * (y : ℂ) ^ k) (HfunC (y : ℂ)) := by
  have hy2 : ‖(y : ℂ)‖ < 2 := by simpa [Complex.norm_real] using hy
  have hdiff : DifferentiableOn ℂ HfunC (Metric.ball (0 : ℂ) 2) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (HfunC_analyticAt_two hz).differentiableAt.differentiableWithinAt
  have hmem : (y : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
    rw [Metric.mem_ball, dist_zero_right]; exact hy2
  have h := Complex.hasSum_taylorSeries_on_ball hdiff hmem
  refine h.congr_fun ?_
  intro k
  simp only [smul_eq_mul, hTaylor]
  ring

lemma HfunC_taylor_error_two {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) (N : ℕ) :
    ‖HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ)‖ ≤
      2 * (77000 / (1 - y / 2)) * (y / 2) ^ (N + 1) := by
  have hy2' : |y| < 2 := by rw [abs_of_pos hy0]; linarith
  have hratio0 : (0 : ℝ) ≤ y / 2 := by positivity
  have hreal : y / 2 < 1 := by linarith
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  set M : ℕ := N + 1 with hM
  have hsum := HfunC_hasSum_taylor_two hy2'
  let low : ℂ := ∑ k ∈ Finset.range M, hTaylor k * (y : ℂ) ^ k
  have hsplit : HasSum (fun k : ℕ => hTaylor (k + M) * (y : ℂ) ^ (k + M))
      (HfunC (y : ℂ) - low) := by
    have h' := (hasSum_nat_add_iff' (f := fun k : ℕ => hTaylor k * (y : ℂ) ^ k)
      (g := HfunC (y : ℂ)) M).mpr hsum
    simpa [low] using h'
  have htail_term : ∀ k : ℕ, ‖hTaylor (k + M) * (y : ℂ) ^ (k + M)‖ ≤
      77000 * (y / 2) ^ (k + M) := by
    intro k
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    calc ‖hTaylor (k + M)‖ * y ^ (k + M)
        ≤ (77000 / (2 : ℝ) ^ (k + M)) * y ^ (k + M) :=
          mul_le_mul_of_nonneg_right (hTaylor_norm_le_two (k + M)) (pow_nonneg hy0.le _)
      _ = 77000 * (y / 2) ^ (k + M) := by
          rw [div_pow]
          ring
  have hgeo0 : Summable (fun k : ℕ => (77000 * (y / 2) ^ M) * (y / 2) ^ k) :=
    (summable_geometric_of_lt_one hratio0 hreal).mul_left _
  have hgeo : Summable (fun k : ℕ => 77000 * (y / 2) ^ (k + M)) := by
    convert hgeo0 using 1
    ext k
    rw [pow_add]
    ring
  have hnormsum : Summable (fun k : ℕ => ‖hTaylor (k + M) * (y : ℂ) ^ (k + M)‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) htail_term hgeo
  have htail_norm : ‖HfunC (y : ℂ) - low‖ ≤
      77000 * (y / 2) ^ M / (1 - y / 2) := by
    rw [← hsplit.tsum_eq]
    calc ‖∑' k : ℕ, hTaylor (k + M) * (y : ℂ) ^ (k + M)‖
        ≤ ∑' k : ℕ, ‖hTaylor (k + M) * (y : ℂ) ^ (k + M)‖ :=
            norm_tsum_le_tsum_norm hnormsum
      _ ≤ ∑' k : ℕ, 77000 * (y / 2) ^ (k + M) :=
            hnormsum.tsum_le_tsum htail_term hgeo
      _ = 77000 * (y / 2) ^ M / (1 - y / 2) := by
            have hcongr : (fun k : ℕ => 77000 * (y / 2) ^ (k + M)) =
                fun k : ℕ => (77000 * (y / 2) ^ M) * (y / 2) ^ k := by
              ext k; rw [pow_add]; ring
            rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hratio0 hreal]
            simp only [div_eq_mul_inv]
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
      2 * (77000 * (y / 2) ^ M / (1 - y / 2)) := by
    rw [hsplit_norm]
    calc ‖(HfunC (y : ℂ) - low) + (low - (((PH N).eval y : ℝ) : ℂ))‖
        ≤ ‖HfunC (y : ℂ) - low‖ + ‖low - (((PH N).eval y : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖HfunC (y : ℂ) - low‖ + ‖HfunC (y : ℂ) - low‖ :=
            add_le_add (le_refl ‖HfunC (y : ℂ) - low‖) hlow_sub_norm
      _ = 2 * ‖HfunC (y : ℂ) - low‖ := by ring
      _ ≤ 2 * (77000 * (y / 2) ^ M / (1 - y / 2)) :=
            mul_le_mul_of_nonneg_left htail_norm (by norm_num)
  refine hfinal.trans_eq ?_
  rw [hM]
  ring

lemma PH_eval_bound_two {N : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    |(PH N).eval y| ≤ 77000 * ((N : ℝ) + 1) := by
  rw [PH_eval]
  calc |∑ k ∈ Finset.range (N + 1), (hTaylor k).re * y ^ k|
      ≤ ∑ k ∈ Finset.range (N + 1), |(hTaylor k).re * y ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1), (77000 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_of_nonneg (pow_nonneg hy0 k)]
        have hre : |(hTaylor k).re| ≤ ‖hTaylor k‖ := Complex.abs_re_le_norm _
        have hyk : y ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ hy0 hy2 k
        calc |(hTaylor k).re| * y ^ k
            ≤ ‖hTaylor k‖ * (2 : ℝ) ^ k :=
              mul_le_mul hre hyk (pow_nonneg hy0 k) (norm_nonneg _)
          _ ≤ (77000 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right (hTaylor_norm_le_two k) (pow_nonneg (by norm_num) k)
    _ = ∑ _k ∈ Finset.range (N + 1), (77000 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        field_simp [h2k]
    _ = 77000 * ((N : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma zScale_mul_R_sub_A (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    zScale s * (R s - A s) = 2 := by
  have hzs : zScale s ≠ 0 := zScale_ne_zero hs0 hs8
  unfold A R zOfX
  field_simp [hzs]
  ring

lemma Qg_plate_bound_linear (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (N : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (A s) (R s)) :
    |(Qg s N).eval z| ≤ 38500 * (N : ℝ) := by
  have hzsc : 0 < zScale s := zScale_pos hs0 hs8
  have hu0 : 0 ≤ zScale s * (R s - z) := by
    apply mul_nonneg hzsc.le; linarith [hz.2]
  have hu2 : zScale s * (R s - z) ≤ 2 := by
    calc zScale s * (R s - z)
        ≤ zScale s * (R s - A s) := by
          apply mul_le_mul_of_nonneg_left _ hzsc.le
          linarith [hz.1]
      _ = 2 := zScale_mul_R_sub_A s hs0 hs8
  rw [Qg_eval]
  calc |∑ k ∈ Finset.range N, (hTaylor (k + 1)).re * (zScale s * (R s - z)) ^ k|
      ≤ ∑ k ∈ Finset.range N,
          |(hTaylor (k + 1)).re * (zScale s * (R s - z)) ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (38500 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 k)]
        have hre : |(hTaylor (k + 1)).re| ≤ ‖hTaylor (k + 1)‖ :=
          Complex.abs_re_le_norm _
        have hpowk : (zScale s * (R s - z)) ^ k ≤ (2 : ℝ) ^ k :=
          pow_le_pow_left₀ hu0 hu2 k
        calc |(hTaylor (k + 1)).re| * (zScale s * (R s - z)) ^ k
            ≤ ‖hTaylor (k + 1)‖ * (2 : ℝ) ^ k :=
              mul_le_mul hre hpowk (pow_nonneg hu0 k) (norm_nonneg _)
          _ ≤ (77000 / (2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right (hTaylor_norm_le_two (k + 1))
                (pow_nonneg (by norm_num) k)
          _ = 38500 := by
              have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
              have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
              rw [hpow]
              field_simp [h2k]
              ring
    _ = 38500 * (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

lemma target_transport_band_bound_two (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (N : ℕ) (hN : 1 ≤ N) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    |target s z - (3072 / zScale s) / (R s - z) - (Qg s N).eval z| ≤
      (308000 / 3 : ℝ) * (yBandMax s / 2) ^ N := by
  obtain ⟨hy0, hy_le, hyBM⟩ := y_band_bounds hs0 hs8 hz
  set y : ℝ := zScale s * (R s - z) with hydef
  have hypos : 0 < y := hy0
  have hyhalf : y < 1 / 2 := by linarith
  have hzs : 0 < zScale s := zScale_pos hs0 hs8
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  have hRz : R s - z ≠ 0 := by linarith [hz.2, hR1]
  have hzsne : zScale s ≠ 0 := hzs.ne'
  have hHy : HfunC (y : ℂ) = (((hnum s z * zScale s : ℝ)) : ℂ) := by
    rw [hydef]; exact hnum_eq_HfunC hs0 hs8 hz
  have hPHsub : (PH N).eval y - 3072 =
      y * ∑ k ∈ Finset.range N, (hTaylor (k + 1)).re * y ^ k :=
    PH_sub_const N hN y
  have hQval : (Qg s N).eval z =
      ∑ k ∈ Finset.range N, (hTaylor (k + 1)).re * y ^ k := by
    rw [Qg_eval]
  have hg_eq : target s z - (3072 / zScale s) / (R s - z) - (Qg s N).eval z =
      (((hnum s z * zScale s - (PH N).eval y)) / y) := by
    rw [hQval, target_eq_hnum_div hs0 hs8 hz]
    have hyne : y ≠ 0 := hypos.ne'
    rw [show (∑ k ∈ Finset.range N, (hTaylor (k + 1)).re * y ^ k) =
        ((PH N).eval y - 3072) / y by rw [hPHsub]; field_simp [hyne]]
    rw [hydef]
    field_simp [hRz, hzsne]
    ring
  have hdiffC : HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ) =
      (((hnum s z * zScale s - (PH N).eval y : ℝ)) : ℂ) := by
    rw [hHy]; push_cast; ring
  have herr := HfunC_taylor_error_two hypos hyhalf N
  have habs_eq : |target s z - (3072 / zScale s) / (R s - z) - (Qg s N).eval z| =
      ‖HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ)‖ / y := by
    rw [hg_eq, hdiffC, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hypos]
  have hratio0 : (0 : ℝ) ≤ y / 2 := by positivity
  have hratio1 : y / 2 ≤ yBandMax s / 2 :=
    div_le_div_of_nonneg_right hy_le (by norm_num)
  have hbm0 : (0 : ℝ) ≤ yBandMax s / 2 :=
    div_nonneg (le_trans hypos.le hy_le) (by norm_num)
  have h1half : (0 : ℝ) < 1 - y / 2 := by linarith
  have hden_ge : (3 / 4 : ℝ) ≤ 1 - y / 2 := by linarith
  have hratioN : (y / 2) ^ N ≤ (yBandMax s / 2) ^ N :=
    pow_le_pow_left₀ hratio0 hratio1 N
  calc |target s z - (3072 / zScale s) / (R s - z) - (Qg s N).eval z|
      = ‖HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ)‖ / y := habs_eq
    _ ≤ (2 * (77000 / (1 - y / 2)) * (y / 2) ^ (N + 1)) / y :=
        div_le_div_of_nonneg_right herr hypos.le
    _ = (2 * (77000 / (1 - y / 2))) / 2 * (y / 2) ^ N := by
        have hyne : y ≠ 0 := hypos.ne'
        rw [pow_succ]
        field_simp [hyne]
    _ = (77000 / (1 - y / 2)) * (y / 2) ^ N := by ring
    _ ≤ (77000 / (3 / 4 : ℝ)) * (yBandMax s / 2) ^ N := by
        have hcoef : 77000 / (1 - y / 2) ≤ 77000 / (3 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
        exact mul_le_mul hcoef hratioN (pow_nonneg hratio0 N) (by positivity)
    _ = (308000 / 3 : ℝ) * (yBandMax s / 2) ^ N := by
        norm_num

theorem target_transport_poly_two (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (N : ℕ) (hN : 1 ≤ N) :
    (Qg s N).natDegree ≤ N - 1 ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1,
        |target s z - (3072 / zScale s) / (R s - z) - (Qg s N).eval z| ≤
          (308000 / 3 : ℝ) * (yBandMax s / 2) ^ N) ∧
      (∀ z ∈ Set.Icc (A s) (R s),
        |(Qg s N).eval z| ≤ 38500 * (N : ℝ)) :=
  ⟨Qg_natDegree_le s N hN,
    fun _ hz => target_transport_band_bound_two s hs0 hs8 N hN hz,
    fun _ hz => Qg_plate_bound_linear s hs0 hs8 N hz⟩

lemma yBandMax_lt_third {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    yBandMax s < 1 / 3 := by
  rw [yBandMax_eq hs0 hs8]
  have hcos4 : (2 / 3 : ℝ) < Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]
    have hsq : ((2 / 3 : ℝ)) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hpos1 : (0 : ℝ) ≤ 2 / 3 := by norm_num
    have hpos2 : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
    nlinarith [sq_nonneg ((2 / 3 : ℝ) - Real.sqrt 2 / 2)]
  have hsπ : 0 < π * s := mul_pos Real.pi_pos hs0
  have hsπ8 : π * s < π / 8 := by
    calc π * s < π * (1 / 8) := mul_lt_mul_of_pos_left hs8 Real.pi_pos
      _ = π / 8 := by ring
  have hxpos : 0 ≤ π / 8 + π * s := by linarith [hsπ, Real.pi_pos]
  have hlt0 : π / 8 + π * s < π / 4 := by linarith [hsπ8, Real.pi_pos]
  have hlt : Real.cos (π / 4) < Real.cos (π / 8 + π * s) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (x := π / 8 + π * s) (y := π / 4)
      hxpos (by linarith [Real.pi_pos]) hlt0
  linarith

/-- The numerator `hnum s z` (not the target) has a polynomial approximation
of degree `≤ N` with band error `(R s + 1) * (308000/3) * (yBandMax s / 2)^N`
and linear plate growth `(3072 + 77000 * N) / zScale s`. -/
theorem hnum_poly_approx_two (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ N ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1,
        |hnum s z - Q.eval z| ≤
          (R s + 1) * ((308000 / 3 : ℝ) * (yBandMax s / 2) ^ N)) ∧
      (∀ z ∈ Set.Icc (A s) (R s),
        |Q.eval z| ≤ (3072 + 77000 * (N : ℝ)) / zScale s) := by
  let Q : Polynomial ℝ :=
    Polynomial.C (3072 / zScale s) + (Polynomial.C (R s) - Polynomial.X) * Qg s N
  have hQeval : ∀ z : ℝ, Q.eval z =
      3072 / zScale s + (R s - z) * (Qg s N).eval z := by
    intro z
    simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hQdeg : Q.natDegree ≤ N := by
    have h1 : Q.natDegree ≤
        max (Polynomial.C (3072 / zScale s)).natDegree
          ((Polynomial.C (R s) - Polynomial.X) * Qg s N).natDegree :=
      Polynomial.natDegree_add_le _ _
    have hC : (Polynomial.C (3072 / zScale s)).natDegree = 0 :=
      Polynomial.natDegree_C _
    have h2 : ((Polynomial.C (R s) - Polynomial.X) * Qg s N).natDegree ≤
        (Polynomial.C (R s) - Polynomial.X).natDegree + (Qg s N).natDegree :=
      Polynomial.natDegree_mul_le
    have h3 : (Polynomial.C (R s) - Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [max_le_iff]
      exact ⟨by rw [Polynomial.natDegree_C]; norm_num, by simp⟩
    have h4 : (Qg s N).natDegree ≤ N - 1 := Qg_natDegree_le s N hN
    have h5 : ((Polynomial.C (R s) - Polynomial.X) * Qg s N).natDegree ≤ N := by
      have := h2.trans (add_le_add h3 h4)
      omega
    exact h1.trans (max_le (le_trans (le_of_eq hC) (Nat.zero_le N)) h5)
  refine ⟨Q, hQdeg, ?_, ?_⟩
  · intro z hz
    have hRz : 0 ≤ R s - z := by
      have hR1 := R_gt_one hs0 hs8
      linarith [hz.2]
    have hRb : R s - z ≤ R s + 1 := by linarith [hz.1]
    have hdiff : hnum s z - Q.eval z = (R s - z) *
        (target s z - (3072 / zScale s) / (R s - z) - (Qg s N).eval z) := by
      rw [hQeval]
      -- algebraic identity
      have hRzpos : R s - z ≠ 0 := by
        have hR1 := R_gt_one hs0 hs8
        linarith [hz.2]
      have hzsne : zScale s ≠ 0 := zScale_ne_zero hs0 hs8
      have ht := target_eq_hnum_div hs0 hs8 hz
      calc hnum s z - (3072 / zScale s + (R s - z) * (Qg s N).eval z)
          = (R s - z) * (target s z) - (3072 / zScale s) -
              (R s - z) * (Qg s N).eval z := by
              rw [show hnum s z = (R s - z) * target s z from rfl]; ring
        _ = (R s - z) * (target s z - (3072 / zScale s) / (R s - z) -
              (Qg s N).eval z) := by
              field_simp [hRzpos, hzsne]
    rw [hdiff, abs_mul, abs_of_nonneg hRz]
    have hband := target_transport_band_bound_two s hs0 hs8 N hN hz
    calc (R s - z) * |target s z - (3072 / zScale s) / (R s - z) - (Qg s N).eval z|
        ≤ (R s + 1) * |target s z - (3072 / zScale s) / (R s - z) -
            (Qg s N).eval z| :=
          mul_le_mul_of_nonneg_right hRb (abs_nonneg _)
      _ ≤ (R s + 1) * ((308000 / 3 : ℝ) * (yBandMax s / 2) ^ N) :=
          mul_le_mul_of_nonneg_left hband (by linarith [R_gt_one hs0 hs8])
  · intro z hz
    rw [hQeval]
    have hzs : 0 < zScale s := zScale_pos hs0 hs8
    have hRz0 : 0 ≤ R s - z := by linarith [hz.2]
    have hRzA : R s - z ≤ R s - A s := by linarith [hz.1]
    have hQg := Qg_plate_bound_linear s hs0 hs8 N hz
    have h1 : |3072 / zScale s + (R s - z) * (Qg s N).eval z| ≤
        |3072 / zScale s| + |(R s - z) * (Qg s N).eval z| := abs_add_le _ _
    have h2 : |3072 / zScale s| = 3072 / zScale s := by
      rw [abs_of_pos (by positivity : (0 : ℝ) < 3072 / zScale s)]
    have h3 : |(R s - z) * (Qg s N).eval z| ≤ 77000 * (N : ℝ) / zScale s := by
      rw [abs_mul, abs_of_nonneg hRz0]
      have hmul := mul_le_mul hRzA hQg (abs_nonneg _) (by linarith : (0 : ℝ) ≤ R s - A s)
      calc (R s - z) * |(Qg s N).eval z|
          ≤ (R s - A s) * (38500 * (N : ℝ)) := hmul
        _ = zScale s * (R s - A s) * (38500 * (N : ℝ)) / zScale s := by
            field_simp [hzs.ne']
        _ = 2 * (38500 * (N : ℝ)) / zScale s := by
            rw [zScale_mul_R_sub_A s hs0 hs8]
        _ = 77000 * (N : ℝ) / zScale s := by ring
    calc |3072 / zScale s + (R s - z) * (Qg s N).eval z|
        ≤ 3072 / zScale s + 77000 * (N : ℝ) / zScale s := by
          linarith [h1, h2, h3]
      _ = (3072 + 77000 * (N : ℝ)) / zScale s := by
          field_simp [hzs.ne']

/-- For every `eta > 0` the plate bound is of the allowed exponential form
`C * exp (eta * N)` (with `C` depending on `eta`, uniformly in the plate
endpoint `c < -1`). -/
lemma Qg_plate_bound_exp (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {eta : ℝ} (heta : 0 < eta) (N : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (A s) (R s)) :
    |(Qg s N).eval z| ≤ (38500 / eta) * Real.exp (eta * (N : ℝ)) := by
  have h := Qg_plate_bound_linear s hs0 hs8 N hz
  have hexp : eta * (N : ℝ) ≤ Real.exp (eta * (N : ℝ)) := by
    have h1 := Real.add_one_le_exp (eta * (N : ℝ))
    linarith
  have hN : (N : ℝ) ≤ (1 / eta) * Real.exp (eta * (N : ℝ)) := by
    have : eta * (N : ℝ) ≤ Real.exp (eta * (N : ℝ)) := hexp
    have hdiv : (N : ℝ) ≤ Real.exp (eta * (N : ℝ)) / eta := by
      rw [le_div_iff₀ heta]; linarith
    calc (N : ℝ) ≤ Real.exp (eta * (N : ℝ)) / eta := hdiv
      _ = (1 / eta) * Real.exp (eta * (N : ℝ)) := by ring
  calc |(Qg s N).eval z| ≤ 38500 * (N : ℝ) := h
    _ ≤ 38500 * ((1 / eta) * Real.exp (eta * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hN (by norm_num)
    _ = (38500 / eta) * Real.exp (eta * (N : ℝ)) := by ring

end CD005Envelope
