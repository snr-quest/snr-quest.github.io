import Probe7
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

lemma aReal_zero : aReal 0 = 1 / 2 := by
  unfold aReal
  rw [tsum_eq_single 0]
  · unfold aR; norm_num [Nat.factorial]
  · intro k hk; simp [hk]

lemma gfun_zero : gfun (0 : ℂ) = 0 := by
  rw [gfun_apply (by norm_num : ‖(0 : ℂ)‖ < 2)]
  rw [tsum_eq_single 0]
  · simp [gC, gCoef]
  · intro n hn; simp [gC, gCoef, hn]

lemma hTaylor_zero : hTaylor 0 = ((3072 : ℝ) : ℂ) := by
  unfold hTaylor
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
  unfold HfunC
  rw [gfun_zero]
  unfold Ffun
  have hA : Afun 0 = ((1 / 2 : ℝ) : ℂ) := by
    have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := by norm_num
    rw [h0, Afun_ofReal, aReal_zero]
  have hQ : QserC 0 = ((1 / 6144 : ℝ) : ℂ) := by
    have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := by norm_num
    rw [h0, QserC_ofReal, Qser_zero]
  rw [hA, hQ]
  norm_num

lemma PH_sub_const (N : ℕ) (_hN : 1 ≤ N) (y : ℝ) :
    (PH N).eval y - 3072 = y * ∑ k ∈ Finset.range N, (hTaylor (k + 1)).re * y ^ k := by
  rw [PH_eval]
  rw [Finset.sum_range_succ' (f := fun k : ℕ => (hTaylor k).re * y ^ k)]
  have h0 : (hTaylor 0).re * y ^ 0 = 3072 := by
    have hz := hTaylor_zero
    have hre : (hTaylor 0).re = 3072 := by rw [hz]; simp
    rw [hre]; ring
  rw [h0, add_sub_cancel_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

def Qg (s : ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range N, Polynomial.C ((hTaylor (k + 1)).re) * (affinePoly s) ^ k

lemma Qg_eval (s : ℝ) (N : ℕ) (z : ℝ) :
    (Qg s N).eval z = ∑ k ∈ Finset.range N,
      (hTaylor (k + 1)).re * (zScale s * (R s - z)) ^ k := by
  unfold Qg
  change (Polynomial.evalRingHom z) (∑ k ∈ Finset.range N,
    Polynomial.C ((hTaylor (k + 1)).re) * (affinePoly s) ^ k) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Polynomial.eval_mul, Polynomial.eval_pow, affinePoly_eval]

lemma Qg_natDegree_le (s : ℝ) (N : ℕ) (hN : 1 ≤ N) : (Qg s N).natDegree ≤ N - 1 := by
  unfold Qg
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  have hk' : k < N := Finset.mem_range.mp hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_pow_le (p := affinePoly s) (n := k)).trans ?_
  have haff := affinePoly_natDegree_le s
  have : k * (affinePoly s).natDegree ≤ k * 1 :=
    mul_le_mul_of_nonneg_left haff (Nat.zero_le k)
  have hk2 : k * 1 = k := by ring
  rw [hk2] at this
  have hk3 : k ≤ N - 1 := by omega
  exact this.trans hk3

lemma target_eq_pole_add_analytic {s z : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    target s z = (3072 / zScale s) / (R s - z) +
      ((zScale s * (R s - z) * 0) + 1) * 0 +
      (((hnum s z * zScale s - 3072) / (zScale s * (R s - z)))) := by
  have hRz : R s - z ≠ 0 := by
    have hR1 := R_gt_one hs0 hs8
    linarith [hz.2]
  have hzs : zScale s ≠ 0 := zScale_ne_zero hs0 hs8
  rw [target_eq_hnum_div hs0 hs8 hz]
  field_simp [hRz, hzs]
  ring

end CD005Envelope

namespace CD005Envelope

lemma Qg_plate_bound (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (N : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (A s) (R s)) :
    |(Qg s N).eval z| ≤ (77000 / (7 / 5 : ℝ)) *
      ∑ k ∈ Finset.range N, ((zScale s * (R s - z)) / (7 / 5 : ℝ)) ^ k := by
  have hzsc : 0 < zScale s := zScale_pos hs0 hs8
  have hy0 : 0 ≤ zScale s * (R s - z) := by
    apply mul_nonneg hzsc.le; linarith [hz.2]
  rw [Qg_eval]
  calc |∑ k ∈ Finset.range N, (hTaylor (k + 1)).re * (zScale s * (R s - z)) ^ k|
      ≤ ∑ k ∈ Finset.range N, |(hTaylor (k + 1)).re * (zScale s * (R s - z)) ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, ‖hTaylor (k + 1)‖ * (zScale s * (R s - z)) ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_of_nonneg (pow_nonneg hy0 _)]
        exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg hy0 _)
    _ ≤ ∑ k ∈ Finset.range N, (77000 / (7 / 5 : ℝ) ^ (k + 1)) *
          (zScale s * (R s - z)) ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_right (hTaylor_norm_le (k + 1)) (pow_nonneg hy0 _)
    _ = (77000 / (7 / 5 : ℝ)) *
          ∑ k ∈ Finset.range N, ((zScale s * (R s - z)) / (7 / 5 : ℝ)) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [pow_succ]
        simp only [div_eq_mul_inv, mul_pow, inv_pow]
        ring

lemma target_transport_band_bound (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (N : ℕ) (hN : 1 ≤ N) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    |target s z - (3072 / zScale s) / (R s - z) - (Qg s N).eval z| ≤
      (2 * 77000 / (7 / 5 : ℝ)) / (1 - yBandMax s / (7 / 5 : ℝ)) *
        (yBandMax s / (7 / 5 : ℝ)) ^ N := by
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
    have hPHsub' : (PH N).eval y - 3072 = y *
        ∑ k ∈ Finset.range N, (hTaylor (k + 1)).re * y ^ k := hPHsub
    have hyne : y ≠ 0 := hypos.ne'
    rw [show (∑ k ∈ Finset.range N, (hTaylor (k + 1)).re * y ^ k) =
        ((PH N).eval y - 3072) / y by rw [hPHsub']; field_simp [hyne]]
    rw [hydef]
    field_simp [hRz, hzsne]
    ring
  have hdiffC : HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ) =
      (((hnum s z * zScale s - (PH N).eval y : ℝ)) : ℂ) := by
    rw [hHy]; push_cast; ring
  have herr := HfunC_taylor_error hypos hyhalf N
  have habs_eq : |target s z - (3072 / zScale s) / (R s - z) - (Qg s N).eval z| =
      ‖HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ)‖ / y := by
    rw [hg_eq, hdiffC, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hypos]
  have hratio0 : (0 : ℝ) ≤ y / (7 / 5 : ℝ) := by positivity
  have hratio1 : y / (7 / 5 : ℝ) ≤ yBandMax s / (7 / 5 : ℝ) :=
    div_le_div_of_nonneg_right hy_le (by norm_num)
  have hbm0 : (0 : ℝ) ≤ yBandMax s / (7 / 5 : ℝ) :=
    div_nonneg (le_trans hypos.le hy_le) (by norm_num)
  have hbm1 : yBandMax s / (7 / 5 : ℝ) < 1 := by
    have h1 : yBandMax s / (7 / 5 : ℝ) < (1 / 2) / (7 / 5 : ℝ) :=
      div_lt_div_of_pos_right hyBM (by norm_num)
    have h2 : (1 / 2 : ℝ) / (7 / 5 : ℝ) < 1 := by norm_num
    linarith
  have h1hr : (0 : ℝ) < 1 - yBandMax s / (7 / 5 : ℝ) := by linarith
  have hdeny : (0 : ℝ) < 1 - y / (7 / 5 : ℝ) := by linarith
  have hratioN : (y / (7 / 5 : ℝ)) ^ N ≤ (yBandMax s / (7 / 5 : ℝ)) ^ N :=
    pow_le_pow_left₀ hratio0 hratio1 N
  have hfactor : (y / (7 / 5 : ℝ)) ^ N / (1 - y / (7 / 5 : ℝ)) ≤
      (yBandMax s / (7 / 5 : ℝ)) ^ N / (1 - yBandMax s / (7 / 5 : ℝ)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hA : (y / (7 / 5 : ℝ)) ^ N * (1 - y / (7 / 5 : ℝ))⁻¹ ≤
        (yBandMax s / (7 / 5 : ℝ)) ^ N * (1 - y / (7 / 5 : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right hratioN (inv_nonneg.mpr hdeny.le)
    have hB : (yBandMax s / (7 / 5 : ℝ)) ^ N * (1 - y / (7 / 5 : ℝ))⁻¹ ≤
        (yBandMax s / (7 / 5 : ℝ)) ^ N * (1 - yBandMax s / (7 / 5 : ℝ))⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hbm0 N)
      have hdenle : 1 - yBandMax s / (7 / 5 : ℝ) ≤ 1 - y / (7 / 5 : ℝ) := by
        have := div_le_div_of_nonneg_right hy_le (by norm_num : (0:ℝ) ≤ 7 / 5)
        linarith
      have hinv := one_div_le_one_div_of_le h1hr hdenle
      simpa [one_div] using hinv
    exact hA.trans hB
  calc |target s z - (3072 / zScale s) / (R s - z) - (Qg s N).eval z|
      = ‖HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ)‖ / y := habs_eq
    _ ≤ (2 * (77000 / (1 - y / (7 / 5 : ℝ))) * (y / (7 / 5 : ℝ)) ^ (N + 1)) / y := by
        exact div_le_div_of_nonneg_right herr hypos.le
    _ = (2 * (77000 / (7 / 5 : ℝ))) * ((y / (7 / 5 : ℝ)) ^ N / (1 - y / (7 / 5 : ℝ))) := by
        have hyne : y ≠ 0 := hypos.ne'
        rw [pow_succ]
        field_simp [hyne]
    _ ≤ (2 * (77000 / (7 / 5 : ℝ))) *
          ((yBandMax s / (7 / 5 : ℝ)) ^ N / (1 - yBandMax s / (7 / 5 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = (2 * 77000 / (7 / 5 : ℝ)) / (1 - yBandMax s / (7 / 5 : ℝ)) *
          (yBandMax s / (7 / 5 : ℝ)) ^ N := by
        field_simp

theorem target_transport_poly (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ N - 1 ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1,
        |target s z - (3072 / zScale s) / (R s - z) - Q.eval z| ≤
          (2 * 77000 / (7 / 5 : ℝ)) / (1 - yBandMax s / (7 / 5 : ℝ)) *
            (yBandMax s / (7 / 5 : ℝ)) ^ N) ∧
      (∀ z ∈ Set.Icc (A s) (R s),
        |Q.eval z| ≤ (77000 / (7 / 5 : ℝ)) *
          ∑ k ∈ Finset.range N, ((zScale s * (R s - z)) / (7 / 5 : ℝ)) ^ k) := by
  refine ⟨Qg s N, Qg_natDegree_le s N hN, ?_, ?_⟩
  · intro z hz; exact target_transport_band_bound s hs0 hs8 N hN hz
  · intro z hz; exact Qg_plate_bound s hs0 hs8 N hz

end CD005Envelope
