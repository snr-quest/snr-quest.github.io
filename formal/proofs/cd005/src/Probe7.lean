import Probe6
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

def yBandMax (s : ℝ) : ℝ := zScale s * (R s + 1)

def affinePoly (s : ℝ) : Polynomial ℝ :=
  Polynomial.C (zScale s * R s) - Polynomial.C (zScale s) * Polynomial.X

lemma affinePoly_eval (s z : ℝ) :
    (affinePoly s).eval z = zScale s * (R s - z) := by
  unfold affinePoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

lemma affinePoly_natDegree_le (s : ℝ) : (affinePoly s).natDegree ≤ 1 := by
  unfold affinePoly
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  rw [max_le_iff]
  constructor
  · rw [Polynomial.natDegree_C]
    norm_num
  · refine (Polynomial.natDegree_mul_le).trans ?_
    rw [show (Polynomial.C (zScale s)).natDegree = 0 from Polynomial.natDegree_C _,
      Polynomial.natDegree_X]

def Qh (s : ℝ) (N : ℕ) : Polynomial ℝ :=
  Polynomial.C ((zScale s)⁻¹) * (PH N).comp (affinePoly s)

lemma Qh_eval (s : ℝ) (N : ℕ) (z : ℝ) :
    (Qh s N).eval z = (zScale s)⁻¹ * (PH N).eval (zScale s * (R s - z)) := by
  unfold Qh
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, affinePoly_eval]

lemma Qh_natDegree_le (s : ℝ) (N : ℕ) : (Qh s N).natDegree ≤ N := by
  unfold Qh
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_comp_le).trans ?_
  have haff : (affinePoly s).natDegree ≤ 1 := affinePoly_natDegree_le s
  have hPH : (PH N).natDegree ≤ N := PH_natDegree_le N
  calc (PH N).natDegree * (affinePoly s).natDegree ≤ N * 1 :=
        mul_le_mul hPH haff (Nat.zero_le _) (Nat.zero_le _)
    _ = N := by ring

lemma y_band_pos {s z : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) : 0 < zScale s * (R s - z) := by
  have hzsc : 0 < zScale s := zScale_pos hs0 hs8
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  apply mul_pos hzsc
  linarith [hz.2, hR1]

lemma yBandMax_eq {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    yBandMax s = 1 - Real.cos (π / 8 + π * s) := by
  unfold yBandMax
  rw [R_eq_scalarR]
  have hzs : zScale s ≠ 0 := zScale_ne_zero hs0 hs8
  field_simp [hzs]
  have harg : π * (1 + 8 * s) / 8 = π / 8 + π * s := by ring
  rw [harg, ← cos_mid_add s]
  ring

lemma yBandMax_lt_half {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    yBandMax s < 1 / 2 := by
  rw [yBandMax_eq hs0 hs8]
  have hcos4 : (1 / 2 : ℝ) < Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]
    have hs2 := Real.one_lt_sqrt_two
    linarith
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

end CD005Envelope

namespace CD005Envelope

lemma y_band_bounds {s z : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    0 < zScale s * (R s - z) ∧ zScale s * (R s - z) ≤ yBandMax s ∧
      yBandMax s < 1 / 2 := by
  have hpos := y_band_pos hs0 hs8 hz
  have hzsc : 0 < zScale s := zScale_pos hs0 hs8
  have hle : zScale s * (R s - z) ≤ zScale s * (R s + 1) := by
    apply mul_le_mul_of_nonneg_left _ hzsc.le
    linarith [hz.1]
  exact ⟨hpos, by simpa [yBandMax] using hle, yBandMax_lt_half hs0 hs8⟩

lemma hnum_eq_HfunC {s z : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    HfunC (((zScale s * (R s - z)) : ℝ) : ℂ) =
      (((hnum s z * zScale s : ℝ)) : ℂ) := by
  obtain ⟨hy0, hy_le, hyBM⟩ := y_band_bounds hs0 hs8 hz
  have hyhalf : zScale s * (R s - z) < 1 / 2 := by linarith
  have hA : A s < -1 := by
    have hxmid := xMid_pos_and_lt_one hs0 hs8
    have hzle : zScale s ≤ 1 := by
      unfold zScale
      have h1 : Real.sin (π / 8) ≤ 1 := Real.sin_le_one _
      have h2 : Real.sin (π * s) ≤ 1 := Real.sin_le_one _
      have h1p : 0 ≤ Real.sin (π / 8) := le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
      have h2p : 0 ≤ Real.sin (π * s) := le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by
        positivity) (by nlinarith [Real.pi_pos, hs0, hs8]))
      calc Real.sin (π / 8) * Real.sin (π * s) ≤ 1 * 1 :=
            mul_le_mul h1 h2 h2p (by norm_num)
        _ = 1 := by norm_num
    have hlt : -(1 + xMid s) / zScale s < -1 := by
      rw [div_lt_iff₀ (zScale_pos hs0 hs8)]
      nlinarith [hxmid.1, hzle]
    simpa [A_eq_scalarA] using hlt
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  have hzAR : z ∈ Set.Icc (A s) (R s) := by
    constructor <;> linarith [hz.1, hz.2]
  have hH := Ffun_arccos hy0 hyhalf
  set w : ℝ := Real.arccos (xOfZ s z) with hw
  have hxmem : xOfZ s z ∈ Set.Icc (-1 : ℝ) 1 :=
    xOfZ_mem_neg_one_one hs0 hs8 hzAR
  have hcosw : Real.cos w = xOfZ s z := Real.cos_arccos hxmem.1 hxmem.2
  have hxeq : xOfZ s z = 1 - zScale s * (R s - z) := by
    rw [R_eq_scalarR]
    unfold xOfZ
    have hzs : zScale s ≠ 0 := zScale_ne_zero hs0 hs8
    field_simp [hzs]
    ring
  have harccos_eq : Real.arccos (1 - (zScale s * (R s - z))) = w := by
    rw [← hxeq]
  have hqne : q w ≠ 0 := by
    apply (q_pos _).ne'
    have hwband : w ∈ band s := arccos_xOfZ_mem_band hs0 hs8 hz
    exact band_pos hs0 hs8 hwband
  have hzs : zScale s ≠ 0 := zScale_ne_zero hs0 hs8
  have hreal : (zScale s * (R s - z)) / q w = hnum s z * zScale s := by
    rw [Hcov_eq_hnum hs0 hs8 hzAR, Hcov, hcosw, hxeq, harccos_eq]
    field_simp [hzs, hqne]
    ring
  calc HfunC (((zScale s * (R s - z)) : ℝ) : ℂ)
      = Ffun (gfun (((zScale s * (R s - z)) : ℝ) : ℂ)) := rfl
    _ = (((zScale s * (R s - z)) : ℝ) : ℂ) / ((q (Real.arccos (1 - zScale s * (R s - z)))) : ℂ) := hH
    _ = (((zScale s * (R s - z)) : ℝ) : ℂ) / ((q w : ℝ) : ℂ) := by rw [harccos_eq]
    _ = ((((zScale s * (R s - z)) / q w : ℝ)) : ℂ) := by rw [Complex.ofReal_div]
    _ = (((hnum s z * zScale s : ℝ)) : ℂ) := by rw [hreal]

lemma PH_eval_abs_bound (_s : ℝ) (N : ℕ) {y : ℝ} (hy0 : 0 ≤ y) :
    |(PH N).eval y| ≤ 77000 * ∑ k ∈ Finset.range (N + 1), (y / (7 / 5 : ℝ)) ^ k := by
  rw [PH_eval]
  calc |∑ k ∈ Finset.range (N + 1), (hTaylor k).re * y ^ k|
      ≤ ∑ k ∈ Finset.range (N + 1), |(hTaylor k).re * y ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1), ‖hTaylor k‖ * y ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_of_nonneg (pow_nonneg hy0 _)]
        exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg hy0 _)
    _ ≤ ∑ k ∈ Finset.range (N + 1), (77000 / (7 / 5 : ℝ) ^ k) * y ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_right (hTaylor_norm_le k) (pow_nonneg hy0 _)
    _ = 77000 * ∑ k ∈ Finset.range (N + 1), (y / (7 / 5 : ℝ)) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [div_eq_mul_inv, mul_pow, inv_pow]
        ring

lemma Qh_plate_bound {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) (N : ℕ)
    {z : ℝ} (hz : z ∈ Set.Icc (A s) (R s)) :
    |(Qh s N).eval z| ≤ (zScale s)⁻¹ * 77000 *
      ∑ k ∈ Finset.range (N + 1), ((zScale s * (R s - z)) / (7 / 5 : ℝ)) ^ k := by
  have hzsc : 0 < zScale s := zScale_pos hs0 hs8
  have hy0 : 0 ≤ zScale s * (R s - z) := by
    apply mul_nonneg hzsc.le; linarith [hz.2]
  rw [Qh_eval, abs_mul, abs_inv, abs_of_pos hzsc]
  have h := PH_eval_abs_bound s N hy0
  calc (zScale s)⁻¹ * |(PH N).eval (zScale s * (R s - z))|
      ≤ (zScale s)⁻¹ * (77000 * ∑ k ∈ Finset.range (N + 1),
          ((zScale s * (R s - z)) / (7 / 5 : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (zScale s)⁻¹ * 77000 *
          ∑ k ∈ Finset.range (N + 1), ((zScale s * (R s - z)) / (7 / 5 : ℝ)) ^ k := by ring

lemma hnum_band_bound (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8) (N : ℕ)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    |hnum s z - (Qh s N).eval z| ≤
      (2 * 77000 / zScale s) / (1 - yBandMax s / (7 / 5 : ℝ)) *
        (yBandMax s / (7 / 5 : ℝ)) ^ (N + 1) := by
  obtain ⟨hy0, hy_le, hyBM⟩ := y_band_bounds hs0 hs8 hz
  set y : ℝ := zScale s * (R s - z) with hydef
  have hy0' : 0 < y := hy0
  have hyhalf' : y < 1 / 2 := by linarith
  have hHy : HfunC (y : ℂ) = (((hnum s z * zScale s : ℝ)) : ℂ) := by
    rw [hydef]
    exact hnum_eq_HfunC hs0 hs8 hz
  have hQ := Qh_eval s N z
  have herr := HfunC_taylor_error hy0' hyhalf' N
  have hzs : 0 < zScale s := zScale_pos hs0 hs8
  have hyz : hnum s z - (Qh s N).eval z =
      ((hnum s z * zScale s - (PH N).eval y) / zScale s) := by
    rw [hQ, ← hydef]; field_simp [hzs.ne']
  have hnorm : |hnum s z - (Qh s N).eval z| =
      (1 / zScale s) * ‖HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ)‖ := by
    rw [hyz, abs_div, abs_of_pos hzs, div_eq_mul_inv]
    have hdiff : HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ) =
        (((hnum s z * zScale s - (PH N).eval y : ℝ)) : ℂ) := by
      rw [hHy]
      push_cast
      ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hratio0 : (0 : ℝ) ≤ y / (7 / 5 : ℝ) := by positivity
  have hratio1 : y / (7 / 5 : ℝ) ≤ yBandMax s / (7 / 5 : ℝ) := by
    apply div_le_div_of_nonneg_right hy_le (by norm_num)
  have hbm0 : (0 : ℝ) ≤ yBandMax s / (7 / 5 : ℝ) := by
    apply div_nonneg (le_trans hy0.le hy_le) (by norm_num)
  have hbm1 : yBandMax s / (7 / 5 : ℝ) < 1 := by
    have : yBandMax s / (7 / 5 : ℝ) < (1 / 2) / (7 / 5 : ℝ) := by
      apply div_lt_div_of_pos_right hyBM (by norm_num)
    have hconst : (1 / 2 : ℝ) / (7 / 5 : ℝ) < 1 := by norm_num
    linarith
  have h1hr : (0 : ℝ) < 1 - yBandMax s / (7 / 5 : ℝ) := by linarith
  have hratioN : (y / (7 / 5 : ℝ)) ^ (N + 1) ≤
      (yBandMax s / (7 / 5 : ℝ)) ^ (N + 1) :=
    pow_le_pow_left₀ hratio0 hratio1 _
  have hdenle : 1 - y / (7 / 5 : ℝ) ≥ 1 - yBandMax s / (7 / 5 : ℝ) := by linarith
  have hinv : 1 / (1 - y / (7 / 5 : ℝ)) ≤ 1 / (1 - yBandMax s / (7 / 5 : ℝ)) := by
    apply one_div_le_one_div_of_le h1hr hdenle
  have hfactor : (y / (7 / 5 : ℝ)) ^ (N + 1) / (1 - y / (7 / 5 : ℝ)) ≤
      (yBandMax s / (7 / 5 : ℝ)) ^ (N + 1) / (1 - yBandMax s / (7 / 5 : ℝ)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have h1 : (y / (7 / 5 : ℝ)) ^ (N + 1) * (1 - y / (7 / 5 : ℝ))⁻¹ ≤
        (yBandMax s / (7 / 5 : ℝ)) ^ (N + 1) * (1 - y / (7 / 5 : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right hratioN (inv_nonneg.mpr (by linarith [h1hr]))
    have h2 : (yBandMax s / (7 / 5 : ℝ)) ^ (N + 1) * (1 - y / (7 / 5 : ℝ))⁻¹ ≤
        (yBandMax s / (7 / 5 : ℝ)) ^ (N + 1) * (1 - yBandMax s / (7 / 5 : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv) (pow_nonneg hbm0 _)
    exact h1.trans h2
  have htail_le : 2 * (77000 / (1 - y / (7 / 5 : ℝ))) * (y / (7 / 5 : ℝ)) ^ (N + 1) ≤
      2 * (77000 / (1 - yBandMax s / (7 / 5 : ℝ))) *
        (yBandMax s / (7 / 5 : ℝ)) ^ (N + 1) := by
    have := mul_le_mul_of_nonneg_left hfactor (by norm_num : (0:ℝ) ≤ 77000)
    have h2 := mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 2)
    convert h2 using 1 <;> ring
  calc |hnum s z - (Qh s N).eval z|
      = (1 / zScale s) * ‖HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ)‖ := hnorm
    _ ≤ (1 / zScale s) * (2 * (77000 / (1 - y / (7 / 5 : ℝ))) *
          (y / (7 / 5 : ℝ)) ^ (N + 1)) :=
        mul_le_mul_of_nonneg_left herr (by positivity)
    _ ≤ (1 / zScale s) * (2 * (77000 / (1 - yBandMax s / (7 / 5 : ℝ))) *
          (yBandMax s / (7 / 5 : ℝ)) ^ (N + 1)) :=
        mul_le_mul_of_nonneg_left htail_le (by positivity)
    _ = (2 * 77000 / zScale s) / (1 - yBandMax s / (7 / 5 : ℝ)) *
          (yBandMax s / (7 / 5 : ℝ)) ^ (N + 1) := by
        field_simp

theorem hnum_poly_approx (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8) (N : ℕ) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ N ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1,
        |hnum s z - Q.eval z| ≤
          (2 * 77000 / zScale s) / (1 - yBandMax s / (7 / 5 : ℝ)) *
            (yBandMax s / (7 / 5 : ℝ)) ^ (N + 1)) ∧
      (∀ z ∈ Set.Icc (A s) (R s),
        |Q.eval z| ≤ (zScale s)⁻¹ * 77000 *
          ∑ k ∈ Finset.range (N + 1),
            ((zScale s * (R s - z)) / (7 / 5 : ℝ)) ^ k) := by
  refine ⟨Qh s N, Qh_natDegree_le s N, ?_, ?_⟩
  · intro z hz
    exact hnum_band_bound s hs0 hs8 N hz
  · intro z hz
    exact Qh_plate_bound hs0 hs8 N hz

end CD005Envelope
