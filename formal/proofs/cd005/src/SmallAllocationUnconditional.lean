import PoleUnconditional
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope

namespace CD005ScalarEnvelope

lemma hasDerivAt_inv_sub_pow {R z : ℝ} (hRz : R - z ≠ 0) (k : ℕ) :
    HasDerivAt (fun t : ℝ => ((R - t) ^ (k + 1))⁻¹)
      ((k + 1 : ℝ) * ((R - z) ^ (k + 2))⁻¹) z := by
  have hbase : HasDerivAt (fun t : ℝ => (R - t)⁻¹) (((R - z)⁻¹) ^ 2) z := by
    have h1 : HasDerivAt (fun t : ℝ => R - t) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub R
    have hinv := h1.inv hRz
    convert hinv using 1
    field_simp [hRz]
  have hpow := hbase.pow (k + 1)
  have hfun : ((fun t : ℝ => (R - t)⁻¹) ^ (k + 1)) =
      fun t : ℝ => ((R - t) ^ (k + 1))⁻¹ := by
    funext t; rw [Pi.pow_apply, inv_pow]
  rw [hfun] at hpow
  convert hpow using 1
  symm
  have hcast : (↑k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, show k + 1 - 1 = k by omega, mul_assoc, ← pow_add, inv_pow]

lemma intervalIntegrable_inv_sub_pow {R : ℝ} (hR : 1 < R) (k : ℕ) :
    IntervalIntegrable (fun z : ℝ => ((R - z) ^ (k + 1))⁻¹) volume (-1) 1 := by
  have hcont : ContinuousOn (fun z : ℝ => ((R - z) ^ (k + 1))⁻¹) (Set.Icc (-1) 1) := by
    apply ContinuousOn.inv₀
    · exact ((continuous_const.sub continuous_id).pow (k + 1)).continuousOn
    · intro z hz
      have hzle : z ≤ 1 := hz.2
      have hpos : 0 < R - z := by linarith
      exact pow_ne_zero (k + 1) hpos.ne'
  simpa using hcont.intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1)

lemma intervalIntegrable_poly_mul_inv_sub_pow {R : ℝ} (hR : 1 < R)
    (P : Polynomial ℝ) (k : ℕ) :
    IntervalIntegrable
      (fun z : ℝ => P.eval z * ((R - z) ^ (k + 1))⁻¹) volume (-1) 1 := by
  have hcont : ContinuousOn
      (fun z : ℝ => P.eval z * ((R - z) ^ (k + 1))⁻¹) (Set.Icc (-1) 1) := by
    apply ContinuousOn.mul P.continuous.continuousOn
    apply ContinuousOn.inv₀
    · exact ((continuous_const.sub continuous_id).pow (k + 1)).continuousOn
    · intro z hz
      have hzle : z ≤ 1 := hz.2
      have hpos : 0 < R - z := by linarith
      exact pow_ne_zero (k + 1) hpos.ne'
  simpa using hcont.intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1)

lemma ibp_poly_deriv_inv {R : ℝ} (hR : 1 < R) (P : Polynomial ℝ)
    (hp1 : P.eval 1 = 0) (hpm1 : P.eval (-1) = 0) (k : ℕ) :
    ∫ z in (-1 : ℝ)..1, (Polynomial.derivative P).eval z * ((R - z) ^ (k + 1))⁻¹
      = - (k + 1 : ℝ) *
          ∫ z in (-1 : ℝ)..1, P.eval z * ((R - z) ^ (k + 2))⁻¹ := by
  have hderivP : ∀ z : ℝ, HasDerivAt (fun t : ℝ => P.eval t) ((Polynomial.derivative P).eval z) z :=
    fun z => CD005Legendre.poly_hasDerivAt P z
  have hu : ContinuousOn (fun z : ℝ => ((R - z) ^ (k + 1))⁻¹) (Set.uIcc (-1 : ℝ) 1) := by
    have hc : ContinuousOn (fun z : ℝ => ((R - z) ^ (k + 1))⁻¹) (Set.Icc (-1) 1) := by
      apply ContinuousOn.inv₀
      · exact ((continuous_const.sub continuous_id).pow (k + 1)).continuousOn
      · intro z hz
        have hpos : 0 < R - z := by linarith [hz.2]
        exact pow_ne_zero (k + 1) hpos.ne'
    simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hc
  have hv : ContinuousOn (fun z : ℝ => P.eval z) (Set.uIcc (-1 : ℝ) 1) :=
    P.continuous.continuousOn
  have huu' : ∀ z ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1) 1),
      HasDerivAt (fun t : ℝ => ((R - t) ^ (k + 1))⁻¹)
        ((k + 1 : ℝ) * ((R - z) ^ (k + 2))⁻¹) z := by
    intro z hz
    have hzle : z < 1 := hz.2
    have hpos : 0 < R - z := by linarith
    exact hasDerivAt_inv_sub_pow hpos.ne' k
  have hvv' : ∀ z ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1) 1),
      HasDerivAt (fun t : ℝ => P.eval t) ((Polynomial.derivative P).eval z) z := by
    intro z _; exact hderivP z
  have hu' : IntervalIntegrable
      (fun z : ℝ => (k + 1 : ℝ) * ((R - z) ^ (k + 2))⁻¹) volume (-1) 1 :=
    (intervalIntegrable_inv_sub_pow hR (k + 1)).const_mul (k + 1 : ℝ)
  have hv' : IntervalIntegrable (fun z : ℝ => (Polynomial.derivative P).eval z)
      volume (-1) 1 := by
    simpa using ((Polynomial.derivative P).continuous.intervalIntegrable (-1 : ℝ) 1)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (-1 : ℝ)) (b := 1) hu hv huu' hvv' hu' hv'
  have hcomm : (fun z : ℝ => ((R - z) ^ (k + 1))⁻¹ * (Polynomial.derivative P).eval z)
      = fun z : ℝ => (Polynomial.derivative P).eval z * ((R - z) ^ (k + 1))⁻¹ := by
    funext z; ring
  have hcomm2 : (fun z : ℝ => ((k + 1 : ℝ) * ((R - z) ^ (k + 2))⁻¹) * P.eval z)
      = fun z : ℝ => (k + 1 : ℝ) * (P.eval z * ((R - z) ^ (k + 2))⁻¹) := by
    funext z; ring
  rw [← hcomm, hibp]
  have hb1 : ((R - (1 : ℝ)) ^ (k + 1))⁻¹ * P.eval 1 = 0 := by rw [hp1]; ring
  have hbm1 : ((R - (-1 : ℝ)) ^ (k + 1))⁻¹ * P.eval (-1) = 0 := by rw [hpm1]; ring
  rw [hb1, hbm1, sub_zero, zero_sub]
  rw [hcomm2, intervalIntegral.integral_const_mul]
  ring

lemma ibp_fpoly_aux {R : ℝ} (hR : 1 < R) (m : ℕ) :
    ∀ j : ℕ, j ≤ m →
      ∫ z in (-1 : ℝ)..1,
          ((Polynomial.derivative^[m - j]) (CD005Legendre.fpoly m)).eval z *
            ((R - z) ^ (j + 1))⁻¹
        = (-1 : ℝ) ^ j * ((Nat.factorial j : ℝ))⁻¹ *
          ∫ z in (-1 : ℝ)..1,
            ((Polynomial.derivative^[m]) (CD005Legendre.fpoly m)).eval z *
              (R - z)⁻¹ := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    have hjle : j ≤ m := by omega
    have hmj : m - (j + 1) = m - j - 1 := by omega
    have hP := CD005Legendre.hvan_fpoly m (m - j - 1) (by omega)
    have hderiv : Polynomial.derivative
        ((Polynomial.derivative^[m - (j + 1)]) (CD005Legendre.fpoly m))
        = (Polynomial.derivative^[m - j]) (CD005Legendre.fpoly m) := by
      rw [hmj]
      have hidx : (m - j - 1) + 1 = m - j := by omega
      conv_rhs => rw [← hidx]
      rw [Function.iterate_succ_apply']
    have hstep := ibp_poly_deriv_inv hR
      ((Polynomial.derivative^[m - (j + 1)]) (CD005Legendre.fpoly m))
      (by simpa [hmj] using hP.1) (by simpa [hmj] using hP.2) (j : ℕ)
    rw [hderiv] at hstep
    have hI := ih hjle
    have hnext : ∫ z in (-1 : ℝ)..1,
          ((Polynomial.derivative^[m - (j + 1)]) (CD005Legendre.fpoly m)).eval z *
            ((R - z) ^ (j + 1 + 1))⁻¹
        = - (1 / ((j : ℝ) + 1)) *
            ∫ z in (-1 : ℝ)..1,
              ((Polynomial.derivative^[m - j]) (CD005Legendre.fpoly m)).eval z *
                ((R - z) ^ (j + 1))⁻¹ := by
      have hstep' : ∫ z in (-1 : ℝ)..1,
          ((Polynomial.derivative^[m - j]) (CD005Legendre.fpoly m)).eval z *
            ((R - z) ^ (j + 1))⁻¹
          = - ((j : ℝ) + 1) *
            ∫ z in (-1 : ℝ)..1,
              ((Polynomial.derivative^[m - (j + 1)]) (CD005Legendre.fpoly m)).eval z *
                ((R - z) ^ (j + 2))⁻¹ := by
        simpa using hstep
      rw [hstep']
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hj1]
    have hcoef : - (1 / ((j : ℝ) + 1)) * ((-1 : ℝ) ^ j * ((Nat.factorial j : ℝ))⁻¹)
        = (-1 : ℝ) ^ (j + 1) * ((Nat.factorial (j + 1) : ℝ))⁻¹ := by
      have hfac : (Nat.factorial (j + 1) : ℝ) =
          ((j : ℝ) + 1) * (Nat.factorial j : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac, pow_succ]
      have hfacne : (Nat.factorial j : ℝ) ≠ 0 := by positivity
      have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hfacne, hjpos]
    calc
      ∫ z in (-1 : ℝ)..1,
          ((Polynomial.derivative^[m - (j + 1)]) (CD005Legendre.fpoly m)).eval z *
            ((R - z) ^ (j + 1 + 1))⁻¹
        = - (1 / ((j : ℝ) + 1)) *
            ∫ z in (-1 : ℝ)..1,
              ((Polynomial.derivative^[m - j]) (CD005Legendre.fpoly m)).eval z *
                ((R - z) ^ (j + 1))⁻¹ := hnext
      _ = - (1 / ((j : ℝ) + 1)) *
            ((-1 : ℝ) ^ j * ((Nat.factorial j : ℝ))⁻¹ *
              ∫ z in (-1 : ℝ)..1,
                ((Polynomial.derivative^[m]) (CD005Legendre.fpoly m)).eval z *
                  (R - z)⁻¹) := by rw [hI]
      _ = (-(1 / ((j : ℝ) + 1)) * ((-1 : ℝ) ^ j * ((Nat.factorial j : ℝ))⁻¹)) *
            ∫ z in (-1 : ℝ)..1,
              ((Polynomial.derivative^[m]) (CD005Legendre.fpoly m)).eval z *
                (R - z)⁻¹ := by ring
      _ = (-1 : ℝ) ^ (j + 1) * ((Nat.factorial (j + 1) : ℝ))⁻¹ *
            ∫ z in (-1 : ℝ)..1,
              ((Polynomial.derivative^[m]) (CD005Legendre.fpoly m)).eval z *
                (R - z)⁻¹ := by rw [hcoef]

lemma leg_integral_eq_fpoly {R : ℝ} (hR : 1 < R) (m : ℕ) :
    ∫ z in (-1 : ℝ)..1,
        (CD005Legendre.leg m).eval z * (R - z)⁻¹
      = (1 / (2 : ℝ) ^ m) *
          ∫ z in (-1 : ℝ)..1,
            (1 - z ^ 2) ^ m * ((R - z) ^ (m + 1))⁻¹ := by
  have haux := ibp_fpoly_aux hR m m le_rfl
  simp only [Nat.sub_self, Function.iterate_zero_apply] at haux
  have hleg := CD005Legendre.leg_eq_scalar m
  have hfacne : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hJ0 : ∫ z in (-1 : ℝ)..1,
        ((Polynomial.derivative^[m]) (CD005Legendre.fpoly m)).eval z * (R - z)⁻¹
      = (-1 : ℝ) ^ m * (Nat.factorial m : ℝ) *
          ∫ z in (-1 : ℝ)..1,
            (CD005Legendre.fpoly m).eval z * ((R - z) ^ (m + 1))⁻¹ := by
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 :=
      CD005Legendre.neg_one_pow_mul_self m
    conv_rhs => rw [haux]
    have hcoef2 : (-1 : ℝ) ^ m * (Nat.factorial m : ℝ) *
        ((-1 : ℝ) ^ m * ((Nat.factorial m : ℝ))⁻¹) = 1 := by
      rw [show (-1 : ℝ) ^ m * (Nat.factorial m : ℝ) *
          ((-1 : ℝ) ^ m * ((Nat.factorial m : ℝ))⁻¹) =
          ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            ((Nat.factorial m : ℝ) * ((Nat.factorial m : ℝ))⁻¹) by ring]
      rw [hsign, one_mul, mul_inv_cancel₀ hfacne]
    rw [← mul_assoc, hcoef2, one_mul]
  have hfun : (fun z : ℝ => (CD005Legendre.leg m).eval z * (R - z)⁻¹)
      = fun z => ((((2 : ℝ) ^ m) * ((Nat.factorial m : ℕ) : ℝ))⁻¹) *
          (((Polynomial.derivative^[m]) (CD005Legendre.fpoly m)).eval z * (R - z)⁻¹) := by
    funext z
    rw [hleg]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    ring
  have hfpoly : ∀ z : ℝ, (CD005Legendre.fpoly m).eval z = (-1 : ℝ) ^ m * (1 - z ^ 2) ^ m := by
    intro z
    unfold CD005Legendre.fpoly
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    have hthis : z ^ 2 - (1:ℝ) = (-1) * (1 - z ^ 2) := by ring
    rw [hthis, mul_pow]
  have hint_eq : ∫ z in (-1 : ℝ)..1,
        (CD005Legendre.fpoly m).eval z * ((R - z) ^ (m + 1))⁻¹
      = (-1 : ℝ) ^ m * ∫ z in (-1 : ℝ)..1,
          (1 - z ^ 2) ^ m * ((R - z) ^ (m + 1))⁻¹ := by
    rw [show (fun z : ℝ => (CD005Legendre.fpoly m).eval z * ((R - z) ^ (m + 1))⁻¹)
        = fun z : ℝ => (-1 : ℝ) ^ m *
            ((1 - z ^ 2) ^ m * ((R - z) ^ (m + 1))⁻¹) by
      funext z; rw [hfpoly z]; ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hfun, intervalIntegral.integral_const_mul, hJ0, hint_eq]
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 :=
    CD005Legendre.neg_one_pow_mul_self m
  calc
    (((2 : ℝ) ^ m) * ((Nat.factorial m : ℕ) : ℝ))⁻¹ *
        ((-1 : ℝ) ^ m * (Nat.factorial m : ℝ) *
          ((-1 : ℝ) ^ m * ∫ z in (-1 : ℝ)..1,
            (1 - z ^ 2) ^ m * ((R - z) ^ (m + 1))⁻¹))
      = (((2 : ℝ) ^ m) * ((Nat.factorial m : ℕ) : ℝ))⁻¹ *
          ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m * (Nat.factorial m : ℝ) *
            ∫ z in (-1 : ℝ)..1,
              (1 - z ^ 2) ^ m * ((R - z) ^ (m + 1))⁻¹) := by ring
    _ = (((2 : ℝ) ^ m) * ((Nat.factorial m : ℕ) : ℝ))⁻¹ *
          ((Nat.factorial m : ℝ) *
            ∫ z in (-1 : ℝ)..1,
              (1 - z ^ 2) ^ m * ((R - z) ^ (m + 1))⁻¹) := by rw [hsign, one_mul]
    _ = (1 / (2 : ℝ) ^ m) *
          ∫ z in (-1 : ℝ)..1,
            (1 - z ^ 2) ^ m * ((R - z) ^ (m + 1))⁻¹ := by
      field_simp [h2ne, hfacne]

lemma pole_ibp_ratio_ge_exp {R t : ℝ} (hR : 1 < R)
    (ht : |t - CD005Envelope.poleRz R| ≤ (1 - CD005Envelope.poleRz R) / 2) :
    let r := CD005Envelope.poleRz R
    let C0 := 1 / (1 - ((1 + r) / 2) ^ 2)
    (1 - t ^ 2) / (R - t) ≥ 2 * r * Real.exp (-C0 * (t - r) ^ 2) := by
  intro r C0
  have hrpos : 0 < r := CD005Envelope.poleRz_pos hR
  have hrlt : r < 1 := CD005Envelope.poleRz_lt_one hR
  have hrel : 1 - r ^ 2 = 2 * r * (R - r) := by
    have hrR : R = (1 + r ^ 2) / (2 * r) := CD005Envelope.rho_eq_of_poleRz hR
    field_simp [hrpos.ne'] at hrR ⊢
    linarith
  set δ := (1 - r) / 2 with hδ
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have htδ : |t - r| ≤ δ := ht
  have htr_hi : t ≤ r + δ := by linarith [(abs_le.mp htδ).2]
  have hrmax : r + δ = (1 + r) / 2 := by dsimp [δ]; ring
  have htmax : t ≤ (1 + r) / 2 := by linarith
  have ht_abs : |t| ≤ (1 + r) / 2 := by
    rw [abs_le]
    constructor
    · have htr_lo : r - δ ≤ t := by linarith [(abs_le.mp htδ).1]
      have hlo : r - δ = (3 * r - 1) / 2 := by dsimp [δ]; ring
      nlinarith [hrpos]
    · exact htmax
  have ht_sq_le : t ^ 2 ≤ ((1 + r) / 2) ^ 2 := by
    have h1 : |t| ≤ (1 + r) / 2 := ht_abs
    have h2 : 0 ≤ |t| := abs_nonneg t
    have h3 : 0 ≤ (1 + r) / 2 := by positivity
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [h1, h2, h3, sq_nonneg (|t|), sq_nonneg ((1 + r) / 2)]
  have hbasepos : 0 < 1 - ((1 + r) / 2) ^ 2 := by
    have h1 : (1 + r) / 2 < 1 := by linarith
    have h2 : 0 < (1 + r) / 2 := by linarith
    nlinarith
  have hC0pos : 0 < C0 := one_div_pos.mpr hbasepos
  have hC0_1 : 1 ≤ C0 * (1 - t ^ 2) := by
    have hrewrite : C0 * (1 - t ^ 2) = (1 - t ^ 2) / (1 - ((1 + r) / 2) ^ 2) := by
      dsimp [C0]; field_simp [hbasepos.ne']
    rw [hrewrite, le_div_iff₀ hbasepos]
    linarith [ht_sq_le]
  have h1t2_pos : 0 < 1 - t ^ 2 := by
    have hlt : ((1 + r) / 2) ^ 2 < 1 := by
      have h1 : (1 + r) / 2 < 1 := by linarith
      have h2 : 0 < (1 + r) / 2 := by linarith
      nlinarith
    linarith [ht_sq_le]
  have hRtsub_pos : 0 < R - t := by linarith [htmax, hrlt, hR]
  have halg : 2 * r * (R - t) ≤ (1 - t ^ 2) * (1 + C0 * (t - r) ^ 2) := by
    have h2rR : 2 * r * R = 1 + r ^ 2 := by linarith [hrel]
    have hRval : R = (1 + r ^ 2) / (2 * r) := by
      field_simp [hrpos.ne']; linarith
    have hkey : (1 - t ^ 2) * (1 + C0 * (t - r) ^ 2) - 2 * r * (R - t)
        = (t - r) ^ 2 * (C0 * (1 - t ^ 2) - 1) := by
      rw [hRval]
      field_simp [hrpos.ne']
      ring
    have hnonneg : 0 ≤ (t - r) ^ 2 * (C0 * (1 - t ^ 2) - 1) := by
      apply mul_nonneg (sq_nonneg _)
      linarith
    linarith [hkey, hnonneg]
  have hexp : Real.exp (-C0 * (t - r) ^ 2) ≤ 1 / (1 + C0 * (t - r) ^ 2) := by
    have hpos : (0 : ℝ) < 1 + C0 * (t - r) ^ 2 := by positivity
    have hadd : 1 + C0 * (t - r) ^ 2 ≤ Real.exp (C0 * (t - r) ^ 2) := by
      simpa [add_comm] using Real.add_one_le_exp (C0 * (t - r) ^ 2)
    rw [le_div_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hadd (Real.exp_pos (-C0 * (t - r) ^ 2)).le
    have hmul : Real.exp (-C0 * (t - r) ^ 2) * Real.exp (C0 * (t - r) ^ 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; rw [Real.exp_zero]
    nlinarith
  have hratio : 2 * r / (1 + C0 * (t - r) ^ 2) ≤ (1 - t ^ 2) / (R - t) := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 1 + C0 * (t - r) ^ 2) hRtsub_pos]
    nlinarith [halg]
  calc (1 - t ^ 2) / (R - t)
      ≥ 2 * r / (1 + C0 * (t - r) ^ 2) := hratio
    _ ≥ 2 * r * Real.exp (-C0 * (t - r) ^ 2) := by
        have hp : (0:ℝ) < 1 + C0 * (t - r) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 * r)
        have hrewrite : 2 * r * (1 / (1 + C0 * (t - r) ^ 2)) =
            2 * r / (1 + C0 * (t - r) ^ 2) := by ring
        rw [← hrewrite]
        exact hmul

lemma integral_exp_neg_sq_lower {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∫ u in (-δ)..δ, Real.exp (-a * u ^ 2) ≥
      2 * Real.exp (-1) * min δ (1 / Real.sqrt a) := by
  set δ' := min δ (1 / Real.sqrt a) with hδ'def
  have hsqrtpos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hδ'pos : 0 < δ' := lt_min hδ (by positivity)
  have hδ'leδ : δ' ≤ δ := min_le_left _ _
  have hδ'leinv : δ' ≤ 1 / Real.sqrt a := min_le_right _ _
  have hcont : Continuous (fun u : ℝ => Real.exp (-a * u ^ 2)) := by fun_prop
  have hint_main : IntervalIntegrable (fun u : ℝ => Real.exp (-a * u ^ 2)) volume (-δ) δ :=
    (hcont.continuousOn).intervalIntegrable
  have hnonneg : ∀ u ∈ Set.Ioc (-δ) δ, 0 ≤ Real.exp (-a * u ^ 2) := by
    intro u hu; exact (Real.exp_pos _).le
  have houter : (∫ u in (-δ')..δ', Real.exp (-a * u ^ 2)) ≤
      ∫ u in (-δ)..δ, Real.exp (-a * u ^ 2) := by
    apply intervalIntegral.integral_mono_interval (c := -δ) (d := δ)
    · linarith
    · linarith
    · linarith
    · exact Filter.Eventually.of_forall (fun u => Real.exp_pos _ |>.le)
    · exact hint_main
  have hinner : (∫ u in (-δ')..δ', Real.exp (-a * u ^ 2)) ≥
      ∫ _u in (-δ')..δ', Real.exp (-1) := by
    refine intervalIntegral.integral_mono_on (μ := volume) (a := -δ') (b := δ')
      (f := fun _u : ℝ => Real.exp (-1)) (g := fun u : ℝ => Real.exp (-a * u ^ 2))
      (by linarith) ?_ ?_ ?_
    · exact (continuous_const.continuousOn).intervalIntegrable
    · exact (hcont.continuousOn).intervalIntegrable
    · intro u hu
      have hu2 : u ^ 2 ≤ 1 / a := by
        have h1 : |u| ≤ δ' := abs_le.mpr ⟨hu.1, hu.2⟩
        have h2 : |u| ≤ 1 / Real.sqrt a := le_trans h1 hδ'leinv
        have h3 : |u| ^ 2 ≤ (1 / Real.sqrt a) ^ 2 := by
          have hpos : 0 ≤ |u| := abs_nonneg u
          have hpos2 : 0 ≤ 1 / Real.sqrt a := by positivity
          nlinarith [h2, hpos, hpos2]
        have hu_sq : |u| ^ 2 = u ^ 2 := sq_abs u
        have hinv_sq : (1 / Real.sqrt a) ^ 2 = 1 / a := by
          rw [div_pow, one_pow, Real.sq_sqrt ha.le]
        linarith
      have harg : -a * u ^ 2 ≥ -1 := by
        have := mul_le_mul_of_nonneg_left hu2 ha.le
        have hsimp : a * (1 / a) = 1 := by field_simp [ha.ne']
        linarith
      exact Real.exp_le_exp.mpr harg
  have hinner_val : (∫ _u in (-δ')..δ', Real.exp (-1)) = 2 * δ' * Real.exp (-1) := by
    rw [intervalIntegral.integral_const]
    simp
    ring
  have hbound : 2 * δ' * Real.exp (-1) ≤
      ∫ u in (-δ)..δ, Real.exp (-a * u ^ 2) := by
    calc 2 * δ' * Real.exp (-1) = ∫ _u in (-δ')..δ', Real.exp (-1) := hinner_val.symm
      _ ≤ ∫ u in (-δ')..δ', Real.exp (-a * u ^ 2) := hinner
      _ ≤ ∫ u in (-δ)..δ, Real.exp (-a * u ^ 2) := houter
  have hmin : min δ (1 / Real.sqrt a) ≤ δ' := le_rfl
  calc 2 * Real.exp (-1) * min δ (1 / Real.sqrt a)
      = 2 * δ' * Real.exp (-1) * (min δ (1 / Real.sqrt a) / δ') := by
        field_simp [hδ'pos.ne']
    _ ≤ 2 * δ' * Real.exp (-1) := by
        have hrat : min δ (1 / Real.sqrt a) / δ' ≤ 1 := by
          rw [div_le_one hδ'pos]
        have hnn : 0 ≤ 2 * δ' * Real.exp (-1) := by positivity
        nlinarith
    _ ≤ ∫ u in (-δ)..δ, Real.exp (-a * u ^ 2) := hbound

lemma pole_legendre_lower {R : ℝ} (hR : 1 < R) {m : ℕ} (hm : 1 ≤ m) :
    let r := CD005Envelope.poleRz R
    let δ := (1 - r) / 2
    let C0 := 1 / (1 - ((1 + r) / 2) ^ 2)
    (2 * Real.exp (-1) / (R + 1) * min δ (1 / Real.sqrt C0)) * r ^ m /
        Real.sqrt (m : ℝ) ≤
      ∫ z in (-1 : ℝ)..1, (CD005Legendre.leg m).eval z * (R - z)⁻¹ := by
  intro r δ C0
  have hrpos : 0 < r := CD005Envelope.poleRz_pos hR
  have hrlt : r < 1 := CD005Envelope.poleRz_lt_one hR
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hbasepos : 0 < 1 - ((1 + r) / 2) ^ 2 := by
    have h1 : (1 + r) / 2 < 1 := by linarith
    have h2 : 0 < (1 + r) / 2 := by linarith
    nlinarith
  have hC0pos : 0 < C0 := one_div_pos.mpr hbasepos
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmsqrtpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hR1pos : 0 < R + 1 := by linarith
  -- interval endpoints
  set a := r - δ with ha
  set b := r + δ with hb
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have ha_gt : -1 < a := by
    have : a = (3 * r - 1) / 2 := by dsimp [a, δ]; ring
    linarith
  have hb_lt : b < 1 := by
    have : b = (1 + r) / 2 := by dsimp [b, δ]; ring
    linarith
  -- integrand of the pole Legendre identity
  set F : ℝ → ℝ := fun z => (1 - z ^ 2) ^ m * ((R - z) ^ (m + 1))⁻¹ with hF
  have hFpos : ∀ z : ℝ, -1 < z → z < 1 → 0 < F z := by
    intro z hz1 hz2
    dsimp [F]
    have h1 : 0 < 1 - z ^ 2 := by nlinarith
    have h2 : 0 < R - z := by linarith
    exact mul_pos (pow_pos h1 m) (inv_pos.mpr (pow_pos h2 (m + 1)))
  have hFnonneg_full : ∀ z ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ F z := by
    intro z hz
    dsimp [F]
    have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have h2 : 0 < R - z := by linarith [hz.2, hR]
    exact mul_nonneg (pow_nonneg h1 m) (inv_nonneg.mpr (pow_pos h2 (m + 1)).le)
  have hFcont : ContinuousOn F (Set.Icc (-1 : ℝ) 1) := by
    dsimp [F]
    apply ContinuousOn.mul
    · exact ((continuous_const.sub (continuous_id.pow 2)).pow m).continuousOn
    · apply ContinuousOn.inv₀
      · exact ((continuous_const.sub continuous_id).pow (m + 1)).continuousOn
      · intro z hz
        have h2 : 0 < R - z := by linarith [hz.2, hR]
        exact pow_ne_zero (m + 1) h2.ne'
  have hFint : IntervalIntegrable F volume (-1) 1 := by
    simpa using hFcont.intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1)
  -- outer interval monotonicity
  have houter : (∫ z in a..b, F z) ≤ ∫ z in (-1 : ℝ)..1, F z := by
    apply intervalIntegral.integral_mono_interval (c := (-1 : ℝ)) (d := 1)
    · linarith
    · exact hab
    · linarith
    · have hae : ∀ᵐ z ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)), (0 : ℝ) ≤ F z := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall (fun z hz =>
          hFnonneg_full z ⟨le_of_lt hz.1, hz.2⟩)
      exact hae
    · exact hFint
  -- pointwise lower bound on [a,b]
  have hpoint : ∀ z ∈ Set.Icc a b,
      (2 * r) ^ m * Real.exp (-(m : ℝ) * C0 * (z - r) ^ 2) / (R + 1) ≤ F z := by
    intro z hz
    have hzr_abs : |z - r| ≤ δ := by
      rw [abs_le]
      constructor <;> dsimp [a, b] at hz <;> linarith [hz.1, hz.2]
    have hratio := pole_ibp_ratio_ge_exp (R := R) (t := z) hR (by simpa [hrpos.ne'] using hzr_abs)
    -- hratio after unfolding lets
    have hratio2 : (1 - z ^ 2) / (R - z) ≥
        2 * r * Real.exp (-C0 * (z - r) ^ 2) := hratio
    have hz_gt : -1 < z := lt_of_lt_of_le ha_gt hz.1
    have hz_lt : z < 1 := lt_of_le_of_lt hz.2 hb_lt
    have hRzpos : 0 < R - z := by linarith
    have hratio_pos : 0 < (1 - z ^ 2) / (R - z) := by
      have h1 : 0 < 1 - z ^ 2 := by nlinarith
      exact div_pos h1 hRzpos
    have hpow : ((2 * r * Real.exp (-C0 * (z - r) ^ 2)) ^ m) ≤
        ((1 - z ^ 2) / (R - z)) ^ m :=
      pow_le_pow_left₀ (by positivity) hratio2 m
    have hexp_pow : (Real.exp (-C0 * (z - r) ^ 2)) ^ m =
        Real.exp (-(m : ℝ) * C0 * (z - r) ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hpow' : (2 * r) ^ m * Real.exp (-(m : ℝ) * C0 * (z - r) ^ 2) ≤
        ((1 - z ^ 2) / (R - z)) ^ m := by
      have := hpow
      rw [mul_pow, hexp_pow] at this
      exact this
    have hinv : 1 / (R + 1) ≤ 1 / (R - z) := by
      apply one_div_le_one_div_of_le hRzpos
      linarith [hz_gt]
    have hF_eq : F z = ((1 - z ^ 2) / (R - z)) ^ m * (R - z)⁻¹ := by
      dsimp [F]
      rw [div_pow]
      field_simp [hRzpos.ne']
      ring
    calc (2 * r) ^ m * Real.exp (-(m : ℝ) * C0 * (z - r) ^ 2) / (R + 1)
        = ((2 * r) ^ m * Real.exp (-(m : ℝ) * C0 * (z - r) ^ 2)) * (1 / (R + 1)) := by
          ring
      _ ≤ ((1 - z ^ 2) / (R - z)) ^ m * (1 / (R - z)) := by
          apply mul_le_mul hpow' hinv (by positivity) (by positivity)
      _ = F z := by rw [hF_eq]; rw [one_div]
  -- integrate pointwise bound
  set G : ℝ → ℝ := fun z =>
      (2 * r) ^ m * Real.exp (-(m : ℝ) * C0 * (z - r) ^ 2) / (R + 1)
  have hGcont : ContinuousOn G (Set.Icc a b) := by
    dsimp [G]
    apply ContinuousOn.div
    · apply ContinuousOn.mul continuousOn_const
      apply Real.continuous_exp.comp ?_ |>.continuousOn
      fun_prop
    · exact continuousOn_const
    · intro z _; exact hR1pos.ne'
  have hGint : IntervalIntegrable G volume a b := by
    have hcont : ContinuousOn G (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]; exact hGcont
    simpa using hcont.intervalIntegrable (μ := volume) (a := a) (b := b)
  have hFint_ab : IntervalIntegrable F volume a b := by
    have hcont : ContinuousOn F (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hFcont.mono (by
        intro z hz
        exact ⟨by linarith [ha_gt, hz.1], by linarith [hb_lt, hz.2]⟩)
    simpa using hcont.intervalIntegrable (μ := volume) (a := a) (b := b)
  have hinner : (∫ z in a..b, G z) ≤ ∫ z in a..b, F z := by
    refine intervalIntegral.integral_mono_on (μ := volume) (a := a) (b := b)
      (f := G) (g := F) hab ?_ ?_ ?_
    · exact hGint
    · exact hFint_ab
    · intro z hz; exact hpoint z hz
  -- evaluate the G integral
  have hGint_eq : (∫ z in a..b, G z) =
      ((2 * r) ^ m / (R + 1)) *
        ∫ u in (-δ)..δ, Real.exp (-((m : ℝ) * C0) * u ^ 2) := by
    have hpull : ∀ z : ℝ, G z = ((2 * r) ^ m / (R + 1)) *
        Real.exp (-((m : ℝ) * C0) * (z - r) ^ 2) := by
      intro z
      dsimp [G]
      rw [show -(m : ℝ) * C0 * (z - r) ^ 2 = -((m : ℝ) * C0) * (z - r) ^ 2 by ring]
      ring
    have hcongr : (∫ z in a..b, G z) = ∫ z in a..b,
        ((2 * r) ^ m / (R + 1)) *
          Real.exp (-((m : ℝ) * C0) * (z - r) ^ 2) := by
      apply intervalIntegral.integral_congr
      intro z _
      exact hpull z
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hshift_int : (∫ z in a..b, Real.exp (-((m : ℝ) * C0) * (z - r) ^ 2)) =
        ∫ u in (-δ)..δ, Real.exp (-((m : ℝ) * C0) * u ^ 2) := by
      have hshift_fun : (fun z : ℝ => Real.exp (-((m : ℝ) * C0) * (z - r) ^ 2)) =
          fun z : ℝ => (fun u : ℝ => Real.exp (-((m : ℝ) * C0) * u ^ 2)) ((-r) + z) := by
        funext z
        congr 2
        ring
      rw [hshift_fun, intervalIntegral.integral_comp_add_left
        (f := fun u : ℝ => Real.exp (-((m : ℝ) * C0) * u ^ 2)) (d := -r)]
      have ha' : -r + a = -δ := by dsimp [a, δ]; ring
      have hb' : -r + b = δ := by dsimp [b, δ]; ring
      rw [ha', hb']
    rw [hshift_int]
  have hexp_int := integral_exp_neg_sq_lower (a := (m : ℝ) * C0) (δ := δ)
    (by positivity) hδpos
  have hsqrt_mul : Real.sqrt ((m : ℝ) * C0) =
      Real.sqrt (m : ℝ) * Real.sqrt C0 := Real.sqrt_mul (by positivity) C0
  have hsm1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    simpa using Real.sqrt_le_sqrt this
  have hmin_ineq : (1 / Real.sqrt (m : ℝ)) * min δ (1 / Real.sqrt C0) ≤
      min δ (1 / Real.sqrt ((m : ℝ) * C0)) := by
    rw [hsqrt_mul]
    have hpos : 0 ≤ (1 / Real.sqrt (m : ℝ)) := by positivity
    apply le_min
    · have hle := min_le_left δ (1 / Real.sqrt C0)
      have hmul := mul_le_mul_of_nonneg_left hle hpos
      have hinv : (1 / Real.sqrt (m : ℝ)) ≤ 1 := by
        rw [div_le_one hmsqrtpos]; exact hsm1
      have hδ := mul_le_of_le_one_left hδpos.le hinv
      linarith
    · have hle := min_le_right δ (1 / Real.sqrt C0)
      have hmul := mul_le_mul_of_nonneg_left hle hpos
      have heq : (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt C0) =
          1 / (Real.sqrt (m : ℝ) * Real.sqrt C0) := by
        field_simp
      linarith
  have hI_lower : (∫ z in a..b, G z) ≥
      (2 * r) ^ m / (R + 1) * (2 * Real.exp (-1) * min δ (1 / Real.sqrt C0)) /
        Real.sqrt (m : ℝ) := by
    calc (∫ z in a..b, G z)
        = ((2 * r) ^ m / (R + 1)) *
            ∫ u in (-δ)..δ, Real.exp (-((m : ℝ) * C0) * u ^ 2) := hGint_eq
      _ ≥ ((2 * r) ^ m / (R + 1)) *
            (2 * Real.exp (-1) * min δ (1 / Real.sqrt ((m : ℝ) * C0))) := by
          apply mul_le_mul_of_nonneg_left hexp_int (by positivity)
      _ ≥ ((2 * r) ^ m / (R + 1)) *
            (2 * Real.exp (-1) *
              ((1 / Real.sqrt (m : ℝ)) * min δ (1 / Real.sqrt C0))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left hmin_ineq (by positivity)
      _ = (2 * r) ^ m / (R + 1) * (2 * Real.exp (-1) * min δ (1 / Real.sqrt C0)) /
            Real.sqrt (m : ℝ) := by
          have hsmne : Real.sqrt (m : ℝ) ≠ 0 := hmsqrtpos.ne'
          field_simp [hsmne]
  have hleg := leg_integral_eq_fpoly hR m
  rw [hleg]
  have hI : (∫ z in a..b, G z) ≤ ∫ z in (-1 : ℝ)..1, F z := le_trans hinner houter
  have hfinal := le_trans hI_lower hI
  calc (2 * Real.exp (-1) / (R + 1) * min δ (1 / Real.sqrt C0)) * r ^ m /
        Real.sqrt (m : ℝ)
      = (1 / (2 : ℝ) ^ m) *
          ((2 * r) ^ m / (R + 1) *
            (2 * Real.exp (-1) * min δ (1 / Real.sqrt C0)) / Real.sqrt (m : ℝ)) := by
        have h2 : ((2 * r) ^ m) = (2 : ℝ) ^ m * r ^ m := by rw [← mul_pow]
        rw [h2]
        field_simp [hmsqrtpos.ne', (by positivity : (2 : ℝ) ^ m ≠ 0)]
    _ ≤ (1 / (2 : ℝ) ^ m) * ∫ z in (-1 : ℝ)..1, F z := by
        apply mul_le_mul_of_nonneg_left hfinal (by positivity)

#print axioms CD005ScalarEnvelope.ibp_fpoly_aux
#print axioms CD005ScalarEnvelope.leg_integral_eq_fpoly
#print axioms CD005ScalarEnvelope.pole_ibp_ratio_ge_exp
#print axioms CD005ScalarEnvelope.integral_exp_neg_sq_lower
#print axioms CD005ScalarEnvelope.pole_legendre_lower

end CD005ScalarEnvelope

namespace CD005ScalarEnvelope

lemma eight_mul_sin_pi_div_eight_mul_le_sin_pi_mul {s : ℝ} (hs0 : 0 ≤ s) (hs8 : s ≤ 1 / 8) :
    8 * s * Real.sin (Real.pi / 8) ≤ Real.sin (Real.pi * s) := by
  have ht0 : 0 ≤ 8 * s := by linarith
  have ht1 : 8 * s ≤ 1 := by linarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hmem1 : (Real.pi / 8) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · linarith [Real.two_le_pi]
  have h := strictConcaveOn_sin_Icc.concaveOn.2 hmem0 hmem1
    (show (0 : ℝ) ≤ 1 - 8 * s by linarith) ht0 (by ring : (1 - 8 * s) + 8 * s = 1)
  have harg : (1 - 8 * s) • (0 : ℝ) + (8 * s) • (Real.pi / 8) = s * Real.pi := by
    simp [smul_eq_mul]
    ring
  rw [harg] at h
  have hsimp : (1 - 8 * s) • Real.sin 0 + (8 * s) • Real.sin (Real.pi / 8) =
      8 * s * Real.sin (Real.pi / 8) := by
    simp [smul_eq_mul]
  rw [hsimp] at h
  rwa [mul_comm s Real.pi] at h

lemma cos_pi_div_eight_upper : Real.cos (Real.pi / 8) < 93 / 100 := by
  obtain ⟨hsin_lo, _⟩ := sin_pi_div_eight_bounds
  have hcos_pos := cos_pi_div_eight_lower
  have hsq : Real.cos (Real.pi / 8) ^ 2 + Real.sin (Real.pi / 8) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (Real.pi / 8)
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / 8) := by linarith
  nlinarith [hsin_lo, hcos_pos, hsq, sq_nonneg (Real.cos (Real.pi / 8))]

lemma zScale_window_bound {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    (19133 / 625000 : ℝ) ≤ zScale s ∧ zScale s ≤ 1 / 20 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hs.2) (by norm_num)
  obtain ⟨hsin8_lo, hsin8_hi⟩ := sin_pi_div_eight_bounds
  obtain ⟨_, hsinθ_hi, _⟩ := sin_cos_pi_mul_window_crude hs
  have hslo : (53 / 2000 : ℝ) ≤ s := by
    have := hs.1; norm_num [sLo] at this; linarith
  have hsin8_pos : 0 < Real.sin (Real.pi / 8) := by linarith
  have hsinθ_nonneg : 0 ≤ Real.sin (Real.pi * s) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [hs8, Real.two_le_pi])
  unfold zScale
  constructor
  · have hlow := eight_mul_sin_pi_div_eight_mul_le_sin_pi_mul hs0.le hs8.le
    have hsinθ_ge : 8 * (53 / 2000) * (19 / 50) ≤ Real.sin (Real.pi * s) := by
      have h3 : (8 * (53 / 2000) : ℝ) ≤ 8 * s := by linarith
      have h4 : 0 ≤ Real.sin (Real.pi / 8) := hsin8_pos.le
      have h6 : (19 / 50 : ℝ) ≤ Real.sin (Real.pi / 8) := le_of_lt hsin8_lo
      have h7 : (8 * (53 / 2000) : ℝ) * (19 / 50) ≤
          8 * s * Real.sin (Real.pi / 8) := by
        apply mul_le_mul h3 h6 (by norm_num) (by linarith)
      linarith [hlow]
    have h1 : (19 / 50 : ℝ) * (8 * (53 / 2000) * (19 / 50)) ≤
        Real.sin (Real.pi / 8) * Real.sin (Real.pi * s) := by
      apply mul_le_mul (le_of_lt hsin8_lo) hsinθ_ge (by positivity) hsin8_pos.le
    norm_num at h1 ⊢
    linarith
  · have h1 : Real.sin (Real.pi / 8) * Real.sin (Real.pi * s) ≤ (2 / 5) * (1 / 8) := by
      apply mul_le_mul hsin8_hi.le hsinθ_hi hsinθ_nonneg (by norm_num)
    linarith

lemma xMid_window_bound {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    (2921 / 3200 : ℝ) ≤ xMid s ∧ xMid s ≤ 93 / 100 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hs.2) (by norm_num)
  have hcos_low := cos_pi_div_eight_lower
  have hcos_up := cos_pi_div_eight_upper
  obtain ⟨_, _, hcosθ_low⟩ := sin_cos_pi_mul_window_crude hs
  have hcosθ_pos : 0 < Real.cos (Real.pi * s) := by linarith
  have hcosθ_le_one : Real.cos (Real.pi * s) ≤ 1 := Real.cos_le_one _
  unfold xMid
  constructor
  · calc (2921 / 3200 : ℝ) = (23 / 25) * (127 / 128) := by norm_num
      _ ≤ Real.cos (Real.pi / 8) * Real.cos (Real.pi * s) := by
          apply mul_le_mul (le_of_lt hcos_low) hcosθ_low (by linarith) (by linarith)
  · calc Real.cos (Real.pi / 8) * Real.cos (Real.pi * s)
        ≤ (93 / 100) * 1 := by
          apply mul_le_mul hcos_up.le hcosθ_le_one hcosθ_pos.le (by norm_num)
      _ = 93 / 100 := by norm_num

lemma R_window_lt_three {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) : R s < 3 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hs.2) (by norm_num)
  obtain ⟨hzlo, hzhi⟩ := zScale_window_bound hs
  obtain ⟨hxlo, hxhi⟩ := xMid_window_bound hs
  have hzpos : 0 < zScale s := zScale_pos hs0 hs8
  rw [R_eq_scalarR]
  apply (div_lt_iff₀ hzpos).2
  have hnum : 1 - xMid s ≤ 279 / 3200 := by linarith
  have hden : (3 : ℝ) * (19133 / 625000 : ℝ) ≤ 3 * zScale s := by linarith
  have hcheck : 279 / 3200 < 3 * (19133 / 625000 : ℝ) := by norm_num
  nlinarith

lemma R_window_gt_five_fourths {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) : (5 / 4 : ℝ) < R s := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hs.2) (by norm_num)
  obtain ⟨hzlo, hzhi⟩ := zScale_window_bound hs
  obtain ⟨hxlo, hxhi⟩ := xMid_window_bound hs
  have hzpos : 0 < zScale s := zScale_pos hs0 hs8
  have hR : R s * zScale s = 1 - xMid s := by
    rw [R_eq_scalarR]; field_simp [hzpos.ne']
  have hRpos : 0 < R s := R_gt_one hs0 hs8 |> lt_trans (by norm_num)
  have hnum_gt : (7 / 100 : ℝ) ≤ 1 - xMid s := by linarith
  have hden_le : zScale s ≤ 1 / 20 := hzhi
  have hthis : R s * zScale s ≤ R s * (1 / 20) :=
    mul_le_mul_of_nonneg_left hden_le hRpos.le
  have hRge : (7 / 100 : ℝ) ≤ R s * (1 / 20) := by linarith [hR, hnum_gt, hthis]
  linarith [hRge]

lemma poleRz_window_gt_one_sixth {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    (1 / 6 : ℝ) < CD005Envelope.poleRz (R s) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hs.2) (by norm_num)
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  have hR3 : R s < 3 := R_window_lt_three hs
  set r := CD005Envelope.poleRz (R s) with hr
  have hrpos : 0 < r := CD005Envelope.poleRz_pos hR1
  have hrlt : r < 1 := CD005Envelope.poleRz_lt_one hR1
  have hRval : R s = (1 + r ^ 2) / (2 * r) := CD005Envelope.rho_eq_of_poleRz hR1
  by_contra hle
  have hle' : r ≤ 1 / 6 := le_of_not_gt hle
  have hinv : 3 ≤ 1 / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hdecomp : (1 + r ^ 2) / (2 * r) = 1 / (2 * r) + r / 2 := by
    field_simp [hrpos.ne']
  have hRge : (3 : ℝ) ≤ R s := by
    calc (3 : ℝ) ≤ 1 / (2 * r) := hinv
      _ ≤ 1 / (2 * r) + r / 2 := by
        have hr2 : 0 ≤ r / 2 := by positivity
        linarith
      _ = (1 + r ^ 2) / (2 * r) := hdecomp.symm
      _ = R s := hRval.symm
  linarith

lemma poleRz_window_lt_half {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    CD005Envelope.poleRz (R s) < 1 / 2 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hs.2) (by norm_num)
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  have hRgt : (5 / 4 : ℝ) < R s := R_window_gt_five_fourths hs
  set r := CD005Envelope.poleRz (R s) with hr
  have hrpos : 0 < r := CD005Envelope.poleRz_pos hR1
  have hrlt : r < 1 := CD005Envelope.poleRz_lt_one hR1
  have hRval : R s = (1 + r ^ 2) / (2 * r) := CD005Envelope.rho_eq_of_poleRz hR1
  by_contra hge
  have hge' : 1 / 2 ≤ r := le_of_not_gt hge
  have hbound : R s ≤ 5 / 4 := by
    rw [hRval]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hge', hrlt]
  linarith

end CD005ScalarEnvelope

namespace CD005ScalarEnvelope

lemma intervalIntegral_leg_mul_poly_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ m - 1) :
    ∫ z in (-1 : ℝ)..1, (CD005Legendre.leg m).eval z * P.eval z = 0 := by
  have h := intPoly_leg_mul_poly_eq_zero (m - 1) P hP
  have hsub : m - 1 + 1 = m := by omega
  rw [hsub] at h
  have hcongr : ∫ z in (-1 : ℝ)..1, (CD005Legendre.leg m).eval z * P.eval z =
      ∫ z in (-1 : ℝ)..1, (CD005Legendre.leg m * P).eval z := by
    apply intervalIntegral.integral_congr
    intro z _
    show Polynomial.eval z (CD005Legendre.leg m) * Polynomial.eval z P =
      Polynomial.eval z (CD005Legendre.leg m * P)
    rw [Polynomial.eval_mul]
  rw [hcongr, ← CD005Legendre.intPoly]
  exact h

lemma sqrt_nat_le_seven_sixth_pow {m : ℕ} (hm : 12 ≤ m) :
    Real.sqrt (m : ℝ) ≤ (7 / 6 : ℝ) ^ m := by
  let P : ℕ → Prop := fun m => Real.sqrt (m : ℝ) ≤ (7 / 6 : ℝ) ^ m
  have hbase : P 12 := by
    dsimp [P]
    have h1 : 0 ≤ Real.sqrt (12 : ℝ) := Real.sqrt_nonneg _
    have h2 : 0 ≤ (7 / 6 : ℝ) ^ 12 := by positivity
    have hsq : (Real.sqrt (12 : ℝ)) ^ 2 ≤ ((7 / 6 : ℝ) ^ 12) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hstep : ∀ m : ℕ, 12 ≤ m → P m → P (m + 1) := by
    intro m hm ih
    dsimp [P] at ih ⊢
    have hpos : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    have hsqle : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ (7 / 6 : ℝ) * Real.sqrt (m : ℝ) := by
      have h1 : 0 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
      have h2 : 0 ≤ (7 / 6 : ℝ) * Real.sqrt (m : ℝ) := by positivity
      have hsq1 : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 = (m : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hsq2 : ((7 / 6 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 =
          (49 / 36) * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hsq_le : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
          ((7 / 6 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
        rw [hsq1, hsq2]
        have hm12 : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      nlinarith [hsq_le, h1, h2]
    calc Real.sqrt ((m + 1 : ℕ) : ℝ)
        ≤ (7 / 6 : ℝ) * Real.sqrt (m : ℝ) := hsqle
      _ ≤ (7 / 6 : ℝ) * (7 / 6 : ℝ) ^ m := by
          apply mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (7 / 6 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  exact Nat.le_induction (m := 12) hbase hstep m hm

end CD005ScalarEnvelope

namespace CD005ScalarEnvelope

lemma remainder_legendre_bound {s : ℝ} (hsW : s ∈ Set.Icc sLo sHi) {m : ℕ} (hm : 1 ≤ m) :
    |∫ z in (-1 : ℝ)..1,
        (CD005Legendre.leg m).eval z *
          (target s z - (3072 / zScale s) / (R s - z))| ≤
      28000 * (3 / 28 : ℝ) ^ m := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hsW.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hsW.2) (by norm_num)
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  have hzs : 0 < zScale s := zScale_pos hs0 hs8
  set H : ℝ := 3072 / zScale s with hHdef
  set E : ℝ → ℝ := fun z => target s z - H / (R s - z) - (Qg s m).eval z with hEdef
  -- orthogonality
  have horth := intervalIntegral_leg_mul_poly_eq_zero (m := m) hm (Qg s m)
    (Qg_natDegree_le s m hm)
  -- integrability and splitting
  have hcontLeg : Continuous (fun z : ℝ => (CD005Legendre.leg m).eval z) :=
    (CD005Legendre.leg m).continuous
  have hdenH : ContinuousOn (fun z : ℝ => R s - z) (Set.Icc (-1) 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hcontH : ContinuousOn (fun z : ℝ => H / (R s - z)) (Set.Icc (-1) 1) :=
    (continuousOn_const (c := H)).div hdenH (fun z hz => by
      have hpos : 0 < R s - z := by linarith [hz.2, hR1]
      exact hpos.ne')
  have hcontTarget : ContinuousOn (fun z : ℝ => target s z) (Set.Icc (-1) 1) :=
    continuousOn_target hs0 hs8
  have hcontQg : ContinuousOn (fun z : ℝ => (Qg s m).eval z) (Set.Icc (-1) 1) :=
    (Qg s m).continuous.continuousOn
  have hcontE : ContinuousOn E (Set.Icc (-1) 1) :=
    (hcontTarget.sub hcontH).sub hcontQg
  have hcontLegE : ContinuousOn
      (fun z : ℝ => (CD005Legendre.leg m).eval z * E z) (Set.Icc (-1) 1) :=
    hcontLeg.continuousOn.mul hcontE
  have hcontLegQg : ContinuousOn
      (fun z : ℝ => (CD005Legendre.leg m).eval z * (Qg s m).eval z) (Set.Icc (-1) 1) :=
    hcontLeg.continuousOn.mul hcontQg
  have hcontDiff : ContinuousOn
      (fun z : ℝ => (CD005Legendre.leg m).eval z *
        (target s z - H / (R s - z))) (Set.Icc (-1) 1) :=
    hcontLeg.continuousOn.mul (hcontTarget.sub hcontH)
  have hsplit : ∫ z in (-1 : ℝ)..1,
        (CD005Legendre.leg m).eval z *
          (target s z - H / (R s - z)) =
      ∫ z in (-1 : ℝ)..1, (CD005Legendre.leg m).eval z * E z := by
    have hpt : (fun z : ℝ => (CD005Legendre.leg m).eval z *
          (target s z - H / (R s - z))) =
        fun z => (CD005Legendre.leg m).eval z * E z +
          (CD005Legendre.leg m).eval z * (Qg s m).eval z := by
      funext z; dsimp [E]; ring
    rw [hpt, intervalIntegral.integral_add
      (by simpa [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using
        hcontLegE.intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1))
      (by simpa [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using
        hcontLegQg.intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1))]
    rw [show ∫ z in (-1 : ℝ)..1, (CD005Legendre.leg m).eval z * (Qg s m).eval z = 0
      from horth]
    simp
  -- bound E
  have htrans : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |target s z - (3072 / zScale s) / (R s - z) - (Qg s m).eval z| ≤
        (2 * 8750 / (7 / 5 : ℝ)) / (1 - yBandMax s / (7 / 5 : ℝ)) *
          (yBandMax s / (7 / 5 : ℝ)) ^ m :=
    fun z hz => target_transport_band_bound_8750 s hs0 hs8 m hm hz
  set B : ℝ := yBandMax s / (7 / 5 : ℝ) with hBdef
  have hB_lt : B < 3 / 28 := by
    have hy := yBandMax_window_crude hsW
    dsimp [B]
    have hdiv := div_lt_div_of_pos_right hy (by norm_num : (0 : ℝ) < 7 / 5)
    have hcalc : (3 / 20 : ℝ) / (7 / 5) = 3 / 28 := by norm_num
    rwa [hcalc] at hdiv
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    apply div_nonneg
    · have hy := yBandMax_window_crude hsW
      have hypos : 0 < yBandMax s := by
        unfold yBandMax
        exact mul_pos hzs (by linarith)
      linarith
    · norm_num
  have hCerr_le : (2 * 8750 / (7 / 5 : ℝ)) / (1 - B) ≤ 14000 := by
    have hnum : (2 * 8750 / (7 / 5 : ℝ)) = 12500 := by norm_num
    have h1B : 0 < 1 - B := by linarith
    rw [hnum, div_le_iff₀ h1B]
    nlinarith [hB_lt]
  have hE_bound : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |E z| ≤ 14000 * (3 / 28 : ℝ) ^ m := by
    intro z hz
    have h1 := htrans z hz
    have hBpow : B ^ m ≤ (3 / 28 : ℝ) ^ m :=
      pow_le_pow_left₀ hB_nonneg hB_lt.le m
    have hEeq : E z = target s z - (3072 / zScale s) / (R s - z) -
        (Qg s m).eval z := rfl
    have hCnonneg : 0 ≤ (2 * 8750 / (7 / 5 : ℝ)) / (1 - B) := by
      apply div_nonneg (by norm_num)
      linarith
    have hBm_nonneg : 0 ≤ B ^ m := pow_nonneg hB_nonneg m
    calc |E z| = |target s z - (3072 / zScale s) / (R s - z) -
            (Qg s m).eval z| := by rw [hEeq]
      _ ≤ (2 * 8750 / (7 / 5 : ℝ)) / (1 - B) * B ^ m := by
          simpa [B, H] using h1
      _ ≤ 14000 * (3 / 28 : ℝ) ^ m := by
          have hc := mul_le_mul hCerr_le hBpow hBm_nonneg (by norm_num)
          linarith
  -- integral absolute bound
  have hEint : IntervalIntegrable (fun z : ℝ =>
      (CD005Legendre.leg m).eval z * E z) volume (-1) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using
      hcontLegE.intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1)
  have habs_int : |∫ z in (-1 : ℝ)..1, (CD005Legendre.leg m).eval z * E z| ≤
      ∫ z in (-1 : ℝ)..1, |(CD005Legendre.leg m).eval z * E z| :=
    intervalIntegral.abs_integral_le_integral_abs (a := (-1 : ℝ)) (b := 1)
      (f := fun z => (CD005Legendre.leg m).eval z * E z) (by norm_num)
  have habs_cont : ContinuousOn (fun z : ℝ =>
      |(CD005Legendre.leg m).eval z * E z|) (Set.Icc (-1) 1) := hcontLegE.abs
  have habs_int' : IntervalIntegrable (fun z : ℝ =>
      |(CD005Legendre.leg m).eval z * E z|) volume (-1) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using
      habs_cont.intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1)
  have hmono : (∫ z in (-1 : ℝ)..1, |(CD005Legendre.leg m).eval z * E z|) ≤
      ∫ _z in (-1 : ℝ)..1, (14000 * (3 / 28 : ℝ) ^ m) := by
    refine intervalIntegral.integral_mono_on (μ := volume) (a := (-1 : ℝ)) (b := 1)
      (f := fun z : ℝ => |(CD005Legendre.leg m).eval z * E z|)
      (g := fun _z : ℝ => 14000 * (3 / 28 : ℝ) ^ m) (by norm_num) ?_ ?_ ?_
    · exact habs_int'
    · exact intervalIntegrable_const
    · intro z hz
      have hlegle := CD005Legendre.abs_leg_eval_le_one m hz
      rw [abs_mul]
      have hE := hE_bound z hz
      have hle : |(CD005Legendre.leg m).eval z| * |E z| ≤ 1 * (14000 * (3 / 28 : ℝ) ^ m) :=
        mul_le_mul hlegle hE (abs_nonneg _) (by norm_num)
      simpa using hle
  have hconst_int : (∫ _z in (-1 : ℝ)..1, (14000 * (3 / 28 : ℝ) ^ m)) =
      28000 * (3 / 28 : ℝ) ^ m := by
    rw [intervalIntegral.integral_const]
    ring
  rw [hsplit]
  calc |∫ z in (-1 : ℝ)..1, (CD005Legendre.leg m).eval z * E z|
      ≤ ∫ z in (-1 : ℝ)..1, |(CD005Legendre.leg m).eval z * E z| := habs_int
    _ ≤ ∫ _z in (-1 : ℝ)..1, (14000 * (3 / 28 : ℝ) ^ m) := hmono
    _ = 28000 * (3 / 28 : ℝ) ^ m := hconst_int

end CD005ScalarEnvelope

namespace CD005ScalarEnvelope

lemma exp_one_lt_three_local : Real.exp 1 < 3 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  rw [abs_le] at h
  have hsum : (∑ m ∈ Finset.range 5, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 65 / 24 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  nlinarith [h.2]

lemma target_legendre_constants {s : ℝ} (hsW : s ∈ Set.Icc sLo sHi) :
    2500 ≤ (3072 / zScale s) *
      (2 * Real.exp (-1) / (R s + 1) *
        min ((1 - CD005Envelope.poleRz (R s)) / 2)
          (1 / Real.sqrt (1 / (1 - ((1 + CD005Envelope.poleRz (R s)) / 2) ^ 2)))) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hsW.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hsW.2) (by norm_num)
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  have hR3 : R s < 3 := R_window_lt_three hsW
  have hzs : 0 < zScale s := zScale_pos hs0 hs8
  have hzle : zScale s ≤ 1 / 20 := (zScale_window_bound hsW).2
  set r : ℝ := CD005Envelope.poleRz (R s) with hr
  have hrpos : 0 < r := CD005Envelope.poleRz_pos hR1
  have hr_lt_half : r < 1 / 2 := poleRz_window_lt_half hsW
  set H : ℝ := 3072 / zScale s with hH
  have hHpos : 0 < H := by dsimp [H]; positivity
  have hH_ge : (61440 : ℝ) ≤ H := by
    dsimp [H]
    rw [le_div_iff₀ hzs]
    nlinarith [hzle]
  let δ : ℝ := (1 - r) / 2
  let C0 : ℝ := 1 / (1 - ((1 + r) / 2) ^ 2)
  let cpole : ℝ := 2 * Real.exp (-1) / (R s + 1) * min δ (1 / Real.sqrt C0)
  have hbasepos : (7 / 16 : ℝ) < 1 - ((1 + r) / 2) ^ 2 := by
    have hr0 := hrpos
    nlinarith
  have hC0pos : 0 < C0 := by
    dsimp [C0]; apply one_div_pos.mpr; linarith
  have hC0_lt : C0 < 16 := by
    dsimp [C0]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hsqrtC0_lt : Real.sqrt C0 < 4 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4)]
    rw [show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact hC0_lt
  have hsqrtC0pos : 0 < Real.sqrt C0 := Real.sqrt_pos.mpr hC0pos
  have hinvsqrt_gt : (1 / 4 : ℝ) < 1 / Real.sqrt C0 := by
    have := one_div_lt_one_div_of_lt hsqrtC0pos hsqrtC0_lt
    norm_num at this ⊢
    exact this
  have hdelta_gt : (1 / 4 : ℝ) < δ := by
    dsimp [δ]; linarith
  have hmin_gt : (1 / 4 : ℝ) < min δ (1 / Real.sqrt C0) :=
    lt_min hdelta_gt hinvsqrt_gt
  have hcpole_ge : Real.exp (-1) / 8 ≤ cpole := by
    have hRpos1 : 0 < R s + 1 := by linarith
    have hRle4 : R s + 1 ≤ 4 := by linarith
    have hcoef : Real.exp (-1) / 2 ≤ 2 * Real.exp (-1) / (R s + 1) := by
      have h1 : 0 < 2 * Real.exp (-1) := by positivity
      have h2 : 1 / 4 ≤ 1 / (R s + 1) := by
        rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) hRpos1]
        nlinarith
      have := mul_le_mul_of_nonneg_left h2 h1.le
      have heq : 2 * Real.exp (-1) * (1 / 4) = Real.exp (-1) / 2 := by ring
      rw [heq] at this
      simpa [div_eq_mul_inv] using this
    have hcoefpos : 0 ≤ 2 * Real.exp (-1) / (R s + 1) := by positivity
    have hmul : (2 * Real.exp (-1) / (R s + 1)) * (1 / 4) ≤
        (2 * Real.exp (-1) / (R s + 1)) * min δ (1 / Real.sqrt C0) :=
      mul_le_mul_of_nonneg_left (le_of_lt hmin_gt) hcoefpos
    have hfirst : Real.exp (-1) / 8 ≤ (2 * Real.exp (-1) / (R s + 1)) * (1 / 4) := by
      nlinarith [hcoef]
    exact le_trans hfirst hmul
  have hexp_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    have he3 : Real.exp 1 < 3 := exp_one_lt_three_local
    have h := one_div_lt_one_div_of_lt (Real.exp_pos 1) he3
    simpa [Real.exp_neg, one_div] using h
  have hcp_ge_24 : (1 / 24 : ℝ) ≤ cpole := by
    nlinarith [hcpole_ge, hexp_gt]
  have hHc_ge : (2500 : ℝ) ≤ H * cpole := by
    have hmul := mul_le_mul hH_ge hcp_ge_24 (by norm_num) (by linarith)
    norm_num at hmul
    linarith
  simpa [H, cpole, δ, C0, r] using hHc_ge

lemma tail_numeric_core {r : ℝ} {m : ℕ} (hm : 12 ≤ m)
    (hrpos : 0 < r) (hrlt : r < 1) (hr_gt : (1 / 6 : ℝ) < r) :
    r ^ (m + 1) / Real.sqrt (m : ℝ) + 28000 * (3 / 28 : ℝ) ^ m ≤
      2500 * r ^ m / Real.sqrt (m : ℝ) := by
  have hsqrtmpos : 0 < Real.sqrt (m : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (show 0 < m by omega)
  have hrpowpos : 0 < r ^ m := pow_pos hrpos m
  have hbase_le : (3 / 28 : ℝ) / r ≤ 9 / 14 := by
    rw [div_le_iff₀ hrpos]
    nlinarith [hr_gt, hrpos]
  have hbase_nonneg : 0 ≤ (3 / 28 : ℝ) / r := by positivity
  have hpowbase : ((3 / 28 : ℝ) / r) ^ m ≤ (9 / 14 : ℝ) ^ m :=
    pow_le_pow_left₀ hbase_nonneg hbase_le m
  have hsqrtle := sqrt_nat_le_seven_sixth_pow hm
  have hprod : Real.sqrt (m : ℝ) * (9 / 14 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ m := by
    calc Real.sqrt (m : ℝ) * (9 / 14 : ℝ) ^ m
        ≤ (7 / 6 : ℝ) ^ m * (9 / 14 : ℝ) ^ m := by
          apply mul_le_mul_of_nonneg_right hsqrtle (by positivity)
      _ = (3 / 4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have hpow34 : (3 / 4 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ 12 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hsmall : 28000 * (Real.sqrt (m : ℝ) * ((3 / 28 : ℝ) / r) ^ m) ≤ 2000 := by
    have h1 : Real.sqrt (m : ℝ) * ((3 / 28 : ℝ) / r) ^ m ≤
        Real.sqrt (m : ℝ) * (9 / 14 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left hpowbase (Real.sqrt_nonneg _)
    have h2 : 28000 * (Real.sqrt (m : ℝ) * (9 / 14 : ℝ) ^ m) ≤
        28000 * (3 / 4 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    have h3 : 28000 * (3 / 4 : ℝ) ^ m ≤ 2000 := by
      have h12 : (3 / 4 : ℝ) ^ 12 ≤ 1 / 14 := by norm_num
      nlinarith [hpow34, h12]
    linarith
  have hratio : 28000 * Real.sqrt (m : ℝ) * (3 / 28 : ℝ) ^ m / r ^ m =
      28000 * (Real.sqrt (m : ℝ) * ((3 / 28 : ℝ) / r) ^ m) := by
    have hdp : (3 / 28 : ℝ) ^ m / r ^ m = ((3 / 28 : ℝ) / r) ^ m := by
      rw [div_pow ((3:ℝ)/28) r m]
    calc 28000 * Real.sqrt (m : ℝ) * (3 / 28 : ℝ) ^ m / r ^ m
        = 28000 * Real.sqrt (m : ℝ) * ((3 / 28 : ℝ) ^ m / r ^ m) := by ring
      _ = 28000 * Real.sqrt (m : ℝ) * ((3 / 28 : ℝ) / r) ^ m := by rw [hdp]
      _ = 28000 * (Real.sqrt (m : ℝ) * ((3 / 28 : ℝ) / r) ^ m) := by ring
  have hkey : r + 28000 * Real.sqrt (m : ℝ) * (3 / 28 : ℝ) ^ m / r ^ m ≤ 2500 := by
    rw [hratio]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hkey
    (by positivity : 0 ≤ r ^ m / Real.sqrt (m : ℝ))
  have hlhs : (r + 28000 * Real.sqrt (m : ℝ) * (3 / 28 : ℝ) ^ m / r ^ m) *
        (r ^ m / Real.sqrt (m : ℝ)) =
      r ^ (m + 1) / Real.sqrt (m : ℝ) + 28000 * (3 / 28 : ℝ) ^ m := by
    have hrne : r ≠ 0 := hrpos.ne'
    have hsqne : Real.sqrt (m : ℝ) ≠ 0 := hsqrtmpos.ne'
    field_simp [hrne, hrpowpos.ne', hsqne]
    ring
  have hrhs : 2500 * (r ^ m / Real.sqrt (m : ℝ)) =
      2500 * r ^ m / Real.sqrt (m : ℝ) := by ring
  rwa [hlhs, hrhs] at hmul

end CD005ScalarEnvelope
namespace CD005ScalarEnvelope

/-- Tail Legendre lower bound for the actual target: for every `m ≥ 12`, the
`m`-th Legendre coefficient dominates `r^(m+1)/sqrt m`. -/
theorem target_legendre_tail {s : ℝ} (hsW : s ∈ Set.Icc sLo sHi) {m : ℕ} (hm : 12 ≤ m) :
    (CD005Envelope.poleRz (R s)) ^ (m + 1) / Real.sqrt (m : ℝ) ≤
      |legTargetCoeff s m| := by
  have hm1 : 1 ≤ m := by omega
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hsW.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hsW.2) (by norm_num)
  have hR1 : 1 < R s := R_gt_one hs0 hs8
  have hzs : 0 < zScale s := zScale_pos hs0 hs8
  set r : ℝ := CD005Envelope.poleRz (R s) with hr
  have hrpos : 0 < r := CD005Envelope.poleRz_pos hR1
  have hrlt : r < 1 := CD005Envelope.poleRz_lt_one hR1
  have hr_gt : (1 / 6 : ℝ) < r := poleRz_window_gt_one_sixth hsW
  set H : ℝ := 3072 / zScale s with hH
  have hHpos : 0 < H := by dsimp [H]; positivity
  let δ : ℝ := (1 - r) / 2
  let C0 : ℝ := 1 / (1 - ((1 + r) / 2) ^ 2)
  let cpole : ℝ := 2 * Real.exp (-1) / (R s + 1) * min δ (1 / Real.sqrt C0)
  have hHc_ge : (2500 : ℝ) ≤ H * cpole := by
    have h := target_legendre_constants hsW
    simpa [H, cpole, δ, C0, r] using h
  have hpole := pole_legendre_lower hR1 (m := m) hm1
  have hpole' : cpole * r ^ m / Real.sqrt (m : ℝ) ≤
      ∫ z in (-1 : ℝ)..1, (CD005Legendre.leg m).eval z * (R s - z)⁻¹ := by
    simpa [cpole, δ, C0, r] using hpole
  set poleInt : ℝ := ∫ z in (-1 : ℝ)..1,
    (CD005Legendre.leg m).eval z * (R s - z)⁻¹ with hpoleInt
  have hmain : 2500 * r ^ m / Real.sqrt (m : ℝ) ≤ H * poleInt := by
    have hmul := mul_le_mul_of_nonneg_left hpole' hHpos.le
    have heq : H * (cpole * r ^ m / Real.sqrt (m : ℝ)) =
        (H * cpole) * (r ^ m / Real.sqrt (m : ℝ)) := by ring
    rw [heq] at hmul
    have hHc := mul_le_mul_of_nonneg_right hHc_ge
      (by positivity : 0 ≤ r ^ m / Real.sqrt (m : ℝ))
    have h2500 : 2500 * (r ^ m / Real.sqrt (m : ℝ)) =
        2500 * r ^ m / Real.sqrt (m : ℝ) := by ring
    rw [h2500] at hHc
    exact le_trans hHc hmul
  set Rint : ℝ := ∫ z in (-1 : ℝ)..1,
    (CD005Legendre.leg m).eval z *
      (target s z - (3072 / zScale s) / (R s - z)) with hRint
  have hrem_bound : |Rint| ≤ 28000 * (3 / 28 : ℝ) ^ m := by
    rw [hRint]
    exact remainder_legendre_bound hsW hm1
  have hcontLeg : Continuous (fun z : ℝ => (CD005Legendre.leg m).eval z) :=
    (CD005Legendre.leg m).continuous
  have hcontTarget : ContinuousOn (fun z : ℝ => target s z) (Set.Icc (-1) 1) :=
    continuousOn_target hs0 hs8
  have hcontHfun : ContinuousOn (fun z : ℝ => H / (R s - z)) (Set.Icc (-1) 1) := by
    have hden : ContinuousOn (fun z : ℝ => R s - z) (Set.Icc (-1) 1) :=
      (continuous_const.sub continuous_id).continuousOn
    exact (continuousOn_const (c := H)).div hden (fun z hz => by
      have hpos : 0 < R s - z := by linarith [hz.2, hR1]
      exact hpos.ne')
  have hcontR : ContinuousOn (fun z : ℝ => (CD005Legendre.leg m).eval z *
      (target s z - H / (R s - z))) (Set.Icc (-1) 1) :=
    hcontLeg.continuousOn.mul (hcontTarget.sub hcontHfun)
  have hcontPole : ContinuousOn (fun z : ℝ =>
      (CD005Legendre.leg m).eval z * (R s - z)⁻¹) (Set.Icc (-1) 1) := by
    have hden : ContinuousOn (fun z : ℝ => R s - z) (Set.Icc (-1) 1) :=
      (continuous_const.sub continuous_id).continuousOn
    exact hcontLeg.continuousOn.mul (ContinuousOn.inv₀ hden (fun z hz => by
      have hpos : 0 < R s - z := by linarith [hz.2, hR1]
      exact hpos.ne'))
  have hdecomp : legTargetCoeff s m = H * poleInt + Rint := by
    unfold legTargetCoeff
    have hpt : (fun z : ℝ => (CD005Legendre.leg m).eval z * target s z) =
        fun z => H * ((CD005Legendre.leg m).eval z * (R s - z)⁻¹) +
          (CD005Legendre.leg m).eval z * (target s z - H / (R s - z)) := by
      funext z
      simp only [div_eq_mul_inv]
      ring
    rw [hpt]
    have h1int : IntervalIntegrable (fun z : ℝ =>
        H * ((CD005Legendre.leg m).eval z * (R s - z)⁻¹)) volume (-1) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using
        (hcontPole.const_mul H).intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1)
    have h2int : IntervalIntegrable (fun z : ℝ =>
        (CD005Legendre.leg m).eval z * (target s z - H / (R s - z))) volume (-1) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using
        hcontR.intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1)
    rw [intervalIntegral.integral_add h1int h2int,
      intervalIntegral.integral_const_mul]
  have hfinal_ineq := tail_numeric_core (r := r) (m := m) hm hrpos hrlt hr_gt
  have htarget_ge : r ^ (m + 1) / Real.sqrt (m : ℝ) ≤ H * poleInt - |Rint| := by
    have hrem := hrem_bound
    have h1 : r ^ (m + 1) / Real.sqrt (m : ℝ) ≤
        2500 * r ^ m / Real.sqrt (m : ℝ) - |Rint| := by
      linarith [hfinal_ineq, hrem]
    linarith [hmain, h1]
  have habs_lower : H * poleInt - |Rint| ≤ |legTargetCoeff s m| := by
    rw [hdecomp]
    have h1 : -|Rint| ≤ Rint := neg_abs_le _
    have h2 : H * poleInt + Rint ≤ |H * poleInt + Rint| := le_abs_self _
    linarith
  exact htarget_ge.trans habs_lower

end CD005ScalarEnvelope

namespace CD005ScalarEnvelope

lemma log_analyticE_ge_of_leg_coeff {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {n B : ℕ} (hB : 1 ≤ B) {wmin : ℝ} (hwmin : 0 < wmin)
    (hwle : ∀ z ∈ Set.Icc (-1 : ℝ) 1, wmin ≤ weightedQ s z)
    {c₀ r : ℝ} (hc0 : 0 < c₀) (hrpos : 0 < r)
    (hcoef : c₀ * r ^ (n + 2) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      |legTargetCoeff s (n + 1)|) :
    Real.log c₀ + ((n : ℝ) + 2) * Real.log r + (1 / 2) * Real.log wmin ≤
      Real.log (analyticE s n B) := by
  have hn1pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simpa using this
  have hcoef_mult : c₀ * r ^ (n + 2) ≤
      |legTargetCoeff s (n + 1)| * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcoef hn1pos.le
    rw [div_mul_cancel₀ _ hn1pos.ne'] at this
    exact this
  have hpair := analyticE_ge_legTargetCoeff hs0 hs8 hB hwmin hwle (n := n) (B := B)
  have hsqrt_ineq : Real.sqrt wmin * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      Real.sqrt (wmin * (2 * (n : ℝ) + 3) / 2) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ wmin)]
    apply Real.sqrt_le_sqrt
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    push_cast
    nlinarith
  have hprod_le : c₀ * r ^ (n + 2) * Real.sqrt wmin ≤
      |legTargetCoeff s (n + 1)| * Real.sqrt (wmin * (2 * (n : ℝ) + 3) / 2) := by
    calc c₀ * r ^ (n + 2) * Real.sqrt wmin
        = (c₀ * r ^ (n + 2)) * Real.sqrt wmin := by ring
      _ ≤ (|legTargetCoeff s (n + 1)| * Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            Real.sqrt wmin := by
          apply mul_le_mul_of_nonneg_right hcoef_mult (Real.sqrt_nonneg _)
      _ = |legTargetCoeff s (n + 1)| *
            (Real.sqrt wmin * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by ring
      _ ≤ |legTargetCoeff s (n + 1)| *
            Real.sqrt (wmin * (2 * (n : ℝ) + 3) / 2) := by
          apply mul_le_mul_of_nonneg_left hsqrt_ineq (abs_nonneg _)
  have hAE_lower : c₀ * r ^ (n + 2) * Real.sqrt wmin ≤ analyticE s n B :=
    hprod_le.trans hpair
  have hprodpos : 0 < c₀ * r ^ (n + 2) * Real.sqrt wmin :=
    mul_pos (mul_pos hc0 (pow_pos hrpos _)) (Real.sqrt_pos.mpr hwmin)
  have hAEpos : 0 < analyticE s n B := lt_of_lt_of_le hprodpos hAE_lower
  have hlog := Real.log_le_log hprodpos hAE_lower
  have hlhs : Real.log (c₀ * r ^ (n + 2) * Real.sqrt wmin) =
      Real.log c₀ + ((n : ℝ) + 2) * Real.log r + (1 / 2) * Real.log wmin := by
    have h1 : c₀ * r ^ (n + 2) ≠ 0 := by positivity
    have h2 : Real.sqrt wmin ≠ 0 := (Real.sqrt_pos.mpr hwmin).ne'
    rw [Real.log_mul h1 h2, Real.log_mul hc0.ne' (ne_of_gt (pow_pos hrpos _)),
      Real.log_pow, Real.log_sqrt hwmin.le]
    push_cast
    ring
  rwa [hlhs] at hlog

end CD005ScalarEnvelope

namespace CD005ScalarEnvelope

lemma le_sqrt_of_sq_lt {A : ℝ} {C : ℕ} (h : A ^ 2 < (C : ℝ)) :
    A ≤ Real.sqrt (C : ℝ) := by
  have hsq : A ^ 2 ≤ (Real.sqrt (C : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have habs := (sq_le_sq.mp hsq)
  have hs : 0 ≤ Real.sqrt (C : ℝ) := Real.sqrt_nonneg _
  rw [abs_of_nonneg hs] at habs
  linarith [le_abs_self A]

/-- Small-allocation pole lower bound with only the proved Legendre tail
hypothesis (`n ≥ 11`).  Fixed low degrees are controlled by the degree-12
Legendre coefficient via degree monotonicity of `analyticE`. -/
theorem small_x_log_analyticE_ge_tail
    {s I J η : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (hleg : ∀ n : ℕ, 11 ≤ n →
      (CD005Envelope.poleRz (CD005Envelope.R s)) ^ (n + 2) /
          Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ |legTargetCoeff s (n + 1)|)
    (hI : 0 < I) (hJ : 0 < J)
    (hJL : Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) ≤ J)
    (hη : 0 < η) :
    ∃ C0 : ℕ, 0 < C0 ∧ ∀ C : ℕ, C0 ≤ C → ∀ p : Plan, allowed C p →
      x C p ≤ branchX I →
      -Real.sqrt (C : ℝ) * branchE I J (x C p) - η * Real.sqrt (C : ℝ) ≤
        Real.log (analyticE s p.n p.bits) := by
  obtain ⟨wmin, wmax, hwmin, hwmax, hwle⟩ := weightedQ_bounds hs0 hs8
  have hwle' : ∀ z ∈ Set.Icc (-1 : ℝ) 1, wmin ≤ weightedQ s z :=
    fun z hz => (hwle z hz).1
  have hR1 : 1 < CD005Envelope.R s := CD005Envelope.R_gt_one hs0 hs8
  set r : ℝ := CD005Envelope.poleRz (CD005Envelope.R s) with hrdef
  have hrpos : 0 < r := CD005Envelope.poleRz_pos hR1
  have hrlt : r < 1 := CD005Envelope.poleRz_lt_one hR1
  set L : ℝ := Real.log (1 / r) with hLdef
  have hlogr : Real.log r = -L := by
    rw [hLdef, one_div, Real.log_inv]
    ring
  set K0 : ℝ := -(3 / 2) * L + (1 / 2) * Real.log wmin with hK0
  set csmall : ℝ := r ^ 13 / Real.sqrt (12 : ℝ) *
    Real.sqrt (wmin * (2 * (11 : ℝ) + 3) / 2) with hcsmall
  have hcsmall_pos : 0 < csmall := by
    rw [hcsmall]
    have h1 : 0 < r ^ 13 := pow_pos hrpos _
    have h2 : 0 < Real.sqrt (12 : ℝ) := by
      apply Real.sqrt_pos.mpr; norm_num
    have h3 : 0 < Real.sqrt (wmin * (2 * (11 : ℝ) + 3) / 2) := by
      apply Real.sqrt_pos.mpr; positivity
    positivity
  obtain ⟨Clog, hClogpos, hClog⟩ :=
    exists_log_succ_le_mul_sqrt (ε := η / 2) (by positivity)
  obtain ⟨Cbig, hCbig⟩ := exists_nat_gt
    (max (max ((-K0 * 2 / η) ^ 2) (((-Real.log csmall) / η) ^ 2)) (1 : ℝ))
  refine ⟨max (max Clog Cbig) 1, by positivity, ?_⟩
  intro C hC p hp hxle
  have hCpos : 0 < C := by
    have h1 : 1 ≤ C := (le_max_right _ _).trans hC
    omega
  have hClog_le : Clog ≤ C :=
    (le_max_left Clog Cbig).trans ((le_max_left (max Clog Cbig) 1).trans hC)
  have hCbig_le : Cbig ≤ C :=
    (le_max_right Clog Cbig).trans ((le_max_left (max Clog Cbig) 1).trans hC)
  have hCreal_gt : max (max ((-K0 * 2 / η) ^ 2) (((-Real.log csmall) / η) ^ 2)) (1 : ℝ) < (C : ℝ) := by
    refine lt_of_lt_of_le hCbig ?_
    exact_mod_cast hCbig_le
  have hxpos : 0 < x C p := CD005Gap.x_pos hCpos p
  have hB : 1 ≤ p.bits := by
    have h0 : 0 < p.bits := hp.1
    omega
  have hxdef : x C p = (samples p : ℝ) / Real.sqrt (C : ℝ) := rfl
  have hsamples : (samples p : ℝ) = 2 * (p.n : ℝ) + 1 := by
    unfold samples; push_cast; ring
  have hsqrtposC : 0 < Real.sqrt (C : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hxeq : x C p * Real.sqrt (C : ℝ) = 2 * (p.n : ℝ) + 1 := by
    rw [hxdef, hsamples]; field_simp [hsqrtposC.ne']
  by_cases hn11 : 11 ≤ p.n
  · -- large degree: use the tail Legendre hypothesis directly
    have hcoef := hleg p.n hn11
    have hlog_bound := log_analyticE_ge_of_leg_coeff hs0 hs8 hB hwmin hwle'
      (c₀ := 1) (r := r) one_pos hrpos (by simpa using hcoef)
    rw [Real.log_one] at hlog_bound
    have hn_eq : (p.n : ℝ) + 2 = (x C p * Real.sqrt (C : ℝ)) / 2 + 3 / 2 := by
      linarith
    have hprod_log_mul : ((p.n : ℝ) + 2) * Real.log r =
        -Real.sqrt (C : ℝ) * (x C p / 2) * L - (3 / 2) * L := by
      rw [hlogr, hn_eq]; ring
    have hLJ : -Real.sqrt (C : ℝ) * (x C p / 2) * J ≤
        -Real.sqrt (C : ℝ) * (x C p / 2) * L := by
      have hdiff : 0 ≤ J - L := by linarith
      have hprod : 0 ≤ Real.sqrt (C : ℝ) * (x C p / 2) * (J - L) := by positivity
      nlinarith
    have h1 : -Real.sqrt (C : ℝ) * (J * x C p / 2) =
        -Real.sqrt (C : ℝ) * (x C p / 2) * J := by ring
    have h2 : ((p.n : ℝ) + 2) * Real.log r + (1 / 2) * Real.log wmin =
        -Real.sqrt (C : ℝ) * (x C p / 2) * L + K0 := by
      rw [hprod_log_mul]; dsimp [K0]; ring
    have hlow : -Real.sqrt (C : ℝ) * (J * x C p / 2) + K0 ≤
        Real.log (analyticE s p.n p.bits) := by
      linarith [hlog_bound, h2, hLJ, h1]
    have hKge : -K0 ≤ (η / 2) * Real.sqrt (C : ℝ) := by
      have hA2 : ((-K0 * 2 / η) ^ 2) < (C : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hCreal_gt
      have hA : -K0 * 2 / η ≤ Real.sqrt (C : ℝ) := le_sqrt_of_sq_lt hA2
      have hmul := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ η / 2)
      have hsimp : (η / 2) * (-K0 * 2 / η) = -K0 := by field_simp [hη.ne']
      linarith
    have hlog_ge : -Real.sqrt (C : ℝ) * (J * x C p / 2) - (η / 2) * Real.sqrt (C : ℝ) ≤
        Real.log (analyticE s p.n p.bits) := by linarith [hlow, hKge]
    have hbranch := branchE_eq_J_mul_half_of_le_branchX (I := I) (J := J) hI hxpos hxle
    rw [hbranch]
    have hstep : (η / 2) * Real.sqrt (C : ℝ) ≤ η * Real.sqrt (C : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith : η / 2 ≤ η) (Real.sqrt_nonneg _)
    have hle : -Real.sqrt (C : ℝ) * (J * x C p / 2) - η * Real.sqrt (C : ℝ) ≤
        -Real.sqrt (C : ℝ) * (J * x C p / 2) - (η / 2) * Real.sqrt (C : ℝ) := by
      linarith [hstep]
    exact hle.trans hlog_ge
  · -- low degree: control by the degree-12 Legendre coefficient
    have hn10 : p.n ≤ 10 := by omega
    have hcoef12 := hleg 11 le_rfl
    have hAn11 := analyticE_ge_legTargetCoeff hs0 hs8 hB hwmin hwle'
      (n := 11) (B := p.bits)
    have hdeg := CD005Envelope.analyticE_le_of_le_degree (n := p.n) (N := 11) (by omega)
      s p.bits
    have hcsmall_le : csmall ≤ analyticE s p.n p.bits := by
      have hprod : csmall ≤ |legTargetCoeff s 12| *
          Real.sqrt (wmin * (2 * (11 : ℝ) + 3) / 2) := by
        dsimp [csmall]
        have hcoef12' : r ^ 13 / Real.sqrt (12 : ℝ) ≤ |legTargetCoeff s (11 + 1)| := by
          simpa using hcoef12
        have hmul := mul_le_mul_of_nonneg_right hcoef12'
          (Real.sqrt_nonneg (wmin * (2 * (11 : ℝ) + 3) / 2))
        linarith
      exact hprod.trans (hAn11.trans hdeg)
    have hlog_le : Real.log csmall ≤ Real.log (analyticE s p.n p.bits) :=
      Real.log_le_log hcsmall_pos hcsmall_le
    have hbranch := branchE_eq_J_mul_half_of_le_branchX (I := I) (J := J) hI hxpos hxle
    have hRHS_le : -Real.sqrt (C : ℝ) * branchE I J (x C p) - η * Real.sqrt (C : ℝ) ≤
        -η * Real.sqrt (C : ℝ) := by
      rw [hbranch]
      have hnn : 0 ≤ Real.sqrt (C : ℝ) * (J * x C p / 2) := by positivity
      have heq : -Real.sqrt (C : ℝ) * (J * x C p / 2) - η * Real.sqrt (C : ℝ) =
          -(Real.sqrt (C : ℝ) * (J * x C p / 2)) - η * Real.sqrt (C : ℝ) := by ring
      rw [heq]
      linarith
    have hAlog : (-Real.log csmall) / η ≤ Real.sqrt (C : ℝ) := by
      apply le_sqrt_of_sq_lt
      exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hCreal_gt
    have heta : Real.log csmall ≥ -η * Real.sqrt (C : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hAlog hη.le
      have hsimp : η * ((-Real.log csmall) / η) = -Real.log csmall := by
        field_simp [hη.ne']
      linarith
    linarith [hRHS_le, heta, hlog_le]

end CD005ScalarEnvelope

#print axioms CD005ScalarEnvelope.target_legendre_tail
#print axioms CD005ScalarEnvelope.small_x_log_analyticE_ge_tail


namespace CD005ScalarEnvelope

/-- Unconditional small-allocation analytic lower bound on the window. -/
theorem small_x_log_analyticE_ge_window
    {s I J η : ℝ} (hsW : s ∈ Set.Icc sLo sHi)
    (hI : 0 < I) (hJ : 0 < J)
    (hJL : Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) ≤ J)
    (hη : 0 < η) :
    ∃ C0 : ℕ, 0 < C0 ∧ ∀ C : ℕ, C0 ≤ C → ∀ p : Plan, allowed C p →
      x C p ≤ branchX I →
      -Real.sqrt (C : ℝ) * branchE I J (x C p) - η * Real.sqrt (C : ℝ) ≤
        Real.log (analyticE s p.n p.bits) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hsW.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hsW.2) (by norm_num)
  have hleg : ∀ n : ℕ, 11 ≤ n →
      (CD005Envelope.poleRz (CD005Envelope.R s)) ^ (n + 2) /
          Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ |legTargetCoeff s (n + 1)| := by
    intro n hn
    have hm : 12 ≤ n + 1 := by omega
    have h := target_legendre_tail hsW (m := n + 1) hm
    simpa using h
  exact small_x_log_analyticE_ge_tail hs0 hs8 hleg hI hJ hJL hη

/-- Unconditional radius form of the small-allocation estimate, matching the
concrete three-regime `hLowerSmall` interface. -/
theorem small_x_radius_lower_window
    {s I η : ℝ} (hsW : s ∈ Set.Icc sLo sHi) (hI : 0 < I) (hη : 0 < η) :
    ∃ C0 : ℕ, 0 < C0 ∧ ∀ C : ℕ, C0 ≤ C → ∀ p : Plan, optimal s C p →
      x C p < branchX I →
      0 < radius s p ∧
        -Real.sqrt (C : ℝ) *
            (Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) * x C p / 2) -
          η * Real.sqrt (C : ℝ) ≤ Real.log (radius s p) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hsW.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hsW.2) (by norm_num)
  have hR1 : 1 < CD005Envelope.R s := CD005Envelope.R_gt_one hs0 hs8
  set L : ℝ := Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) with hL
  have hrpos : 0 < CD005Envelope.poleRz (CD005Envelope.R s) :=
    CD005Envelope.poleRz_pos hR1
  have hrlt : CD005Envelope.poleRz (CD005Envelope.R s) < 1 :=
    CD005Envelope.poleRz_lt_one hR1
  have hLpos : 0 < L := by
    rw [hL]
    apply Real.log_pos
    rw [one_div]
    exact one_lt_inv_iff₀.mpr ⟨hrpos, hrlt⟩
  obtain ⟨C0, hC0, hmain⟩ :=
    small_x_log_analyticE_ge_window hsW (I := I) (J := L) hI hLpos le_rfl hη
  refine ⟨C0, hC0, ?_⟩
  intro C hC p hp hxlt
  have hB : 1 ≤ p.bits := by
    have h0 : 0 < p.bits := hp.1.1
    omega
  have hAn : 0 < analyticE s p.n p.bits := analyticEPositive hs0 hs8 hB
  have hplan : Plan.mk p.n p.bits = p := by cases p; rfl
  have hge : analyticE s p.n p.bits ≤ radius s p := by
    have h := analyticE_le_radius hs0 hs8 p.n p.bits hB
    rwa [hplan] at h
  have hradpos : 0 < radius s p := lt_of_lt_of_le hAn hge
  have hlogle : Real.log (analyticE s p.n p.bits) ≤ Real.log (radius s p) :=
    Real.log_le_log hAn hge
  have hCpos : 0 < C := hC0.trans_le hC
  have hxpos : 0 < x C p := CD005Gap.x_pos hCpos p
  have hbound := hmain C hC p hp.1 (le_of_lt hxlt)
  have hbranch := branchE_eq_J_mul_half_of_le_branchX (I := I) (J := L) hI hxpos (le_of_lt hxlt)
  rw [hbranch] at hbound
  exact ⟨hradpos, hbound.trans hlogle⟩

#print axioms CD005ScalarEnvelope.small_x_log_analyticE_ge_window
#print axioms CD005ScalarEnvelope.small_x_radius_lower_window

end CD005ScalarEnvelope
namespace CD005ScalarEnvelope

/-- Constant-rate (`U ≥ L(s)`) form of the small-allocation radius estimate,
ready for the fixed four-parameter slot of `branchLower_of_tri`. -/
theorem small_x_radius_lower_window_const
    {s I U η : ℝ} (hsW : s ∈ Set.Icc sLo sHi) (hI : 0 < I) (hη : 0 < η)
    (hU : Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) ≤ U) :
    ∃ C0 : ℕ, 0 < C0 ∧ ∀ C : ℕ, C0 ≤ C → ∀ p : Plan, optimal s C p →
      x C p < branchX I →
      0 < radius s p ∧
        -Real.sqrt (C : ℝ) * (U * x C p / 2) - η * Real.sqrt (C : ℝ) ≤
          Real.log (radius s p) := by
  obtain ⟨C0, hC0, hmain⟩ := small_x_radius_lower_window hsW hI hη
  refine ⟨C0, hC0, ?_⟩
  intro C hC p hp hxlt
  obtain ⟨hr, hbound⟩ := hmain C hC p hp hxlt
  refine ⟨hr, ?_⟩
  have hCpos : 0 < C := hC0.trans_le hC
  have hxpos : 0 < x C p := CD005Gap.x_pos hCpos p
  have hle : Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) * x C p / 2 ≤
      U * x C p / 2 := by
    have := mul_le_mul_of_nonneg_right hU hxpos.le
    nlinarith
  have hmul : Real.sqrt (C : ℝ) *
      (Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) * x C p / 2) ≤
      Real.sqrt (C : ℝ) * (U * x C p / 2) :=
    mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  linarith

#print axioms CD005ScalarEnvelope.small_x_radius_lower_window_const

end CD005ScalarEnvelope
namespace CD005ScalarEnvelope

lemma continuousOn_log_one_div_poleRz_window :
    ContinuousOn (fun s : ℝ =>
      Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)))
      (Set.Icc sLo sHi) := by
  have hRcont : ContinuousOn (fun s : ℝ => CD005Envelope.R s) (Set.Icc sLo sHi) := by
    have hnum : Continuous fun s : ℝ => 1 - xMid s := by
      unfold xMid; fun_prop
    have hden : Continuous fun s : ℝ => zScale s := by
      unfold zScale; fun_prop
    have hden0 : ∀ s ∈ Set.Icc sLo sHi, zScale s ≠ 0 := fun s hs => by
      have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
      have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hs.2) (by norm_num)
      exact (zScale_pos hs0 hs8).ne'
    have hcontdiv := hnum.continuousOn.div hden.continuousOn hden0
    refine hcontdiv.congr ?_
    intro s hs
    exact R_eq_scalarR s
  have hpole : ContinuousOn (fun s : ℝ =>
      CD005Envelope.poleRz (CD005Envelope.R s)) (Set.Icc sLo sHi) := by
    unfold CD005Envelope.poleRz
    exact hRcont.sub (hRcont.pow 2 |>.sub continuousOn_const |>.sqrt)
  have hpos : ∀ s ∈ Set.Icc sLo sHi,
      0 < CD005Envelope.poleRz (CD005Envelope.R s) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
    have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [sHi] using hs.2) (by norm_num)
    exact CD005Envelope.poleRz_pos (R_gt_one hs0 hs8)
  exact continuousOn_const.div hpole (fun s hs => (hpos s hs).ne') |>.log
    (fun s hs => ne_of_gt (one_div_pos.mpr (hpos s hs)))

/-- Near form of the constant-rate small-allocation radius bound, matching the
`hSmall` slot of `branchLower_of_tri`. -/
theorem small_x_radius_near_const
    {t : RT5.Candidate} {left : Bool} {I U : ℝ}
    (hs0mem : t.s₀ ∈ Set.Ioo sLo sHi) (hI : 0 < I)
    (hLU : Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R t.s₀)) < U) :
    RT5.near t left (fun η s C => ∀ p : Plan, optimal s C p →
      x C p < branchX I → 0 < radius s p ∧
        -Real.sqrt C * (U * x C p / 2) - η * Real.sqrt C ≤
          Real.log (radius s p)) := by
  intro η hη
  -- continuity of L at s0 gives a neighborhood where L(s) < U
  have hcontAt : ContinuousAt (fun s : ℝ =>
      Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s))) t.s₀ :=
    (continuousOn_log_one_div_poleRz_window.continuousAt
      (Icc_mem_nhds hs0mem.1 hs0mem.2))
  have hε : 0 < U - Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R t.s₀)) := by
    linarith
  have hev := Metric.continuousAt_iff.mp hcontAt (U - Real.log (1 /
    CD005Envelope.poleRz (CD005Envelope.R t.s₀))) hε
  obtain ⟨δ1, hδ1pos, hδ1⟩ := hev
  let δwin : ℝ := min (t.s₀ - sLo) (sHi - t.s₀)
  have hδwinpos : 0 < δwin := lt_min (by linarith [hs0mem.1]) (by linarith [hs0mem.2])
  refine ⟨min δ1 δwin, lt_min hδ1pos hδwinpos, ?_⟩
  intro s hs0 hs8 hside hdist
  have hdist1 : |s - t.s₀| < δ1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdistw : |s - t.s₀| < δwin := lt_of_lt_of_le hdist (min_le_right _ _)
  have hsW : s ∈ Set.Icc sLo sHi := by
    rw [abs_lt] at hdistw
    constructor <;> dsimp [δwin] at hdistw <;> linarith [hdistw.1, hdistw.2,
      min_le_left (t.s₀ - sLo) (sHi - t.s₀), min_le_right (t.s₀ - sLo) (sHi - t.s₀)]
  have hclose : dist (Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)))
      (Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R t.s₀))) <
      U - Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R t.s₀)) := by
    simpa [Real.dist_eq] using hδ1 hdist1
  have hLle : Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) ≤ U := by
    rw [Real.dist_eq] at hclose
    have := (abs_lt.mp hclose).2
    linarith
  obtain ⟨C0, hC0, hmain⟩ := small_x_radius_lower_window_const hsW hI hη hLle
  exact ⟨C0, hC0, fun C hC p hp hxlt => hmain C hC p hp hxlt⟩

#print axioms CD005ScalarEnvelope.continuousOn_log_one_div_poleRz_window
#print axioms CD005ScalarEnvelope.small_x_radius_near_const

end CD005ScalarEnvelope
