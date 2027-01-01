import UpperCompetitor
import PlanRounding
import CD005AnalyticInterfaceMinimal
set_option linter.all false

noncomputable section

namespace CD005Upper

open CD005Condenser CD005Envelope CD005Scalar CD005NearUniformity
open LCD005_SamplingPhaseTransition
open Real Filter MeasureTheory
open scoped Topology

lemma eventually_const_add_mul_le_zero {a C : ℝ} (ha : a < 0) :
    ∀ᶠ r : ℝ in atTop, C + a * r ≤ 0 := by
  have hb : 0 < -a := by linarith
  filter_upwards [eventually_ge_atTop (max 0 (C / (-a)))] with r hr
  have hr2 : C / (-a) ≤ r := le_trans (le_max_right _ _) hr
  have hmul : C ≤ r * (-a) := (div_le_iff₀ hb).mp hr2
  nlinarith [hmul]

lemma eventually_log_const_mul_sq_le {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in atTop, Real.log (K * r ^ 2) ≤ δ * r := by
  set M : ℝ := |Real.log K| + 4 with hMdef
  have hMpos : 0 < M := by
    have : 0 ≤ |Real.log K| := abs_nonneg _
    rw [hMdef]; linarith
  filter_upwards [eventually_ge_atTop (max 1 ((M / δ) ^ 2))] with r hr
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : (M / δ) ^ 2 ≤ r := le_trans (le_max_right _ _) hr
  have h0 : 0 ≤ M / δ := div_nonneg hMpos.le hδ.le
  have hsqrt_ge : M / δ ≤ Real.sqrt r := by
    have := Real.sqrt_le_sqrt hr2
    rwa [Real.sqrt_sq h0] at this
  have hsqrt1 : 1 ≤ Real.sqrt r := by
    have := Real.sqrt_le_sqrt hr1
    rwa [Real.sqrt_one] at this
  have hsqrtpos : 0 < Real.sqrt r := by linarith
  have hlogr : Real.log r ≤ 2 * Real.sqrt r := by
    have hlog_sqrt : Real.log (Real.sqrt r) = Real.log r / 2 := Real.log_sqrt (by linarith)
    have hle := Real.log_le_sub_one_of_pos hsqrtpos
    linarith
  have hrpos : 0 < r := by linarith
  have hlogmul : Real.log (K * r ^ 2) = Real.log K + 2 * Real.log r := by
    rw [Real.log_mul hK.ne' (pow_ne_zero 2 hrpos.ne'), Real.log_pow]
    norm_num
  have hlogK_le : Real.log K ≤ |Real.log K| := le_abs_self _
  have hsqrt_le : |Real.log K| ≤ |Real.log K| * Real.sqrt r := by
    have := hsqrt1
    nlinarith [abs_nonneg (Real.log K)]
  have hsum_le : Real.log (K * r ^ 2) ≤ M * Real.sqrt r := by
    rw [hlogmul, hMdef]
    nlinarith [hlogr, hlogK_le, hsqrt_le, hsqrt1]
  have hmul_le : M * Real.sqrt r ≤ δ * r := by
    have h1 : M ≤ δ * Real.sqrt r := by
      have := (div_le_iff₀ hδ).mp hsqrt_ge
      linarith
    have h2 : M * Real.sqrt r ≤ (δ * Real.sqrt r) * Real.sqrt r :=
      mul_le_mul_of_nonneg_right h1 hsqrtpos.le
    calc M * Real.sqrt r ≤ (δ * Real.sqrt r) * Real.sqrt r := h2
      _ = δ * r := by
        rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
  exact hsum_le.trans hmul_le

lemma epsBE_le_two_mul_exp_neg {B : ℕ} (hB : 1 ≤ B) :
    epsBE B ≤ 2 * Real.exp (-(B : ℝ) * Real.log 2) := by
  have hpow_le : 2 ^ (B - 1) ≤ 2 ^ B - 1 := by
    have hBpos : 0 < B := by omega
    have hpow2 : 2 ^ B = 2 ^ (B - 1) * 2 := by
      conv_lhs => rw [show B = (B - 1) + 1 by omega]
      rw [pow_succ]
    have hge1 : 1 ≤ 2 ^ (B - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hcast : ((2 ^ (B - 1) : ℕ) : ℝ) ≤ ((2 ^ B - 1 : ℕ) : ℝ) := by
    exact_mod_cast hpow_le
  have hdenpos : 0 < ((2 ^ (B - 1) : ℕ) : ℝ) := by positivity
  have hdenpos2 : 0 < ((2 ^ B - 1 : ℕ) : ℝ) := lt_of_lt_of_le hdenpos hcast
  have hinv : epsBE B ≤ 1 / ((2 ^ (B - 1) : ℕ) : ℝ) := by
    unfold epsBE
    exact one_div_le_one_div_of_le hdenpos hcast
  have hpowR : ((2 ^ (B - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (B - 1) := by push_cast; ring
  have h2B : ((2 : ℝ) ^ B) = Real.exp ((B : ℝ) * Real.log 2) := by
    calc (2 : ℝ) ^ B = (Real.exp (Real.log 2)) ^ B := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp ((B : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul]
  have hpowB : (2 : ℝ) ^ B = (2 : ℝ) ^ (B - 1) * 2 := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega]
    rw [pow_succ]
  have hexp : Real.exp (-(B : ℝ) * Real.log 2) =
      (Real.exp ((B : ℝ) * Real.log 2))⁻¹ := by
    rw [show -(B : ℝ) * Real.log 2 = -((B : ℝ) * Real.log 2) by ring, Real.exp_neg]
  have hpowB_div : (2 : ℝ) ^ (B - 1) = (2 : ℝ) ^ B / 2 := by
    rw [hpowB]; ring
  have hval : 1 / ((2 ^ (B - 1) : ℕ) : ℝ) =
      2 * Real.exp (-(B : ℝ) * Real.log 2) := by
    rw [hpowR, hpowB_div, h2B, hexp]
    have he : Real.exp ((B : ℝ) * Real.log 2) ≠ 0 := Real.exp_ne_zero _
    field_simp [he]
  rwa [← hval]

lemma mul_div_const_cancel (x y : ℝ) (hy : 0 < y) : y * (x / (64 * y)) = x / 64 := by
  field_simp [hy.ne']

lemma mul_div_swap_const (a b c : ℝ) (hc : 0 < c) :
    b * (a / (64 * c)) = (a / 64) * (b / c) := by
  field_simp [hc.ne']

lemma div_mul_const_cancel (a b : ℝ) (hb : 0 < b) : (a / (4 * b)) * b = a / 4 := by
  field_simp [hb.ne']

lemma branch_rate_eq {I J : ℝ} (hI : 0 < I) :
    Real.log 2 / branchX I - (I - J) * branchX I / 2 = J * branchX I / 2 := by
  have hX := branchX_pos hI
  have hlog : Real.log 2 = I * (branchX I) ^ 2 / 2 := log_two_eq hI
  field_simp [hX.ne']
  nlinarith [hlog]

set_option maxHeartbeats 2000000 in
theorem exists_plan_dualE_le_fixed {s c I J : ℝ}
    (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (hA : CD005Envelope.A s < c) (hc1 : c < -1)
    (hR2 : (2 : ℝ) ≤ CD005Envelope.R s)
    (hM : condenserMass (CD005Envelope.A s) c = 1)
    (hIJ : Jint (CD005Envelope.A s) (CD005Envelope.R s) c ≤
      Iint (CD005Envelope.A s) c)
    (hIeq : I = Iint (CD005Envelope.A s) c)
    (hJeq : J = Jint (CD005Envelope.A s) (CD005Envelope.R s) c)
    (hIpos : 0 < I) (hJpos : 0 < J) (hJlog : J < Real.log 6) :
    ∀ η : ℝ, 0 < η → ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∃ (n B : ℕ) (coef : Fin (n + 1) → ℝ),
        allowed C (Plan.mk n B) ∧ 1 ≤ B ∧
          dualE s B coef ≤
            Real.exp (-Real.sqrt C * (branchPeak I J - η) + η * Real.sqrt C) := by
  intro η hη
  obtain ⟨m0, Mw, hm0, hMwpos, hweight⟩ := weightedQ_bounds hs0 hs8
  have hMw_nonneg : 0 ≤ Mw := hMwpos.le
  have hweight' : ∀ z ∈ Set.Icc (-1 : ℝ) 1, weightedQ s z ≤ Mw :=
    fun z hz => (hweight z hz).2
  have hIJ' : J ≤ I := by
    have h := hIJ
    rw [← hIeq, ← hJeq] at h
    exact h
  have hgamma : 0 ≤ I - J := by linarith
  have hlog2pos : 0 < Real.log 2 := log_two_pos
  have hlog6pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hm_pos : 0 < Real.log 6 - J := by linarith
  set X : ℝ := branchX I with hXdef
  have hXpos : 0 < X := by rw [hXdef]; exact branchX_pos hIpos
  set beta : ℝ := branchPeak I J with hbetadef
  have hbeta : beta = J * X / 2 := by rw [hbetadef, hXdef]; rfl
  have hquant_rate : Real.log 2 / X - (I - J) * X / 2 = J * X / 2 := by
    rw [hXdef]; exact branch_rate_eq hIpos
  set Mconst : ℝ := Real.log 2 + I + 2 * X + 1 with hMconstdef
  have hMconst_pos : 0 < Mconst := by
    rw [hMconstdef]; linarith [hlog2pos, hIpos, hXpos]
  have hMconst_ge_2X : 2 * X ≤ Mconst := by
    rw [hMconstdef]; linarith [hlog2pos, hIpos]
  have hMconst_ge_I : I ≤ Mconst := by
    rw [hMconstdef]; linarith [hlog2pos, hXpos]
  let ηP : ℝ := min (η / (64 * Mconst)) (J / 4)
  have hηPpos : 0 < ηP := by
    simp only [ηP]
    apply lt_min
    · exact div_pos hη (by positivity)
    · linarith
  have hηP_le : ηP ≤ η / (64 * Mconst) := by simp only [ηP]; exact min_le_left _ _
  have hηP_J : ηP ≤ J / 4 := by simp only [ηP]; exact min_le_right _ _
  have hηP_J2 : 2 * ηP ≤ J := by linarith
  let eps2 : ℝ := X * (Real.log 6 - J) / (4 * Real.log 6)
  let εr : ℝ := min (X / 4) (min eps2 (min (η / (64 * J))
    (min (η / (64 * Mconst)) (η / (64 * Real.log 2)))))
  have hεrpos : 0 < εr := by
    simp only [εr, eps2]
    apply lt_min
    · linarith [hXpos]
    · apply lt_min
      · exact div_pos (mul_pos hXpos hm_pos) (by positivity)
      · apply lt_min
        · exact div_pos hη (by positivity)
        · apply lt_min
          · exact div_pos hη (by positivity)
          · exact div_pos hη (by positivity)
  have hε1 : εr ≤ X / 4 := by simp only [εr]; exact min_le_left _ _
  have hε2 : εr ≤ eps2 := by
    simp only [εr]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hε2' : εr ≤ X * (Real.log 6 - J) / (4 * Real.log 6) := by
    simpa [eps2] using hε2
  have hε3 : εr ≤ η / (64 * J) := by
    simp only [εr]; exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε4 : εr ≤ η / (64 * Mconst) := by
    simp only [εr]; exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε5 : εr ≤ η / (64 * Real.log 2) := by
    simp only [εr]; exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  set SM : ℝ := Real.sqrt (2 * Mw) with hSMdef
  have hSMpos : 0 < SM := by rw [hSMdef]; exact Real.sqrt_pos.mpr (by positivity)
  set Cs : ℝ := 3072 / zScale s with hCsdef
  have hCs_pos : 0 < Cs := by
    rw [hCsdef]
    have hz := zScale_pos hs0 hs8
    positivity
  set q : ℝ := yBandMax s / 2 with hqdef
  have hqpos : 0 < q := by
    rw [hqdef]
    have hz := zScale_pos hs0 hs8
    have hRgt : (1 : ℝ) < CD005Envelope.R s := by linarith
    have hy : 0 < yBandMax s := by unfold yBandMax; exact mul_pos hz (by linarith)
    linarith
  have hq_lt : q ≤ 1 / 6 := by
    have hlt := yBandMax_lt_third hs0 hs8
    rw [hqdef]; linarith
  have hlogq_le : Real.log q ≤ -Real.log 6 := by
    have h1 : Real.log q ≤ Real.log (1 / 6 : ℝ) := Real.log_le_log hqpos hq_lt
    have h2 : Real.log (1 / 6 : ℝ) = -Real.log 6 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hgain_pos : 0 < gainNorm s := gainNorm_pos hs0 hs8
  have hB0 := exists_coeff_dualE_poly_bound hs0 hs8 hA hc1 hR2 hM hIJ
    hMw_nonneg hweight' ηP hηPpos
  rw [← hIeq, ← hJeq] at hB0
  have hB : ∀ᶠ n : ℕ in atTop, 1 ≤ n → ∀ B : ℕ,
      ∃ (coef : Fin (n + 1) → ℝ),
        dualE s B coef ≤
          SM * (Cs * Real.exp (((n + 1 : ℕ) : ℝ) * (-J + 2 * ηP)) +
              (308000 / 3 : ℝ) * q ^ n) +
            epsBE B * gainNorm s *
              (2 * ((n + 1 : ℕ) : ℝ) *
                (Cs * (4 * ((n + 1 : ℕ) : ℝ) *
                    Real.exp (((n + 1 : ℕ) : ℝ) * (I - J + ηP))) +
                  38500 * (n : ℝ))) := by
    simpa [hSMdef, hCsdef, hqdef] using hB0
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hB
  let K1 : ℝ := SM * Cs
  let K2 : ℝ := SM * (308000 / 3)
  let K3 : ℝ := 16 * gainNorm s * Cs
  let K4 : ℝ := 154000 * gainNorm s
  have hK1pos : 0 < K1 := mul_pos hSMpos hCs_pos
  have hK2pos : 0 < K2 := mul_pos hSMpos (by norm_num)
  have hK3pos : 0 < K3 := by
    dsimp [K3]; exact mul_pos (mul_pos (by norm_num) hgain_pos) hCs_pos
  have hK4pos : 0 < K4 := by
    dsimp [K4]; exact mul_pos (by norm_num) hgain_pos
  have hX1pos : 0 < X + 1 := by linarith [hXpos]
  have hTA_ev := eventually_const_add_mul_le_zero (a := -7 * η / 32)
    (C := Real.log K1 + (-J + 2 * ηP) / 2) (by linarith)
  obtain ⟨R_A, hR_A⟩ := Filter.eventually_atTop.mp hTA_ev
  have hTB_ev := eventually_const_add_mul_le_zero (a := -η / 4)
    (C := Real.log K2 + Real.log 6 / 2) (by linarith)
  obtain ⟨R_B, hR_B⟩ := Filter.eventually_atTop.mp hTB_ev
  have hTC_ev := eventually_const_add_mul_le_zero (a := -5 * η / 64)
    (C := (I - J + ηP) / 2) (by linarith)
  obtain ⟨R_C, hR_C⟩ := Filter.eventually_atTop.mp hTC_ev
  have hlog3_ev := eventually_log_const_mul_sq_le (K := K3 * (X + 1) ^ 2)
    (δ := η / 8) (mul_pos hK3pos (pow_pos hX1pos 2)) (by linarith)
  obtain ⟨R_log3, hR_log3⟩ := Filter.eventually_atTop.mp hlog3_ev
  have hlog4_ev := eventually_log_const_mul_sq_le (K := K4 * (X + 1) ^ 2)
    (δ := η / 8) (mul_pos hK4pos (pow_pos hX1pos 2)) (by linarith)
  obtain ⟨R_log4, hR_log4⟩ := Filter.eventually_atTop.mp hlog4_ev
  let M0 : ℕ := max N0 1
  have hM0pos : 0 < M0 := by simp only [M0]; omega
  let R0 : ℝ := max (max 1 (max (4 / η) (8 * ((M0 : ℝ) + 1) / (3 * X))))
    (max R_A (max R_B (max R_C (max R_log3 R_log4))))
  have hR0pos : 0 < R0 := by
    have h1 : (1 : ℝ) ≤ max 1 (max (4 / η) (8 * ((M0 : ℝ) + 1) / (3 * X))) :=
      le_max_left _ _
    have h2 : (1 : ℝ) ≤ R0 := le_trans h1 (le_max_left _ _)
    linarith
  obtain ⟨C0r, hC0rpos, hround⟩ := exists_rounded_plan hXpos hεrpos
  obtain ⟨C1, hC1pos, hC1⟩ := exists_sqrt_gt R0 hR0pos
  refine ⟨max C0r C1, ?_, ?_⟩
  · exact lt_of_lt_of_le hC0rpos (le_max_left _ _)
  · intro C hC
    have hC0rC : C0r ≤ C := le_trans (le_max_left _ _) hC
    have hC1C : C1 ≤ C := le_trans (le_max_right _ _) hC
    have hCpos : 0 < C := lt_of_lt_of_le hC0rpos hC0rC
    set r : ℝ := Real.sqrt C with hrdef
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hCpos)
    have hR0lt : R0 < r := hC1 C hC1C
    obtain ⟨p, hpallowed, hpx, hpbits⟩ := hround C hC0rC
    rcases p with ⟨n, B⟩
    have hxrewrite : RT5.x C (Plan.mk n B) = ((2 * n + 1 : ℕ) : ℝ) / r := by
      simp [RT5.x, samples, r]
    rw [hxrewrite] at hpx
    have hpxabs := abs_lt.mp hpx
    have hcast2n : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
    have hxlo : X - εr < (2 * (n : ℝ) + 1) / r := by
      have h := hpxabs.1
      rw [hcast2n] at h
      linarith [h]
    have hxhi : (2 * (n : ℝ) + 1) / r < X + εr := by
      have h := hpxabs.2
      rw [hcast2n] at h
      linarith [h]
    have hmul_lo : (X - εr) * r < 2 * (n : ℝ) + 1 := (lt_div_iff₀ hrpos).mp hxlo
    have hmul_hi : 2 * (n : ℝ) + 1 < (X + εr) * r := (div_lt_iff₀ hrpos).mp hxhi
    have hεr_le_X : εr ≤ X := by linarith [hε1, hXpos]
    have hr1 : (1 : ℝ) ≤ r := by
      have h1 : (1 : ℝ) ≤ max 1 (max (4 / η) (8 * ((M0 : ℝ) + 1) / (3 * X))) :=
        le_max_left _ _
      have h2 : (1 : ℝ) ≤ R0 := le_trans h1 (le_max_left _ _)
      linarith
    have hthresh_le : 8 * ((M0 : ℝ) + 1) / (3 * X) ≤ R0 := by
      have h1 : 8 * ((M0 : ℝ) + 1) / (3 * X) ≤
          max (4 / η) (8 * ((M0 : ℝ) + 1) / (3 * X)) := le_max_right _ _
      have h2 : 8 * ((M0 : ℝ) + 1) / (3 * X) ≤
          max 1 (max (4 / η) (8 * ((M0 : ℝ) + 1) / (3 * X))) :=
        le_trans h1 (le_max_right _ _)
      exact le_trans h2 (le_max_left _ _)
    have hRbig : 8 * ((M0 : ℝ) + 1) / (3 * X) < r := lt_of_le_of_lt hthresh_le hR0lt
    have h3Xpos : 0 < 3 * X := by linarith [hXpos]
    have hmul_thresh : 8 * ((M0 : ℝ) + 1) < 3 * X * r := by
      have h := (div_lt_iff₀ h3Xpos).mp hRbig
      linarith [h]
    have hDgt : (3 * X * r) / 8 < (n : ℝ) + 1 := by
      have hXm : X - εr ≥ 3 * X / 4 := by linarith [hε1]
      have h1 : (X - εr) * r ≥ (3 * X / 4) * r :=
        mul_le_mul_of_nonneg_right hXm hrpos.le
      have h2 : (3 * X / 4) * r < 2 * (n : ℝ) + 1 := lt_of_le_of_lt h1 hmul_lo
      linarith [h2]
    have hnM0_real : (M0 : ℝ) < (n : ℝ) := by
      have h1 : (M0 : ℝ) + 1 < (3 * X * r) / 8 := by linarith [hmul_thresh]
      linarith [hDgt]
    have hnM0 : M0 ≤ n := by
      have h1 : (M0 : ℝ) ≤ (n : ℝ) := le_of_lt hnM0_real
      exact_mod_cast h1
    have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hnM0
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnM0
    have hBpos : 0 < B := hpallowed.1
    have hB1 : 1 ≤ B := by omega
    have hpbitsabs := abs_lt.mp hpbits
    have hBrlo : (1 / X - εr) < (B : ℝ) / r := by
      have h := hpbitsabs.1
      have hrw : (B : ℝ) / r = (B : ℝ) / Real.sqrt C := by rw [hrdef]
      rw [hrw] at *
      linarith [h]
    have hB_lower : (1 / X - εr) * r < (B : ℝ) := (lt_div_iff₀ hrpos).mp hBrlo
    obtain ⟨coef, hcoef⟩ := hN0 n hnN0 hn1 B
    set D : ℝ := ((n + 1 : ℕ) : ℝ) with hDdef
    have hDeq : D = (n : ℝ) + 1 := by rw [hDdef]; push_cast; ring
    have hDpos : 0 < D := by rw [hDeq]; positivity
    have hD_nonneg : 0 ≤ D := hDpos.le
    have hD_ge' : ((X - εr) * r + 1) / 2 < D := by
      rw [hDeq]; linarith [hmul_lo]
    have hD_le' : D < ((X + εr) * r + 1) / 2 := by
      rw [hDeq]; linarith [hmul_hi]
    have hJε : J * εr / 2 ≤ η / 64 := by
      have h1 : J * εr ≤ η / 64 := by
        calc J * εr ≤ J * (η / (64 * J)) := mul_le_mul_of_nonneg_left hε3 hJpos.le
          _ = η / 64 := mul_div_const_cancel η J hJpos
      have hnn : 0 ≤ J * εr := mul_nonneg hJpos.le hεrpos.le
      linarith [h1, hnn]
    have hXηP : (X - εr) * ηP ≤ η / 64 := by
      have hXle : X - εr ≤ X := by linarith [hεrpos]
      have h1 : (X - εr) * ηP ≤ X * ηP := mul_le_mul_of_nonneg_right hXle hηPpos.le
      have h2 : X * ηP ≤ X * (η / (64 * Mconst)) :=
        mul_le_mul_of_nonneg_left hηP_le hXpos.le
      have h3 : X * (η / (64 * Mconst)) ≤ η / 64 := by
        have hXleM : X ≤ Mconst := by linarith [hMconst_ge_2X, hXpos]
        have hXdiv : X / Mconst ≤ 1 := (div_le_one hMconst_pos).mpr hXleM
        have hmul := mul_le_mul_of_nonneg_left hXdiv (by positivity : 0 ≤ η / 64)
        calc X * (η / (64 * Mconst)) = (η / 64) * (X / Mconst) :=
              mul_div_swap_const η X Mconst hMconst_pos
          _ ≤ (η / 64) * 1 := hmul
          _ = η / 64 := by ring
      linarith
    have hεr_IJ_half : εr * (I - J) / 2 ≤ η / 128 := by
      have hIJ_le_M : I - J ≤ Mconst := by linarith [hMconst_ge_I, hJpos]
      have h1 : εr * (I - J) ≤ (η / (64 * Mconst)) * (I - J) :=
        mul_le_mul_of_nonneg_right hε4 hgamma
      have h2 : (η / (64 * Mconst)) * (I - J) ≤ (η / (64 * Mconst)) * Mconst :=
        mul_le_mul_of_nonneg_left hIJ_le_M (by positivity)
      have h3 : (η / (64 * Mconst)) * Mconst = η / 64 := by
        simpa [mul_comm] using mul_div_const_cancel η Mconst hMconst_pos
      have h4 : εr * (I - J) ≤ η / 64 := by linarith
      linarith [h4]
    have hXeps_le_M : X + εr ≤ Mconst := by
      have h1 : X + εr ≤ X + X / 4 := by linarith [hε1]
      have h2 : X + X / 4 ≤ Mconst := by
        rw [hMconstdef]; linarith [hlog2pos, hIpos, hXpos]
      linarith
    have hXηP2 : (X + εr) * ηP / 2 ≤ η / 128 := by
      have h1 : (X + εr) * ηP ≤ Mconst * ηP :=
        mul_le_mul_of_nonneg_right hXeps_le_M hηPpos.le
      have h2 : Mconst * ηP ≤ Mconst * (η / (64 * Mconst)) :=
        mul_le_mul_of_nonneg_left hηP_le hMconst_pos.le
      have h3 : Mconst * (η / (64 * Mconst)) = η / 64 :=
        mul_div_const_cancel η Mconst hMconst_pos
      have h4 : (X + εr) * ηP ≤ η / 64 := by linarith
      linarith [h4]
    have hεlog2 : εr * Real.log 2 ≤ η / 64 := by
      calc εr * Real.log 2 ≤ (η / (64 * Real.log 2)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hε5 hlog2pos.le
        _ = η / 64 := by simpa [mul_comm] using mul_div_const_cancel η (Real.log 2) hlog2pos
    have hRA_le : R_A ≤ R0 := by simp only [R0]; simp [le_max_iff]
    have hRB_le : R_B ≤ R0 := by simp only [R0]; simp [le_max_iff]
    have hRC_le : R_C ≤ R0 := by simp only [R0]; simp [le_max_iff]
    have hRlog3_le : R_log3 ≤ R0 := by simp only [R0]; simp [le_max_iff]
    have hRlog4_le : R_log4 ≤ R0 := by simp only [R0]; simp [le_max_iff]
    have hRA_r : R_A ≤ r := by linarith [hRA_le, hR0lt]
    have hRB_r : R_B ≤ r := by linarith [hRB_le, hR0lt]
    have hRC_r : R_C ≤ r := by linarith [hRC_le, hR0lt]
    have hRlog3_r : R_log3 ≤ r := by linarith [hRlog3_le, hR0lt]
    have hRlog4_r : R_log4 ≤ r := by linarith [hRlog4_le, hR0lt]
    -- Term A
    have hAdiff_coeff : (X - εr) / 2 * (-J + 2 * ηP) ≤ -beta + η / 4 - 7 * η / 32 := by
      have hid : (X - εr) / 2 * (-J + 2 * ηP) =
          -beta + (J * εr / 2 + (X - εr) * ηP) := by
        rw [hbeta]; ring
      rw [hid]; linarith [hJε, hXηP]
    have hA_step : D * (-J + 2 * ηP) ≤ (((X - εr) * r + 1) / 2) * (-J + 2 * ηP) := by
      have hneg : -J + 2 * ηP ≤ 0 := by linarith [hηP_J2]
      have h := mul_le_mul_of_nonpos_left (c := -J + 2 * ηP) hD_ge'.le hneg
      simpa [mul_comm] using h
    have hlogA : Real.log K1 + D * (-J + 2 * ηP) ≤ -beta * r + η * r / 4 := by
      have hexpand : (((X - εr) * r + 1) / 2) * (-J + 2 * ηP) =
          r * ((X - εr) / 2 * (-J + 2 * ηP)) + (-J + 2 * ηP) / 2 := by ring
      have hlin : Real.log K1 + (-J + 2 * ηP) / 2 + (-7 * η / 32) * r ≤ 0 :=
        hR_A r hRA_r
      calc Real.log K1 + D * (-J + 2 * ηP)
          ≤ Real.log K1 + ((((X - εr) * r + 1) / 2) * (-J + 2 * ηP)) := by linarith
        _ = Real.log K1 + (r * ((X - εr) / 2 * (-J + 2 * ηP)) + (-J + 2 * ηP) / 2) := by
            rw [hexpand]
        _ ≤ Real.log K1 + (r * (-beta + η / 4 - 7 * η / 32) + (-J + 2 * ηP) / 2) := by
            have hm := mul_le_mul_of_nonneg_left hAdiff_coeff hrpos.le
            linarith
        _ = -beta * r + η * r / 4 +
              (Real.log K1 + (-J + 2 * ηP) / 2 + (-7 * η / 32) * r) := by ring
        _ ≤ -beta * r + η * r / 4 := by linarith
    have hT1_le : K1 * Real.exp (D * (-J + 2 * ηP)) ≤ Real.exp (-beta * r + η * r / 4) := by
      have hEq : K1 * Real.exp (D * (-J + 2 * ηP)) =
          Real.exp (Real.log K1 + D * (-J + 2 * ηP)) := by
        rw [Real.exp_add, Real.exp_log hK1pos]
      rw [hEq]
      exact Real.exp_le_exp.mpr hlogA
    -- Term B
    have hn_ge : ((X - εr) * r - 1) / 2 < (n : ℝ) := by linarith [hmul_lo]
    have hlogB_main : (n : ℝ) * Real.log q ≤ -(((X - εr) * r - 1) / 2) * Real.log 6 := by
      have h1 : (n : ℝ) * Real.log q ≤ (n : ℝ) * (-Real.log 6) :=
        mul_le_mul_of_nonneg_left hlogq_le (Nat.cast_nonneg n)
      have hneg : -Real.log 6 ≤ 0 := by linarith
      have h2 : (-Real.log 6) * (n : ℝ) ≤
          (-Real.log 6) * (((X - εr) * r - 1) / 2) :=
        mul_le_mul_of_nonpos_left (c := -Real.log 6) (le_of_lt hn_ge) hneg
      have h4 : (-Real.log 6) * (((X - εr) * r - 1) / 2) =
          -(((X - εr) * r - 1) / 2) * Real.log 6 := by ring
      have h5 : (n : ℝ) * (-Real.log 6) = (-Real.log 6) * (n : ℝ) := by ring
      linarith [h1, h2, h4, h5]
    have hεlog6 : εr * Real.log 6 ≤ X * (Real.log 6 - J) / 4 := by
      have h1 : εr * Real.log 6 ≤ (X * (Real.log 6 - J) / (4 * Real.log 6)) * Real.log 6 :=
        mul_le_mul_of_nonneg_right hε2' hlog6pos.le
      have h2 : (X * (Real.log 6 - J) / (4 * Real.log 6)) * Real.log 6 =
          X * (Real.log 6 - J) / 4 := div_mul_const_cancel (X * (Real.log 6 - J)) (Real.log 6) hlog6pos
      linarith
    have hcoefB : -((X - εr) * Real.log 6 / 2) ≤ -beta := by
      rw [hbeta]
      have hdecomp : X * Real.log 6 = X * J + X * (Real.log 6 - J) := by ring
      have hXmpos : 0 < X * (Real.log 6 - J) := mul_pos hXpos hm_pos
      have hε' : εr * Real.log 6 ≤ X * (Real.log 6 - J) / 4 := hεlog6
      linarith [hdecomp, hXmpos, hε']
    have hlogB : Real.log K2 + (n : ℝ) * Real.log q ≤ -beta * r + η * r / 4 := by
      have hlin : Real.log K2 + Real.log 6 / 2 + (-η / 4) * r ≤ 0 := hR_B r hRB_r
      have hexpand : -(((X - εr) * r - 1) / 2) * Real.log 6 =
          r * (-((X - εr) * Real.log 6 / 2)) + Real.log 6 / 2 := by ring
      have hmain : (n : ℝ) * Real.log q ≤ r * (-beta) + Real.log 6 / 2 := by
        calc (n : ℝ) * Real.log q ≤ -(((X - εr) * r - 1) / 2) * Real.log 6 := hlogB_main
          _ = r * (-((X - εr) * Real.log 6 / 2)) + Real.log 6 / 2 := hexpand
          _ ≤ r * (-beta) + Real.log 6 / 2 := by
              have hm := mul_le_mul_of_nonneg_left hcoefB hrpos.le
              linarith
      have hconst : Real.log K2 + Real.log 6 / 2 ≤ η * r / 4 := by linarith
      linarith
    have hqpowpos : 0 < q ^ n := pow_pos hqpos n
    have hEqB : K2 * q ^ n = Real.exp (Real.log K2 + (n : ℝ) * Real.log q) := by
      calc K2 * q ^ n = Real.exp (Real.log K2) * Real.exp (Real.log (q ^ n)) := by
            rw [Real.exp_log hK2pos, Real.exp_log hqpowpos]
        _ = Real.exp (Real.log K2 + Real.log (q ^ n)) := by rw [← Real.exp_add]
        _ = Real.exp (Real.log K2 + (n : ℝ) * Real.log q) := by rw [Real.log_pow]
    have hT2_le : K2 * q ^ n ≤ Real.exp (-beta * r + η * r / 4) := by
      rw [hEqB]
      exact Real.exp_le_exp.mpr hlogB
    -- Term C
    have hDboundC : D * (I - J + ηP) ≤ (((X + εr) * r + 1) / 2) * (I - J + ηP) := by
      have h := mul_le_mul_of_nonneg_left hD_le'.le (add_nonneg hgamma hηPpos.le)
      simpa [mul_comm] using h
    have hBboundC : -((B : ℝ) * Real.log 2) ≤ -(((1 / X - εr) * r) * Real.log 2) := by
      have hneg : -Real.log 2 ≤ 0 := by linarith [hlog2pos]
      have h := mul_le_mul_of_nonpos_left (c := -Real.log 2) hB_lower.le hneg
      have h1 : -((B : ℝ) * Real.log 2) = (-Real.log 2) * (B : ℝ) := by ring
      have h2 : -(((1 / X - εr) * r) * Real.log 2) =
          (-Real.log 2) * ((1 / X - εr) * r) := by ring
      linarith [h]
    have hcoefC : (X + εr) / 2 * (I - J + ηP) - (1 / X - εr) * Real.log 2 ≤
        -beta + 3 * η / 64 := by
      have hrate : beta = Real.log 2 / X - (I - J) * X / 2 := by
        rw [hbeta]; linarith [hquant_rate]
      have hid : (X + εr) / 2 * (I - J + ηP) - (1 / X - εr) * Real.log 2 =
          -beta + (εr * (I - J) / 2 + (X + εr) * ηP / 2 + εr * Real.log 2) := by
        rw [hrate]; ring
      rw [hid]
      linarith [hεr_IJ_half, hXηP2, hεlog2]
    have hlogC_main : D * (I - J + ηP) - (B : ℝ) * Real.log 2 ≤
        r * (-beta + 3 * η / 64) + (I - J + ηP) / 2 := by
      have hsum : D * (I - J + ηP) - (B : ℝ) * Real.log 2 ≤
          (((X + εr) * r + 1) / 2) * (I - J + ηP) -
            ((1 / X - εr) * r) * Real.log 2 := by linarith [hDboundC, hBboundC]
      have hexpand : (((X + εr) * r + 1) / 2) * (I - J + ηP) -
          ((1 / X - εr) * r) * Real.log 2 =
          r * ((X + εr) / 2 * (I - J + ηP) - (1 / X - εr) * Real.log 2) +
            (I - J + ηP) / 2 := by ring
      have hm := mul_le_mul_of_nonneg_left hcoefC hrpos.le
      linarith [hsum, hexpand, hm]
    have hD2le : D ^ 2 ≤ (X + 1) ^ 2 * r ^ 2 := by
      have h1 : D ≤ (X + 1) * r := by
        have hXeps2 : X + εr ≤ 2 * X := by linarith [hεr_le_X, hXpos]
        have hm := mul_le_mul_of_nonneg_right hXeps2 hrpos.le
        have h2 : (2 * X * r + 1) / 2 ≤ (X + 1) * r := by linarith [hXpos, hr1]
        linarith [hD_le'.le, hm, h2]
      have := pow_le_pow_left₀ hD_nonneg h1 2
      simpa [mul_pow] using this
    have hlogD_le : Real.log (K3 * D ^ 2) ≤ η / 8 * r := by
      have hle : K3 * D ^ 2 ≤ K3 * ((X + 1) ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_left hD2le hK3pos.le
      have hpos1 : 0 < K3 * D ^ 2 := mul_pos hK3pos (pow_pos hDpos 2)
      have hlog1 := Real.log_le_log hpos1 hle
      have hg : K3 * ((X + 1) ^ 2 * r ^ 2) = (K3 * (X + 1) ^ 2) * r ^ 2 := by ring
      rw [hg] at hlog1
      exact hlog1.trans (hR_log3 r hRlog3_r)
    have hlogKD3 : Real.log K3 + 2 * Real.log D = Real.log (K3 * D ^ 2) := by
      rw [Real.log_mul hK3pos.ne' (pow_ne_zero 2 hDpos.ne'), Real.log_pow]
      norm_num
    have hCC : (I - J + ηP) / 2 + (-5 * η / 64) * r ≤ 0 := hR_C r hRC_r
    have hlogC : Real.log K3 + 2 * Real.log D + D * (I - J + ηP) -
        (B : ℝ) * Real.log 2 ≤ -beta * r + η * r / 4 := by
      calc Real.log K3 + 2 * Real.log D + D * (I - J + ηP) - (B : ℝ) * Real.log 2
          = Real.log (K3 * D ^ 2) + (D * (I - J + ηP) - (B : ℝ) * Real.log 2) := by
              rw [hlogKD3]; ring
        _ ≤ (η / 8) * r + (r * (-beta + 3 * η / 64) + (I - J + ηP) / 2) := by
              linarith [hlogD_le, hlogC_main]
        _ = -beta * r + η * r / 4 + ((I - J + ηP) / 2 + (-5 * η / 64) * r) := by ring
        _ ≤ -beta * r + η * r / 4 := by linarith [hCC]
    have hT3_le : K3 * D ^ 2 * Real.exp (D * (I - J + ηP) - (B : ℝ) * Real.log 2) ≤
        Real.exp (-beta * r + η * r / 4) := by
      have hpos1 : 0 < K3 * D ^ 2 := mul_pos hK3pos (pow_pos hDpos 2)
      have hEq : K3 * D ^ 2 * Real.exp (D * (I - J + ηP) - (B : ℝ) * Real.log 2) =
          Real.exp (Real.log (K3 * D ^ 2) + (D * (I - J + ηP) - (B : ℝ) * Real.log 2)) := by
        rw [Real.exp_add, Real.exp_log hpos1]
      rw [hEq]
      apply Real.exp_le_exp.mpr
      rw [← hlogKD3]
      linarith [hlogC]
    -- Term D
    have hlogD4_le : Real.log (K4 * D ^ 2) ≤ η / 8 * r := by
      have hle : K4 * D ^ 2 ≤ K4 * ((X + 1) ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_left hD2le hK4pos.le
      have hpos1 : 0 < K4 * D ^ 2 := mul_pos hK4pos (pow_pos hDpos 2)
      have hlog1 := Real.log_le_log hpos1 hle
      have hg : K4 * ((X + 1) ^ 2 * r ^ 2) = (K4 * (X + 1) ^ 2) * r ^ 2 := by ring
      rw [hg] at hlog1
      exact hlog1.trans (hR_log4 r hRlog4_r)
    have hlogX : Real.log 2 / X = beta + (I - J) * X / 2 := by
      rw [hbeta]; linarith [hquant_rate]
    have hTnonneg : 0 ≤ (I - J) * X / 2 := by
      have hXhalf : 0 ≤ X / 2 := by positivity
      have h := mul_nonneg hgamma hXhalf
      convert h using 1
      ring
    have hneglogX : -Real.log 2 / X ≤ -beta := by
      have hge : beta ≤ Real.log 2 / X := by rw [hlogX]; linarith [hTnonneg]
      have h := neg_le_neg hge
      simpa [neg_div] using h
    have hcoefD : -(1 / X - εr) * Real.log 2 ≤ -beta + η / 64 := by
      have hid : -(1 / X - εr) * Real.log 2 = -Real.log 2 / X + εr * Real.log 2 := by ring
      rw [hid]; linarith [hneglogX, hεlog2]
    have hmainD : -((B : ℝ) * Real.log 2) ≤ r * (-beta + η / 64) := by
      have hid : -(((1 / X - εr) * r) * Real.log 2) =
          r * (-(1 / X - εr) * Real.log 2) := by ring
      have hm := mul_le_mul_of_nonneg_left hcoefD hrpos.le
      linarith [hBboundC, hid, hm]
    have hlogKD4 : Real.log K4 + 2 * Real.log D = Real.log (K4 * D ^ 2) := by
      rw [Real.log_mul hK4pos.ne' (pow_ne_zero 2 hDpos.ne'), Real.log_pow]
      norm_num
    have hlogD4 : Real.log K4 + 2 * Real.log D - (B : ℝ) * Real.log 2 ≤
        -beta * r + η * r / 4 := by
      calc Real.log K4 + 2 * Real.log D - (B : ℝ) * Real.log 2
          = Real.log (K4 * D ^ 2) - (B : ℝ) * Real.log 2 := by rw [hlogKD4]
        _ ≤ (η / 8) * r + r * (-beta + η / 64) := by linarith [hlogD4_le, hmainD]
        _ = -beta * r + η * r / 4 + (-(7 * η / 64) * r) := by ring
        _ ≤ -beta * r + η * r / 4 := by
            have : 0 ≤ (7 * η / 64) * r := by positivity
            linarith
    have hT4_le : K4 * D ^ 2 * Real.exp (-(B : ℝ) * Real.log 2) ≤
        Real.exp (-beta * r + η * r / 4) := by
      have hpos1 : 0 < K4 * D ^ 2 := mul_pos hK4pos (pow_pos hDpos 2)
      have hEq : K4 * D ^ 2 * Real.exp (-(B : ℝ) * Real.log 2) =
          Real.exp (Real.log (K4 * D ^ 2) + (-(B : ℝ) * Real.log 2)) := by
        rw [Real.exp_add, Real.exp_log hpos1]
      rw [hEq]
      apply Real.exp_le_exp.mpr
      rw [← hlogKD4]
      linarith [hlogD4]
    -- combine the four branches
    have hQ1 : SM * (Cs * Real.exp (D * (-J + 2 * ηP))) =
        K1 * Real.exp (D * (-J + 2 * ηP)) := by dsimp [K1]; ring
    have hQ2 : SM * ((308000 / 3 : ℝ) * q ^ n) = K2 * q ^ n := by dsimp [K2]; ring
    have hQ3 : epsBE B * gainNorm s *
        (2 * D * (Cs * (4 * D * Real.exp (D * (I - J + ηP))))) ≤
        K3 * D ^ 2 * Real.exp (D * (I - J + ηP) - (B : ℝ) * Real.log 2) := by
      have hEps := epsBE_le_two_mul_exp_neg hB1
      have hnonneg : 0 ≤ 8 * gainNorm s * Cs * D ^ 2 * Real.exp (D * (I - J + ηP)) := by
        have hg := hgain_pos.le
        have hc := hCs_pos.le
        have hD := hD_nonneg
        positivity
      have h1 : epsBE B * (8 * gainNorm s * Cs * D ^ 2 * Real.exp (D * (I - J + ηP))) ≤
          (2 * Real.exp (-(B : ℝ) * Real.log 2)) *
            (8 * gainNorm s * Cs * D ^ 2 * Real.exp (D * (I - J + ηP))) :=
        mul_le_mul_of_nonneg_right hEps hnonneg
      have hl : epsBE B * gainNorm s *
          (2 * D * (Cs * (4 * D * Real.exp (D * (I - J + ηP))))) =
          epsBE B * (8 * gainNorm s * Cs * D ^ 2 * Real.exp (D * (I - J + ηP))) := by ring
      have hr : (2 * Real.exp (-(B : ℝ) * Real.log 2)) *
          (8 * gainNorm s * Cs * D ^ 2 * Real.exp (D * (I - J + ηP))) =
          K3 * D ^ 2 * Real.exp (D * (I - J + ηP) - (B : ℝ) * Real.log 2) := by
        dsimp [K3]
        rw [show D * (I - J + ηP) - (B : ℝ) * Real.log 2 =
            D * (I - J + ηP) + (-((B : ℝ) * Real.log 2)) by ring, Real.exp_add]
        ring
      linarith [h1, hl, hr]
    have hQ4 : epsBE B * gainNorm s * (2 * D * (38500 * (n : ℝ))) ≤
        K4 * D ^ 2 * Real.exp (-(B : ℝ) * Real.log 2) := by
      have hEps := epsBE_le_two_mul_exp_neg hB1
      have hnonneg : 0 ≤ 77000 * gainNorm s * D * (n : ℝ) := by
        have hg := hgain_pos.le
        have hD := hD_nonneg
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        positivity
      have h1 : epsBE B * (77000 * gainNorm s * D * (n : ℝ)) ≤
          (2 * Real.exp (-(B : ℝ) * Real.log 2)) * (77000 * gainNorm s * D * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hEps hnonneg
      have hl : epsBE B * gainNorm s * (2 * D * (38500 * (n : ℝ))) =
          epsBE B * (77000 * gainNorm s * D * (n : ℝ)) := by ring
      have hnleD : (n : ℝ) ≤ D := by rw [hDeq]; linarith
      have h2 : (2 * Real.exp (-(B : ℝ) * Real.log 2)) * (77000 * gainNorm s * D * (n : ℝ)) ≤
          (2 * Real.exp (-(B : ℝ) * Real.log 2)) * (77000 * gainNorm s * D * D) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hg := hgain_pos.le
        have hD := hD_nonneg
        have hm := mul_le_mul_of_nonneg_left hnleD (by positivity : 0 ≤ 77000 * gainNorm s * D)
        linarith [hm]
      have hr : (2 * Real.exp (-(B : ℝ) * Real.log 2)) * (77000 * gainNorm s * D * D) =
          K4 * D ^ 2 * Real.exp (-(B : ℝ) * Real.log 2) := by
        dsimp [K4]; ring
      linarith [h1, hl, h2, hr]
    have hRHS_decomp : SM * (Cs * Real.exp (D * (-J + 2 * ηP)) +
          (308000 / 3 : ℝ) * q ^ n) +
        epsBE B * gainNorm s *
          (2 * D * (Cs * (4 * D * Real.exp (D * (I - J + ηP))) + 38500 * (n : ℝ))) =
        SM * (Cs * Real.exp (D * (-J + 2 * ηP))) +
          SM * ((308000 / 3 : ℝ) * q ^ n) +
          epsBE B * gainNorm s *
            (2 * D * (Cs * (4 * D * Real.exp (D * (I - J + ηP))))) +
          epsBE B * gainNorm s * (2 * D * (38500 * (n : ℝ))) := by ring
    have hcoef' : dualE s B coef ≤
        SM * (Cs * Real.exp (D * (-J + 2 * ηP)) +
          (308000 / 3 : ℝ) * q ^ n) +
        epsBE B * gainNorm s *
          (2 * D * (Cs * (4 * D * Real.exp (D * (I - J + ηP))) + 38500 * (n : ℝ))) := by
      simpa [hDdef] using hcoef
    have hRHS_le : SM * (Cs * Real.exp (D * (-J + 2 * ηP)) +
          (308000 / 3 : ℝ) * q ^ n) +
        epsBE B * gainNorm s *
          (2 * D * (Cs * (4 * D * Real.exp (D * (I - J + ηP))) + 38500 * (n : ℝ))) ≤
        K1 * Real.exp (D * (-J + 2 * ηP)) + K2 * q ^ n +
          K3 * D ^ 2 * Real.exp (D * (I - J + ηP) - (B : ℝ) * Real.log 2) +
          K4 * D ^ 2 * Real.exp (-(B : ℝ) * Real.log 2) := by
      rw [hRHS_decomp]
      linarith [hQ1, hQ2, hQ3, hQ4]
    have hsum4 : K1 * Real.exp (D * (-J + 2 * ηP)) + K2 * q ^ n +
          K3 * D ^ 2 * Real.exp (D * (I - J + ηP) - (B : ℝ) * Real.log 2) +
          K4 * D ^ 2 * Real.exp (-(B : ℝ) * Real.log 2) ≤
        4 * Real.exp (-beta * r + η * r / 4) := by
      linarith [hT1_le, hT2_le, hT3_le, hT4_le]
    have hfour_le : (4 : ℝ) ≤ Real.exp (η * r) := by
      have hr_thresh : 4 / η ≤ R0 := by
        have h1 : 4 / η ≤ max (4 / η) (8 * ((M0 : ℝ) + 1) / (3 * X)) := le_max_left _ _
        have h2 : 4 / η ≤ max 1 (max (4 / η) (8 * ((M0 : ℝ) + 1) / (3 * X))) :=
          le_trans h1 (le_max_right _ _)
        exact le_trans h2 (le_max_left _ _)
      have hηr : 4 ≤ η * r := by
        have h := lt_of_le_of_lt hr_thresh hR0lt
        have h' := (div_lt_iff₀ hη).mp h
        linarith [h']
      have h := Real.add_one_le_exp (η * r)
      linarith
    have hfinal : dualE s B coef ≤ Real.exp (-beta * r + 2 * η * r) := by
      have hEpos : 0 < Real.exp (-beta * r + η * r / 4) := Real.exp_pos _
      have hmul4 : 4 * Real.exp (-beta * r + η * r / 4) ≤
          Real.exp (η * r) * Real.exp (-beta * r + η * r / 4) := by
        have hm := mul_le_mul_of_nonneg_right hfour_le hEpos.le
        linarith [hm]
      calc dualE s B coef
          ≤ SM * (Cs * Real.exp (D * (-J + 2 * ηP)) +
              (308000 / 3 : ℝ) * q ^ n) +
              epsBE B * gainNorm s *
                (2 * D * (Cs * (4 * D * Real.exp (D * (I - J + ηP))) + 38500 * (n : ℝ))) := hcoef'
        _ ≤ K1 * Real.exp (D * (-J + 2 * ηP)) + K2 * q ^ n +
              K3 * D ^ 2 * Real.exp (D * (I - J + ηP) - (B : ℝ) * Real.log 2) +
              K4 * D ^ 2 * Real.exp (-(B : ℝ) * Real.log 2) := hRHS_le
        _ ≤ 4 * Real.exp (-beta * r + η * r / 4) := hsum4
        _ ≤ Real.exp (η * r) * Real.exp (-beta * r + η * r / 4) := hmul4
        _ = Real.exp (-beta * r + 5 * η * r / 4) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-beta * r + 2 * η * r) := by
            apply Real.exp_le_exp.mpr
            have hrη : 0 ≤ η * r := by positivity
            linarith [hrη]
    refine ⟨n, B, coef, hpallowed, hB1, ?_⟩
    have hsame : -r * (beta - η) + η * r = -beta * r + 2 * η * r := by ring
    rw [hsame]
    exact hfinal
