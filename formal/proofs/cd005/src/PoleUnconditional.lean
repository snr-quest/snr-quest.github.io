import SmallAllocationPole
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope

namespace CD005ScalarEnvelope

/-!
# Sharper analytic numerator bounds for the small-allocation pole estimate

The m3 reference development bounds `HfunC = Ffun ∘ gfun` by `77000` on the
disk of radius `2`.  Here we improve the constant to `8750` using the sharper
inside-disk bound `‖gfun y‖ ≤ 12` and a direct bound
`‖Afun u‖ ≤ 5/4` for `‖u‖ ≤ 12`.
-/

lemma fact_ge_fact_mul_pow6 (k : ℕ) :
    (Nat.factorial k : ℝ) * 6 ^ k ≤ (Nat.factorial (2 * k + 2) : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hfac : (Nat.factorial (2 * (k + 1) + 2) : ℝ) =
        (2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ) *
          (Nat.factorial (2 * k + 2) : ℝ) := by
      have h : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
      rw [h, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have hstep : (k + 1 : ℝ) * 6 ≤
        (2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hk : (0 : ℝ) ≤ ((Nat.factorial k : ℝ) * 6 ^ k) := by positivity
    calc (Nat.factorial (k + 1) : ℝ) * 6 ^ (k + 1)
        = ((k + 1 : ℝ) * 6) * ((Nat.factorial k : ℝ) * 6 ^ k) := by
          rw [Nat.factorial_succ]; push_cast; rw [pow_succ]; ring
      _ ≤ ((2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ)) *
            ((Nat.factorial k : ℝ) * 6 ^ k) :=
          mul_le_mul_of_nonneg_right hstep hk
      _ ≤ ((2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ)) *
            (Nat.factorial (2 * k + 2) : ℝ) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ) *
            (Nat.factorial (2 * k + 2) : ℝ) := by ring

lemma summable_t12 : Summable (fun k : ℕ => (12 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ)) := by
  have hsum := Real.summable_pow_div_factorial 2
  have hle : ∀ k : ℕ, (12 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) ≤
      (2 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    intro k
    have hden : (0 : ℝ) < (Nat.factorial (2 * k + 2) : ℝ) := by positivity
    rw [div_le_div_iff₀ hden (by positivity)]
    calc (12 : ℝ) ^ k * (Nat.factorial k : ℝ)
        = (2 : ℝ) ^ k * ((Nat.factorial k : ℝ) * 6 ^ k) := by
          rw [show (12 : ℝ) ^ k = (2 : ℝ) ^ k * 6 ^ k by rw [← mul_pow]; norm_num]
          ring
      _ ≤ (2 : ℝ) ^ k * (Nat.factorial (2 * k + 2) : ℝ) :=
          mul_le_mul_of_nonneg_left (fact_ge_fact_mul_pow6 k) (by positivity)
  exact Summable.of_nonneg_of_le (fun k => by positivity) hle hsum

lemma Afun_norm_le_12 {u : ℂ} (hu : ‖u‖ ≤ 12) : ‖Afun u‖ ≤ 5 / 4 := by
  have hsum := Afun_hasSum u
  have hterm : ∀ k : ℕ, ‖aCoef k * u ^ k‖ ≤
      (12 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) := by
    intro k
    rw [norm_mul, norm_pow]
    rw [show ‖aCoef k‖ = |aR k| by simp [aCoef, Complex.norm_real]]
    unfold aR
    have hnum : |(-1 : ℝ) ^ k| = 1 := by simp
    rw [abs_div, hnum, abs_of_pos (by positivity : (0:ℝ) < (Nat.factorial (2 * k + 2) : ℝ))]
    calc 1 / (Nat.factorial (2 * k + 2) : ℝ) * ‖u‖ ^ k
        ≤ 1 / (Nat.factorial (2 * k + 2) : ℝ) * (12 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu k) (by positivity)
      _ = (12 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) := by rw [one_div_mul_eq_div]
  have hterm_sum : Summable (fun k : ℕ => ‖aCoef k * u ^ k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm summable_t12
  have hval : ‖Afun u‖ ≤ ∑' k : ℕ, (12 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) := by
    calc ‖Afun u‖ = ‖∑' k : ℕ, aCoef k * u ^ k‖ := by rw [hsum.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖aCoef k * u ^ k‖ := norm_tsum_le_tsum_norm hterm_sum
      _ ≤ ∑' k : ℕ, (12 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) :=
            hterm_sum.tsum_le_tsum hterm summable_t12
  have hbound : ∑' k : ℕ, (12 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) ≤ 5 / 4 := by
    let f : ℕ → ℝ := fun k => (12 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ)
    have hf3 : f 3 = 3 / 70 := by
      dsimp [f]
      norm_num [Nat.factorial]
    have hratio : ∀ k : ℕ, f (k + 4) ≤ (2 / 15 : ℝ) * f (k + 3) := by
      intro k
      dsimp [f]
      have hfac : (Nat.factorial (2 * (k + 4) + 2) : ℝ) =
          (2 * (k + 4) + 2 : ℝ) * (2 * (k + 4) + 1 : ℝ) *
            (Nat.factorial (2 * (k + 3) + 2) : ℝ) := by
        have h : 2 * (k + 4) + 2 = (2 * (k + 3) + 2) + 1 + 1 := by omega
        rw [h, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hfac]
      have hdenpos : (0 : ℝ) < (Nat.factorial (2 * (k + 3) + 2) : ℝ) := by positivity
      have hbox : (12 : ℝ) ^ (k + 4) =
          (12 : ℝ) * (12 : ℝ) ^ (k + 3) := by rw [pow_succ]; ring
      rw [hbox]
      rw [div_le_iff₀ (by positivity)]
      have h2 : (2 / 15 : ℝ) * ((12 : ℝ) ^ (k + 3) /
          (Nat.factorial (2 * (k + 3) + 2) : ℝ)) *
          ((2 * (k + 4) + 2 : ℝ) * (2 * (k + 4) + 1 : ℝ) *
            (Nat.factorial (2 * (k + 3) + 2) : ℝ)) =
          (2 / 15 : ℝ) * (12 : ℝ) ^ (k + 3) *
            ((2 * (k + 4) + 2 : ℝ) * (2 * (k + 4) + 1 : ℝ)) := by
        field_simp [hdenpos.ne']
      rw [h2]
      have hk : (0 : ℝ) ≤ (12 : ℝ) ^ (k + 3) := by positivity
      have hbig : (9 : ℝ) ≤ (2 * (k + 4) + 2 : ℝ) * (2 * (k + 4) + 1 : ℝ) := by
        have : (0:ℝ) ≤ (k : ℝ) := by positivity
        nlinarith
      have hstep : (12 : ℝ) ≤ (2 / 15 : ℝ) *
          ((2 * (k + 4) + 2 : ℝ) * (2 * (k + 4) + 1 : ℝ)) := by
        nlinarith
      calc (12 : ℝ) * (12 : ℝ) ^ (k + 3)
          = (12 : ℝ) ^ (k + 3) * 12 := by ring
        _ ≤ (12 : ℝ) ^ (k + 3) * ((2 / 15 : ℝ) *
              ((2 * (k + 4) + 2 : ℝ) * (2 * (k + 4) + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep hk
        _ = (2 / 15 : ℝ) * (12 : ℝ) ^ (k + 3) *
              ((2 * (k + 4) + 2 : ℝ) * (2 * (k + 4) + 1 : ℝ)) := by ring
    have htail_term : ∀ k : ℕ, f (k + 3) ≤ f 3 * (2 / 15 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := hratio k
        calc f (k + 1 + 3) = f (k + 4) := by congr 1
          _ ≤ (2 / 15 : ℝ) * f (k + 3) := this
          _ ≤ (2 / 15 : ℝ) * (f 3 * (2 / 15 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = f 3 * (2 / 15 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hsum_tail : Summable (fun k : ℕ => f (k + 3)) :=
      ((summable_nat_add_iff 3).mpr summable_t12)
    have hgeo : Summable (fun k : ℕ => f 3 * (2 / 15 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htsum_le : ∑' k : ℕ, f (k + 3) ≤ ∑' k : ℕ, f 3 * (2 / 15 : ℝ) ^ k :=
      hsum_tail.tsum_le_tsum htail_term hgeo
    have hgeo_val : ∑' k : ℕ, f 3 * (2 / 15 : ℝ) ^ k = f 3 / (1 - 2 / 15) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hsplit : ∑' k : ℕ, f k = ∑ k ∈ Finset.range 3, f k + ∑' k : ℕ, f (k + 3) := by
      have h1 : HasSum (fun k : ℕ => f (k + 3))
          (∑' k : ℕ, f k - ∑ k ∈ Finset.range 3, f k) := by
        have h' := (hasSum_nat_add_iff' (f := f) (g := ∑' k : ℕ, f k) 3).mpr
          summable_t12.hasSum
        simpa using h'
      have := h1.tsum_eq
      linarith
    rw [hsplit]
    have hfirst : ∑ k ∈ Finset.range 3, f k = 6 / 5 := by
      dsimp [f]
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have htail_val : ∑' k : ℕ, f (k + 3) ≤ 9 / 182 := by
      refine htsum_le.trans ?_
      rw [hgeo_val, hf3]
      norm_num
    rw [hfirst]
    linarith
  exact hval.trans hbound

lemma Ffun_norm_le_12 {u : ℂ} (hu : ‖u‖ ≤ 12) : ‖Ffun u‖ ≤ 8750 := by
  unfold Ffun
  rw [norm_div]
  have hA := Afun_norm_le_12 hu
  have hu20 : ‖u‖ ≤ 20 := le_trans hu (by norm_num)
  have hQ := QserC_norm_ge hu20
  have hQpos : 0 < ‖QserC u‖ := lt_of_lt_of_le (by norm_num) hQ
  have hinv : ‖QserC u‖⁻¹ ≤ 7000 := by
    rw [inv_le_comm₀ hQpos (by norm_num)]
    simpa using hQ
  calc ‖Afun u‖ / ‖QserC u‖ = ‖Afun u‖ * ‖QserC u‖⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (5 / 4) * 7000 := by
        apply mul_le_mul hA hinv (inv_nonneg.mpr hQpos.le) (by norm_num)
    _ = 8750 := by norm_num

lemma HfunC_norm_le_8750 {y : ℂ} (hy : ‖y‖ ≤ 7 / 5) : ‖HfunC y‖ ≤ 8750 := by
  have hy2 : ‖y‖ < 2 := by linarith
  have hg := gfun_norm_le_lt_two hy2
  exact Ffun_norm_le_12 hg

lemma cauchy_iteratedDeriv_bound_8750 (n : ℕ) :
    ‖iteratedDeriv n HfunC 0‖ ≤ (n.factorial : ℝ) * 8750 / (7 / 5 : ℝ) ^ n := by
  have hR : (0 : ℝ) < 7 / 5 := by norm_num
  have hRne : (7 / 5 : ℝ) ≠ 0 := hR.ne'
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) (7 / 5 : ℝ), ‖HfunC z‖ ≤ 8750 := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact HfunC_norm_le_8750 (le_of_eq hz)
  have hp2 : ∀ z ∈ Metric.sphere (0 : ℂ) (7 / 5 : ℝ),
      ‖(1 / (z - 0) ^ (n + 1)) • HfunC z‖ ≤ 8750 / ((7 / 5 : ℝ) ^ (n + 1)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hCz := hC z (by rw [Metric.mem_sphere, dist_zero_right]; exact hz)
    rw [sub_zero, norm_smul, norm_div, norm_one, norm_pow, hz]
    calc 1 / (7 / 5 : ℝ) ^ (n + 1) * ‖HfunC z‖
        ≤ 1 / (7 / 5 : ℝ) ^ (n + 1) * 8750 := by
            apply mul_le_mul_of_nonneg_left hCz (by positivity)
      _ = 8750 / ((7 / 5 : ℝ) ^ (n + 1)) := by ring
  have hci := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hR n HfunC_diffContOnCl
  have hnz : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hpiz : (2 * π * I : ℂ) ≠ 0 := by
    have h1 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [Complex.ext_iff, h1]
  have hscalar : (n.factorial : ℂ) * (2 * π * I)⁻¹ *
      ((2 * π * I) / (n.factorial : ℂ)) = 1 := by
    field_simp [hnz, hpiz]
  have hq : iteratedDeriv n HfunC 0 =
      (n.factorial : ℂ) • (2 * π * I)⁻¹ •
        ∮ z in C(0, 7 / 5), (1 / (z - 0) ^ (n + 1)) • HfunC z := by
    rw [hci, smul_smul, smul_smul, hscalar, one_smul]
  have hbound := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z : ℂ => (1 / (z - 0) ^ (n + 1)) • HfunC z)
    (c := 0) (R := (7 / 5 : ℝ)) (C := 8750 / (7 / 5 : ℝ) ^ (n + 1)) hR.le hp2
  have hstep : ‖iteratedDeriv n HfunC 0‖ ≤
      (n.factorial : ℝ) * ((7 / 5 : ℝ) * (8750 / (7 / 5 : ℝ) ^ (n + 1))) := by
    rw [hq]
    calc ‖(n.factorial : ℂ) • ((2 * π * I)⁻¹ •
          ∮ z in C(0, 7 / 5), (1 / (z - 0) ^ (n + 1)) • HfunC z)‖
        = ‖(n.factorial : ℂ)‖ * ‖(2 * π * I)⁻¹ •
            ∮ z in C(0, 7 / 5), (1 / (z - 0) ^ (n + 1)) • HfunC z‖ :=
            norm_smul _ _
      _ = (n.factorial : ℝ) * ‖(2 * π * I)⁻¹ •
            ∮ z in C(0, 7 / 5), (1 / (z - 0) ^ (n + 1)) • HfunC z‖ := by
            have hfacnorm : ‖(n.factorial : ℂ)‖ = (n.factorial : ℝ) := by simp
            rw [hfacnorm]
      _ ≤ (n.factorial : ℝ) * ((7 / 5 : ℝ) * (8750 / (7 / 5 : ℝ) ^ (n + 1))) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
  refine hstep.trans_eq ?_
  field_simp [hRne]
  ring

lemma hTaylor_norm_le_8750 (k : ℕ) : ‖hTaylor k‖ ≤ 8750 / (7 / 5 : ℝ) ^ k := by
  unfold hTaylor
  rw [norm_mul, norm_inv]
  have hfac : ‖(Nat.factorial k : ℂ)‖ = (Nat.factorial k : ℝ) := by simp
  rw [hfac]
  have hlc := cauchy_iteratedDeriv_bound_8750 k
  calc (Nat.factorial k : ℝ)⁻¹ * ‖iteratedDeriv k HfunC 0‖
      ≤ (Nat.factorial k : ℝ)⁻¹ * ((Nat.factorial k : ℝ) * 8750 / (7 / 5 : ℝ) ^ k) := by
        apply mul_le_mul_of_nonneg_left hlc (by positivity)
    _ = 8750 / (7 / 5 : ℝ) ^ k := by
        have hpos : (Nat.factorial k : ℝ) ≠ 0 := by positivity
        field_simp [hpos]

#print axioms CD005ScalarEnvelope.cauchy_iteratedDeriv_bound_8750
#print axioms CD005ScalarEnvelope.hTaylor_norm_le_8750

lemma HfunC_taylor_error_8750 {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) (N : ℕ) :
    ‖HfunC (y : ℂ) - (((PH N).eval y : ℝ) : ℂ)‖ ≤
      2 * (8750 / (1 - y / (7 / 5 : ℝ))) * (y / (7 / 5 : ℝ)) ^ (N + 1) := by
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
      8750 * (y / (7 / 5 : ℝ)) ^ (k + M) := by
    intro k
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    calc ‖hTaylor (k + M)‖ * y ^ (k + M)
        ≤ (8750 / (7 / 5 : ℝ) ^ (k + M)) * y ^ (k + M) :=
          mul_le_mul_of_nonneg_right (hTaylor_norm_le_8750 (k + M)) (pow_nonneg hy0.le _)
      _ = 8750 * (y / (7 / 5 : ℝ)) ^ (k + M) := by
          simp only [div_eq_mul_inv, mul_pow, inv_pow]
          ring
  have hgeo0 : Summable (fun k : ℕ => (8750 * (y / (7 / 5 : ℝ)) ^ M) *
      (y / (7 / 5 : ℝ)) ^ k) :=
    (summable_geometric_of_lt_one hratio0 hreal).mul_left _
  have hgeo : Summable (fun k : ℕ => 8750 * (y / (7 / 5 : ℝ)) ^ (k + M)) := by
    convert hgeo0 using 1
    ext k
    rw [pow_add]
    ring
  have hnormsum : Summable (fun k : ℕ => ‖hTaylor (k + M) * (y : ℂ) ^ (k + M)‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) htail_term hgeo
  have htail_norm : ‖HfunC (y : ℂ) - low‖ ≤
      8750 * (y / (7 / 5 : ℝ)) ^ M / (1 - y / (7 / 5 : ℝ)) := by
    rw [← hsplit.tsum_eq]
    calc ‖∑' k : ℕ, hTaylor (k + M) * (y : ℂ) ^ (k + M)‖
        ≤ ∑' k : ℕ, ‖hTaylor (k + M) * (y : ℂ) ^ (k + M)‖ :=
            norm_tsum_le_tsum_norm hnormsum
      _ ≤ ∑' k : ℕ, 8750 * (y / (7 / 5 : ℝ)) ^ (k + M) :=
            hnormsum.tsum_le_tsum htail_term hgeo
      _ = 8750 * (y / (7 / 5 : ℝ)) ^ M / (1 - y / (7 / 5 : ℝ)) := by
            have hcongr : (fun k : ℕ => 8750 * (y / (7 / 5 : ℝ)) ^ (k + M)) =
                fun k : ℕ => (8750 * (y / (7 / 5 : ℝ)) ^ M) *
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
      2 * (8750 * (y / (7 / 5 : ℝ)) ^ M / (1 - y / (7 / 5 : ℝ))) := by
    rw [hsplit_norm]
    calc ‖(HfunC (y : ℂ) - low) + (low - (((PH N).eval y : ℝ) : ℂ))‖
        ≤ ‖HfunC (y : ℂ) - low‖ + ‖low - (((PH N).eval y : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖HfunC (y : ℂ) - low‖ + ‖HfunC (y : ℂ) - low‖ :=
            add_le_add (le_refl ‖HfunC (y : ℂ) - low‖) hlow_sub_norm
      _ = 2 * ‖HfunC (y : ℂ) - low‖ := by ring
      _ ≤ 2 * (8750 * (y / (7 / 5 : ℝ)) ^ M / (1 - y / (7 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_left htail_norm (by norm_num)
  refine hfinal.trans_eq ?_
  rw [hM]
  ring


lemma target_transport_band_bound_8750 (s : ℝ) (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (N : ℕ) (hN : 1 ≤ N) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    |target s z - (3072 / zScale s) / (R s - z) - (Qg s N).eval z| ≤
      (2 * 8750 / (7 / 5 : ℝ)) / (1 - yBandMax s / (7 / 5 : ℝ)) *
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
  have herr := HfunC_taylor_error_8750 hypos hyhalf N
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
    _ ≤ (2 * (8750 / (1 - y / (7 / 5 : ℝ))) * (y / (7 / 5 : ℝ)) ^ (N + 1)) / y := by
        exact div_le_div_of_nonneg_right herr hypos.le
    _ = (2 * (8750 / (7 / 5 : ℝ))) * ((y / (7 / 5 : ℝ)) ^ N / (1 - y / (7 / 5 : ℝ))) := by
        have hyne : y ≠ 0 := hypos.ne'
        rw [pow_succ]
        field_simp [hyne]
    _ ≤ (2 * (8750 / (7 / 5 : ℝ))) *
          ((yBandMax s / (7 / 5 : ℝ)) ^ N / (1 - yBandMax s / (7 / 5 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = (2 * 8750 / (7 / 5 : ℝ)) / (1 - yBandMax s / (7 / 5 : ℝ)) *
          (yBandMax s / (7 / 5 : ℝ)) ^ N := by
        field_simp


#print axioms CD005ScalarEnvelope.HfunC_taylor_error_8750
#print axioms CD005ScalarEnvelope.target_transport_band_bound_8750

#print axioms CD005ScalarEnvelope.Afun_norm_le_12
#print axioms CD005ScalarEnvelope.Ffun_norm_le_12
#print axioms CD005ScalarEnvelope.HfunC_norm_le_8750

end CD005ScalarEnvelope
