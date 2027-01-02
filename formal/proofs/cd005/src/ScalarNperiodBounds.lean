import ScalarBounds
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

open CD005Interval

/-! ### Elementary numeric helpers -/

lemma asinhR_log_le {x : ℝ} (hx : 0 < x) : Real.log (2 * x) ≤ asinhR x := by
  unfold asinhR
  apply Real.log_le_log (by positivity)
  have hx2 : 0 ≤ x := hx.le
  have hs : x ≤ Real.sqrt (1 + x ^ 2) := by
    rw [Real.le_sqrt hx2 (by positivity)]
    nlinarith
  linarith

lemma asinhR_le_of_arg_le {x U : ℝ} (hx : 0 ≤ x) (harg : x + Real.sqrt (1 + x ^ 2) ≤ U) :
    asinhR x ≤ Real.log U := by
  unfold asinhR
  exact Real.log_le_log (asinhR_pos_arg x) harg

lemma le_log_of_exp_le {y r : ℝ} (hy : 0 < y) (h : Real.exp r ≤ y) : r ≤ Real.log y :=
  (Real.le_log_iff_exp_le hy).mpr h

lemma log_le_of_le_exp {y r : ℝ} (hy : 0 < y) (h : y ≤ Real.exp r) : Real.log y ≤ r :=
  (Real.log_le_iff_le_exp hy).mpr h

lemma exp_bound_small (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n) (B : ℝ)
    (hB : (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      x ^ n * (n + 1) / ((n.factorial : ℝ) * n) ≤ B) :
    Real.exp x ≤ B :=
  (Real.exp_bound' hx0 hx1 hn).trans hB

/-- Fundamental identity for the elementary `cos/sqrt` quadrature. -/
lemma integral_inv_sqrt_quad {d U a : ℝ} (hd : 0 < d) (hU : 0 < U) (ha : 0 ≤ a) :
    (∫ θ in (0 : ℝ)..a, 1 / Real.sqrt (d + U * θ ^ 2)) =
      (1 / Real.sqrt U) * asinhR (a * Real.sqrt U / Real.sqrt d) := by
  let F : ℝ → ℝ := fun θ => (1 / Real.sqrt U) * asinhR (θ * Real.sqrt U / Real.sqrt d)
  have hUpos : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hdpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hderiv : ∀ θ ∈ Set.Ioo 0 a,
      HasDerivAt F (1 / Real.sqrt (d + U * θ ^ 2)) θ := by
    intro θ _
    have hlin : HasDerivAt (fun θ : ℝ => θ * Real.sqrt U / Real.sqrt d)
        (Real.sqrt U / Real.sqrt d) θ := by
      simpa using ((hasDerivAt_id θ).mul_const (Real.sqrt U)).div_const (Real.sqrt d)
    have hcomp := (hasDerivAt_asinhR (θ * Real.sqrt U / Real.sqrt d)).comp θ hlin
    have hmul := hcomp.const_mul (1 / Real.sqrt U)
    have heq : (1 / Real.sqrt U) * ((1 / Real.sqrt (1 + (θ * Real.sqrt U / Real.sqrt d) ^ 2)) *
        (Real.sqrt U / Real.sqrt d)) = 1 / Real.sqrt (d + U * θ ^ 2) := by
      have harg : 1 + (θ * Real.sqrt U / Real.sqrt d) ^ 2 =
          (d + U * θ ^ 2) / d := by
        field_simp [hdpos.ne']
        rw [Real.sq_sqrt hU.le, Real.sq_sqrt hd.le]
        field_simp [hdpos.ne']
      rw [harg, Real.sqrt_div (by positivity : (0:ℝ) ≤ d + U * θ ^ 2) d]
      have hsqd : Real.sqrt d ≠ 0 := hdpos.ne'
      have hsqU : Real.sqrt U ≠ 0 := hUpos.ne'
      have hpos2 : 0 < Real.sqrt (d + U * θ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hsqd, hsqU, hpos2.ne']
    have hmul' : HasDerivAt (fun y : ℝ => (1 / Real.sqrt U) * asinhR (y * Real.sqrt U / Real.sqrt d))
        ((1 / Real.sqrt U) * ((1 / Real.sqrt (1 + (θ * Real.sqrt U / Real.sqrt d) ^ 2)) *
          (Real.sqrt U / Real.sqrt d))) θ := by
      simpa [Function.comp_def] using hmul
    convert hmul' using 1
    exact heq.symm
  have hFcont : ContinuousOn F (Set.Icc 0 a) := by
    have hasinh_cont : Continuous asinhR := by
      unfold asinhR
      exact ((continuous_id.add ((continuous_const.add (continuous_id.pow 2)).sqrt)).log
        (fun x => (asinhR_pos_arg x).ne'))
    have hc : Continuous F := by
      dsimp [F]
      exact continuous_const.mul (hasinh_cont.comp (((continuous_id.mul continuous_const).div_const _)))
    exact hc.continuousOn
  have hint : IntervalIntegrable (fun θ : ℝ => 1 / Real.sqrt (d + U * θ ^ 2)) volume 0 a := by
    have hcont : Continuous (fun θ : ℝ => 1 / Real.sqrt (d + U * θ ^ 2)) := by
      apply Continuous.div
      · exact continuous_const
      · fun_prop
      · intro θ; positivity
    exact hcont.intervalIntegrable 0 a
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hFcont hderiv hint
  rw [hFTC]
  simp [F, asinhR]

lemma Is_eq_asinhR_Abar {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    Is (Abar s) s = 2 * asinhR (Real.sqrt ((-1 - Abar s) / 2)) := by
  have hop := window_mem_open hs
  have hA_lt : Abar s < -1 := Abar_lt_neg_one hop.1 hop.2
  have hU : 0 < -1 - Abar s := by linarith
  rw [Is_eq_theta_le (Abar s) s hA_lt le_rfl]
  have hpt : ∀ᵐ θ : ℝ ∂(volume : MeasureTheory.Measure ℝ),
      θ ∈ Set.uIoc (0 : ℝ) (π / 2) →
      gIth (Abar s) s θ = 2 * Real.sqrt (-1 - Abar s) * Real.sin θ /
        Real.sqrt (2 + (-1 - Abar s) * Real.cos θ ^ 2) := by
    apply Eventually.of_forall
    intro θ hθ
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ π / 2)] at hθ
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hθ0 : 0 < θ := hθ.1
    have hθ2 : θ ≤ π / 2 := hθ.2
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ0, Real.pi_pos], by linarith [hθ2, Real.pi_pos]⟩
    set U : ℝ := -1 - Abar s with hUdef
    have hUpos : 0 < U := by rw [hUdef]; linarith
    have hfirst : (Abar s + U * Real.sin θ ^ 2) - Abar s = U * Real.sin θ ^ 2 := by ring
    have hcos_sq : 2 + (-1 - Abar s) * Real.cos θ ^ 2 =
        2 + U * Real.cos θ ^ 2 := by rw [hUdef]
    unfold gIth
    rw [hfirst, hcos_sq]
    have hsq : Real.sqrt ((U * Real.sin θ ^ 2) * (2 + U * Real.cos θ ^ 2)) =
        Real.sqrt U * Real.sin θ * Real.sqrt (2 + U * Real.cos θ ^ 2) := by
      rw [show (U * Real.sin θ ^ 2) * (2 + U * Real.cos θ ^ 2) =
          U * (Real.sin θ ^ 2 * (2 + U * Real.cos θ ^ 2)) by ring,
        Real.sqrt_mul hU.le,
        Real.sqrt_mul (by positivity : (0:ℝ) ≤ Real.sin θ ^ 2),
        Real.sqrt_sq_eq_abs, abs_of_nonneg hsin.le]
      ring
    rw [hsq]
    have hsu : Real.sqrt U ≠ 0 := (Real.sqrt_pos.mpr hUpos).ne'
    have hsd : Real.sqrt (2 + U * Real.cos θ ^ 2) ≠ 0 := by positivity
    field_simp [hsu, hsd, hsin.ne']
    rw [Real.sq_sqrt hU.le]
  have hint1 := intervalIntegral.integral_congr_ae hpt
  rw [hint1]
  -- change variable theta -> pi/2 - phi
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun φ : ℝ => 2 * Real.sqrt (-1 - Abar s) * Real.cos φ /
      Real.sqrt (2 + (-1 - Abar s) * Real.sin φ ^ 2))
    (a := (0 : ℝ)) (b := π / 2) (d := π / 2)
  have hsimp1 : (π / 2 : ℝ) - π / 2 = 0 := by ring
  have hsimp2 : (π / 2 : ℝ) - 0 = π / 2 := by ring
  rw [hsimp1, hsimp2] at hsub
  let f : ℝ → ℝ := fun φ => 2 * Real.sqrt (-1 - Abar s) * Real.cos φ /
      Real.sqrt (2 + (-1 - Abar s) * Real.sin φ ^ 2)
  have hS : (∫ θ in (0 : ℝ)..(π / 2),
      2 * Real.sqrt (-1 - Abar s) * Real.sin θ /
        Real.sqrt (2 + (-1 - Abar s) * Real.cos θ ^ 2)) =
      ∫ θ in (0 : ℝ)..(π / 2), f (π / 2 - θ) := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp [f]
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hsub' : (∫ θ in (0 : ℝ)..(π / 2), f (π / 2 - θ)) =
      ∫ φ in (0 : ℝ)..(π / 2), f φ := by
    simpa using hsub
  rw [hS, hsub']
  exact integral_cos_sqrt_identity hU

lemma exp_24_ge : (1101 : ℝ) / 100 ≤ Real.exp (12 / 5) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 5) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_48_le : Real.exp (24 / 5) ≤ (122 : ℝ) := by
  have h6 : Real.exp (24 / 5) = Real.exp (4 / 5) ^ 6 := by
    have := Real.exp_nat_mul (4 / 5 : ℝ) 6
    convert this using 1
    norm_num
  rw [h6]
  have h := Real.exp_bound' (x := (4 / 5 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h 6
  norm_num at hpow ⊢
  linarith

lemma asinhR_ge_31_40 {x : ℝ} (hx : (86 : ℝ) / 100 ≤ x) :
    (31 : ℝ) / 40 ≤ asinhR x := by
  unfold asinhR
  have hx0 : 0 < x := by norm_num at hx ⊢; linarith
  have hsqrt : (1318 : ℝ) / 1000 ≤ Real.sqrt (1 + x ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hx2 : ((86 : ℝ) / 100) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 86 / 100) hx 2
    norm_num at hx2 ⊢
    linarith
  have harg : (2178 : ℝ) / 1000 ≤ x + Real.sqrt (1 + x ^ 2) := by linarith
  have hlog : (31 : ℝ) / 40 ≤ Real.log ((2178 : ℝ) / 1000) := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2178 / 1000)]
    have h := Real.exp_bound' (x := (31 / 40 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    norm_num
    linarith
  exact le_trans hlog (Real.log_le_log (by norm_num) harg)

lemma Js_lower_near {s c : ℝ} (hs : s ∈ Icc sLo sHi) (hAc : Abar s < c)
    (hc60 : c ≤ -60) :
    (1519 : ℝ) / 1000 ≤ Js c s := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  have hA_tight := Abar_window_tight hs
  have hR_tight := Rbar_window_tight hs
  have hc1 : c < -1 := by linarith
  set v : ℝ := Rbar s - 1 with hvdef
  have hvpos : 0 < v := by rw [hvdef]; linarith
  set K : ℝ := Real.sqrt ((1 - c) / (Rbar s - Abar s)) with hKdef
  have hK : (49 : ℝ) / 50 ≤ K := by
    rw [hKdef]
    have hratio : ((49 : ℝ) / 50) ^ 2 ≤ (1 - c) / (Rbar s - Abar s) := by
      have hdenpos : 0 < Rbar s - Abar s := by linarith
      rw [le_div_iff₀ hdenpos]
      have hRA : Rbar s - Abar s ≤ (1259 : ℝ) / 20 := by
        have := hR_tight.2; have := hA_tight.1; linarith
      have h1c : (61 : ℝ) ≤ 1 - c := by linarith
      nlinarith
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 49 / 50) (by positivity)]
    exact hratio
  -- theta integral representation
  rw [Js_eq_theta_le c s hAc.le hc1 hR1]
  -- pointwise lower comparison
  let L : ℝ → ℝ := fun θ => K * (2 * Real.sqrt v * Real.cos θ /
      Real.sqrt (2 + v * Real.sin θ ^ 2))
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hLcont : ContinuousOn L (Icc 0 (π / 2)) := by
    have hcont : Continuous L := by
      change Continuous (fun θ : ℝ => K * (2 * Real.sqrt v * Real.cos θ /
        Real.sqrt (2 + v * Real.sin θ ^ 2)))
      have hcos : Continuous (fun θ : ℝ => Real.cos θ) := Real.continuous_cos
      have hsin2 : Continuous (fun θ : ℝ => Real.sin θ ^ 2) := Real.continuous_sin.pow 2
      have hnum : Continuous (fun θ : ℝ => 2 * Real.sqrt v * Real.cos θ) :=
        (continuous_const.mul continuous_const).mul hcos
      have hden : Continuous (fun θ : ℝ => Real.sqrt (2 + v * Real.sin θ ^ 2)) :=
        (continuous_const.add (continuous_const.mul hsin2)).sqrt
      exact continuous_const.mul (hnum.div hden (fun θ => by positivity))
    exact hcont.continuousOn
  have hLint : IntervalIntegrable L volume 0 (π / 2) :=
    hLcont.intervalIntegrable_of_Icc hpi
  have hGint : IntervalIntegrable (fun θ : ℝ => gJth c s θ) volume 0 (π / 2) :=
    (continuousOn_gJth c s hAc hc1 hR1).intervalIntegrable_of_Icc hpi
  have hpoint : ∀ θ ∈ Icc (0 : ℝ) (π / 2), L θ ≤ gJth c s θ := by
    intro θ hθ
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hsin2 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    set t : ℝ := 1 + v * Real.sin θ ^ 2 with htdef
    have ht1 : 1 ≤ t := by rw [htdef]; nlinarith
    have htR : t ≤ Rbar s := by rw [htdef, hvdef]; nlinarith [Real.sin_sq_le_one θ]
    have htc : 0 < t - c := by linarith
    have htA : 0 < t - Abar s := by linarith
    have hratio : (1 - c) / (Rbar s - Abar s) ≤ (t - c) / (t - Abar s) := by
      rw [div_le_div_iff₀ (by linarith : 0 < Rbar s - Abar s) htA]
      nlinarith
    have hsqrt_ratio : K ≤ Real.sqrt (t - c) / Real.sqrt (t - Abar s) := by
      rw [hKdef, ← Real.sqrt_div htc.le]
      exact Real.sqrt_le_sqrt hratio
    have hfac : 0 ≤ 2 * Real.sqrt v * Real.cos θ / Real.sqrt (2 + v * Real.sin θ ^ 2) := by
      have hRpos : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
      positivity
    have hmul := mul_le_mul_of_nonneg_right hsqrt_ratio hfac
    -- identify RHS with gJth
    have hg : gJth c s θ = (2 * Real.sqrt v * Real.cos θ / Real.sqrt (2 + v * Real.sin θ ^ 2)) *
        (Real.sqrt (t - c) / Real.sqrt (t - Abar s)) := by
      unfold gJth
      rw [show Rbar s - 1 = v from hvdef.symm]
      have htA' : 1 + v * Real.sin θ ^ 2 - Abar s = t - Abar s := by rw [htdef]
      have htc' : t - c = 1 + v * Real.sin θ ^ 2 - c := by rw [htdef]
      rw [htA', htc']
      have hden : Real.sqrt ((t - Abar s) * (2 + v * Real.sin θ ^ 2)) =
          Real.sqrt (t - Abar s) * Real.sqrt (2 + v * Real.sin θ ^ 2) := by
        rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ t - Abar s)]
      rw [hden]
      field_simp [Real.sqrt_pos.mpr htA |>.ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 + v * Real.sin θ ^ 2)).ne']
    simp only [L]
    rw [hg]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hmono := intervalIntegral.integral_mono_on hpi hLint hGint hpoint
  have hLval : (∫ θ in (0 : ℝ)..(π / 2), L θ) = K * (2 * asinhR (Real.sqrt (v / 2))) := by
    dsimp [L]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact integral_cos_sqrt_identity hvpos
  rw [hLval] at hmono
  have hvlow : (148 : ℝ) / 100 ≤ v := by
    rw [hvdef]; linarith [hR_tight.1]
  have hsqrtlow : (86 : ℝ) / 100 ≤ Real.sqrt (v / 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    linarith
  have hasinh : (31 : ℝ) / 40 ≤ asinhR (Real.sqrt (v / 2)) :=
    asinhR_ge_31_40 hsqrtlow
  have htwo : (31 : ℝ) / 20 ≤ 2 * asinhR (Real.sqrt (v / 2)) := by linarith
  have hK2 : (1519 : ℝ) / 1000 ≤ K * ((31 : ℝ) / 20) := by
    have := mul_le_mul hK htwo (by norm_num) (by linarith [show (0:ℝ) ≤ K from le_trans (by norm_num) hK])
    norm_num at this ⊢
    linarith
  have hKnonneg : 0 ≤ K := by linarith
  have : K * ((31 : ℝ) / 20) ≤ K * (2 * asinhR (Real.sqrt (v / 2))) := by
    exact mul_le_mul_of_nonneg_left htwo hKnonneg
  linarith

lemma Is_upper_near {s c : ℝ} (hs : s ∈ Icc sLo sHi) (hAc : Abar s < c)
    (hc60 : c ≤ -60) :
    Is c s ≤ (24 : ℝ) / 5 := by
  have hA_tight := Abar_window_tight hs
  have hc0mem := c0Fun_mem_bracket hs
  have hc0low : ratio (-55) 10 ≤ c0Fun s := hc0mem.1
  have hc0low' : (-(55 : ℝ) / 10) ≤ c0Fun s := hc0low
  have hc0_le : c ≤ c0Fun s := by linarith
  have hanti := Is_strictAnti_Icc_Abar_c0 hs
  have hleA : Is c s ≤ Is (Abar s) s := by
    rcases eq_or_lt_of_le hAc.le with hEq | hlt
    · rw [hEq]
    · exact le_of_lt (hanti ⟨le_rfl, le_trans hAc.le hc0_le⟩ ⟨hAc.le, hc0_le⟩ hAc)
  refine hleA.trans ?_
  rw [Is_eq_asinhR_Abar hs]
  have hUlow : (-1 : ℝ) - Abar s ≤ (5945 : ℝ) / 100 := by
    have := hA_tight.1
    norm_num at this ⊢
    linarith
  have hUpos : 0 < -1 - Abar s := by
    have h := Abar_lt_neg_one (window_mem_open hs).1 (window_mem_open hs).2
    linarith
  set x : ℝ := Real.sqrt ((-1 - Abar s) / 2) with hxdef
  have hx2 : x ^ 2 = (-1 - Abar s) / 2 := by
    rw [hxdef, Real.sq_sqrt (by positivity)]
  have hx_nonneg : 0 ≤ x := by rw [hxdef]; positivity
  have hx_sq_le : x ^ 2 ≤ (29725 : ℝ) / 1000 := by
    rw [hx2]; linarith
  have hx_le : x ≤ (546 : ℝ) / 100 := by
    rw [hxdef]
    have harg : (-1 - Abar s) / 2 ≤ ((546 : ℝ) / 100) ^ 2 := by
      norm_num; linarith
    calc Real.sqrt ((-1 - Abar s) / 2) ≤ Real.sqrt (((546 : ℝ) / 100) ^ 2) :=
          Real.sqrt_le_sqrt harg
      _ = (546 : ℝ) / 100 := Real.sqrt_sq (by norm_num)
  have hsqrt_le : Real.sqrt (1 + x ^ 2) ≤ (5544 : ℝ) / 1000 := by
    have harg : 1 + x ^ 2 ≤ ((5544 : ℝ) / 1000) ^ 2 := by
      norm_num at hx_sq_le ⊢; linarith
    calc Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (((5544 : ℝ) / 1000) ^ 2) :=
          Real.sqrt_le_sqrt harg
      _ = (5544 : ℝ) / 1000 := Real.sqrt_sq (by norm_num)
  have hsum : x + Real.sqrt (1 + x ^ 2) ≤ (11004 : ℝ) / 1000 := by linarith
  have hasinh : asinhR x ≤ (12 : ℝ) / 5 := by
    unfold asinhR
    have hlog1 : Real.log (x + Real.sqrt (1 + x ^ 2)) ≤ Real.log ((11004 : ℝ) / 1000) :=
      Real.log_le_log (asinhR_pos_arg x) hsum
    have hlog2 : Real.log ((11004 : ℝ) / 1000) ≤ (12 : ℝ) / 5 := by
      apply log_le_of_le_exp (y := (11004 : ℝ) / 1000) (by norm_num)
      have he := exp_24_ge
      norm_num at he ⊢
      linarith
    exact le_trans hlog1 hlog2
  linarith

lemma cos_sq_three_pi_eight_le : Real.cos (3 * π / 8) ^ 2 ≤ (3 : ℝ) / 20 := by
  have h8 := sin_cos_pi_div_eight_bounds
  obtain ⟨hs8l, hs8u, _, _⟩ := h8
  have hcos_eq : Real.cos (3 * π / 8) = Real.sin (π / 8) := by
    have harg : 3 * π / 8 = π / 2 - π / 8 := by ring
    rw [harg, Real.cos_pi_div_two_sub]
  rw [hcos_eq]
  have hs8pos : 0 ≤ Real.sin (π / 8) := by linarith
  have hs8sq : Real.sin (π / 8) ^ 2 ≤ ((383 : ℝ) / 1000) ^ 2 := by
    have hlt : Real.sin (π / 8) ≤ (383 : ℝ) / 1000 := by
      have := hs8u
      norm_num at this ⊢
      linarith
    exact pow_le_pow_left₀ hs8pos hlt 2
  norm_num at hs8sq ⊢
  linarith

lemma IsDeriv_abs_ge_near {s c : ℝ} (hs : s ∈ Icc sLo sHi) (hAc : Abar s < c)
    (hδ : c - Abar s ≤ 1 / 56) :
    (47 : ℝ) / 500 ≤ -IsDeriv c s := by
  have hop := window_mem_open hs
  have hA_tight := Abar_window_tight hs
  have hc1 : c < -1 := by
    have := hA_tight.2
    linarith
  have hc60 : c ≤ -60 := by
    have := hA_tight.2
    linarith
  rw [neg_IsDeriv_eq c s]
  let u : ℝ := -1 - c
  let δ : ℝ := c - Abar s
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hδle : δ ≤ (1 : ℝ) / 56 := hδ
  have hu_le : u ≤ (5945 : ℝ) / 100 := by
    have := hA_tight.2
    dsimp [u]; linarith
  have hu_ge : (5928 : ℝ) / 100 ≤ u := by
    have hcb : c ≤ -(603 : ℝ) / 10 + 1 / 56 := by
      have := hA_tight.2; linarith
    dsimp [u]
    linarith
  have hA_lo := hA_tight.1
  have hδu_le : δ + u ≤ (5945 : ℝ) / 100 := by
    dsimp [δ, u]
    linarith
  -- integrand properties
  have hQI_pos : ∀ θ : ℝ, 0 < QI c s θ := fun θ => QI_pos hAc hc1 θ
  have hcontQI : Continuous (fun θ : ℝ => QI c s θ) := continuous_QI c s
  have hfcont : Continuous (fun θ : ℝ => 1 / Real.sqrt (QI c s θ)) := by
    apply Continuous.div continuous_const
    · exact hcontQI.sqrt
    · intro θ; exact (Real.sqrt_pos.mpr (hQI_pos θ)).ne'
  let θ0 : ℝ := 3 * π / 8
  have hpi := pi_bounds
  have hθ0pos : 0 < θ0 := by
    dsimp [θ0]; positivity
  have hθ0le : θ0 ≤ π / 2 := by
    dsimp [θ0]; nlinarith [hpi.2]
  have hθ0_ge : (471 : ℝ) / 400 ≤ θ0 := by
    dsimp [θ0]; nlinarith [hpi.1]
  have hpt : 0 ≤ π / 2 - θ0 := by linarith
  have hint1 : IntervalIntegrable (fun θ : ℝ => 1 / Real.sqrt (QI c s θ)) volume 0 θ0 :=
    hfcont.intervalIntegrable 0 θ0
  have hint2 : IntervalIntegrable (fun θ : ℝ => 1 / Real.sqrt (QI c s θ)) volume θ0 (π / 2) :=
    hfcont.intervalIntegrable θ0 (π / 2)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [← hsplit]
  -- LEFT INTERVAL lower bound
  have hQI_eq : ∀ θ : ℝ, QI c s θ = (δ + u * Real.sin θ ^ 2) * (2 + u * Real.cos θ ^ 2) := by
    intro θ
    unfold QI
    dsimp [δ, u]
    ring
  have hleft_pt : ∀ θ ∈ Icc (0 : ℝ) θ0,
      (1 / Real.sqrt (2 + u)) * (1 / Real.sqrt (δ + u * θ ^ 2)) ≤
        1 / Real.sqrt (QI c s θ) := by
    intro θ hθ
    have hθle : θ ≤ π / 2 := le_trans hθ.2 hθ0le
    have hsinle : Real.sin θ ≤ θ := Real.sin_le hθ.1
    have hsinpos : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos])
    have hsin2le : Real.sin θ ^ 2 ≤ θ ^ 2 := by nlinarith [hsinpos, hsinle, hθ.1]
    have hcos2le : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    have hfac1pos : 0 < δ + u * θ ^ 2 := by
      have : 0 ≤ u * θ ^ 2 := by positivity
      linarith
    have hfac2pos : 0 < 2 + u := by linarith
    have hQIle : QI c s θ ≤ (δ + u * θ ^ 2) * (2 + u) := by
      rw [hQI_eq θ]
      apply mul_le_mul
      · have := mul_le_mul_of_nonneg_left hsin2le hu_pos.le; linarith
      · have := mul_le_mul_of_nonneg_left hcos2le hu_pos.le; linarith
      · positivity
      · positivity
    have hsqrt_le : Real.sqrt (QI c s θ) ≤ Real.sqrt (2 + u) * Real.sqrt (δ + u * θ ^ 2) := by
      have hpos : 0 ≤ (δ + u * θ ^ 2) * (2 + u) := by positivity
      calc Real.sqrt (QI c s θ) ≤ Real.sqrt ((δ + u * θ ^ 2) * (2 + u)) :=
            Real.sqrt_le_sqrt hQIle
        _ = Real.sqrt (2 + u) * Real.sqrt (δ + u * θ ^ 2) := by
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ δ + u * θ ^ 2)]; ring
    have hposA : 0 < Real.sqrt (2 + u) := Real.sqrt_pos.mpr (by linarith)
    have hposB : 0 < Real.sqrt (δ + u * θ ^ 2) := Real.sqrt_pos.mpr hfac1pos
    have hposQI : 0 < Real.sqrt (QI c s θ) := Real.sqrt_pos.mpr (hQI_pos θ)
    have hposAB : 0 < Real.sqrt (2 + u) * Real.sqrt (δ + u * θ ^ 2) := mul_pos hposA hposB
    have hrec := one_div_le_one_div_of_le hposQI hsqrt_le
    have heq : (1 / Real.sqrt (2 + u)) * (1 / Real.sqrt (δ + u * θ ^ 2)) =
        1 / (Real.sqrt (2 + u) * Real.sqrt (δ + u * θ ^ 2)) := by
      field_simp [hposA.ne', hposB.ne']
    rw [heq]
    exact hrec
  let gL : ℝ → ℝ := fun θ => (1 / Real.sqrt (2 + u)) * (1 / Real.sqrt (δ + u * θ ^ 2))
  have hgLcont : ContinuousOn gL (Icc 0 θ0) := by
    have hcont : Continuous gL := by
      change Continuous (fun θ : ℝ => (1 / Real.sqrt (2 + u)) *
        (1 / Real.sqrt (δ + u * θ ^ 2)))
      apply Continuous.mul continuous_const
      apply Continuous.div continuous_const
      · exact (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sqrt
      · intro θ
        exact (Real.sqrt_pos.mpr (by
          have : 0 ≤ u * θ ^ 2 := by positivity
          linarith)).ne' 
    exact hcont.continuousOn
  have hgLint : IntervalIntegrable gL volume 0 θ0 :=
    hgLcont.intervalIntegrable_of_Icc (le_of_lt hθ0pos)
  have hmonoL := intervalIntegral.integral_mono_on (le_of_lt hθ0pos) hgLint hint1 hleft_pt
  have hLval : (∫ θ in (0 : ℝ)..θ0, gL θ) =
      (1 / Real.sqrt (2 + u)) * ((1 / Real.sqrt u) * asinhR (θ0 * Real.sqrt u / Real.sqrt δ)) := by
    dsimp [gL]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact integral_inv_sqrt_quad hδpos hu_pos (le_of_lt hθ0pos)
  rw [hLval] at hmonoL
  -- lower bounds on the three factors
  have hC0 : (25 : ℝ) / 196 ≤ 1 / Real.sqrt (2 + u) := by
    have hsqrt_le : Real.sqrt (2 + u) ≤ (196 : ℝ) / 25 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 196 / 25)]
      norm_num
      linarith
    have hpos : 0 < Real.sqrt (2 + u) := Real.sqrt_pos.mpr (by linarith)
    have := one_div_le_one_div_of_le hpos hsqrt_le
    simpa [one_div] using this
  have hCU : (25 : ℝ) / 193 ≤ 1 / Real.sqrt u := by
    have hsqrt_le : Real.sqrt u ≤ (193 : ℝ) / 25 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 193 / 25)]
      norm_num
      linarith
    have hpos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have := one_div_le_one_div_of_le hpos hsqrt_le
    simpa [one_div] using this
  have harg_ge : (61 : ℝ) ≤ θ0 * Real.sqrt u / Real.sqrt δ := by
    have hsqU : (7696 : ℝ) / 1000 ≤ Real.sqrt u := by
      rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 7696 / 1000) (by positivity)]
      norm_num
      linarith
    have hsqrtδ_le : Real.sqrt δ ≤ (1 : ℝ) / 7 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 7)]
      norm_num
      linarith
    have hsqrtδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδpos
    have hinvδ : (7 : ℝ) ≤ 1 / Real.sqrt δ := by
      have := one_div_le_one_div_of_le hsqrtδ_pos hsqrtδ_le
      simpa [one_div] using this
    have hmul1 : (471 : ℝ) / 400 * ((7696 : ℝ) / 1000) ≤ θ0 * Real.sqrt u :=
      mul_le_mul hθ0_ge hsqU (by norm_num) (by linarith)
    have hmul2 : ((471 : ℝ) / 400 * ((7696 : ℝ) / 1000)) * 7 ≤
        θ0 * Real.sqrt u * (1 / Real.sqrt δ) :=
      mul_le_mul hmul1 hinvδ (by norm_num) (by positivity)
    have heq : θ0 * Real.sqrt u / Real.sqrt δ = θ0 * Real.sqrt u * (1 / Real.sqrt δ) := by
      ring
    rw [heq]
    norm_num at hmul2 ⊢
    linarith
  have hasinh : (24 : ℝ) / 5 ≤ asinhR (θ0 * Real.sqrt u / Real.sqrt δ) := by
    have hxpos : 0 < θ0 * Real.sqrt u / Real.sqrt δ := by
      have : 0 < θ0 := hθ0pos
      have : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδpos
      positivity
    have h1 := asinhR_log_le hxpos
    have h2 : Real.log 122 ≤ Real.log (2 * (θ0 * Real.sqrt u / Real.sqrt δ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h3 : (24 : ℝ) / 5 ≤ Real.log 122 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 122)]
      exact exp_48_le
    linarith
  have hleft_ge : (750 : ℝ) / 9457 ≤ ∫ θ in (0 : ℝ)..θ0, gL θ := by
    rw [hLval]
    have hCUpos : 0 ≤ (1 : ℝ) / Real.sqrt u := by positivity
    have hprod1 : ((25 : ℝ) / 196) * ((25 : ℝ) / 193) ≤
        (1 / Real.sqrt (2 + u)) * (1 / Real.sqrt u) :=
      mul_le_mul hC0 hCU (by norm_num) (by positivity)
    have hprod2 : (((25 : ℝ) / 196) * ((25 : ℝ) / 193)) * ((24 : ℝ) / 5) ≤
        (1 / Real.sqrt (2 + u)) * ((1 / Real.sqrt u) * asinhR (θ0 * Real.sqrt u / Real.sqrt δ)) := by
      have := mul_le_mul hprod1 hasinh (by norm_num) (by positivity)
      nlinarith
    norm_num at hprod2 ⊢
    linarith
  -- RIGHT INTERVAL lower bound
  have hright_pt : ∀ θ ∈ Icc θ0 (π / 2), (1 : ℝ) / 26 ≤ 1 / Real.sqrt (QI c s θ) := by
    intro θ hθ
    have hθ2 : θ ≤ π / 2 := hθ.2
    have hθ1 : θ0 ≤ θ := hθ.1
    have hθpi : θ ≤ π := by linarith [hθ2, Real.pi_pos]
    have hcosle : Real.cos θ ≤ Real.cos θ0 := by
      have hmem0 : θ0 ∈ Icc (0 : ℝ) π :=
        ⟨le_of_lt hθ0pos, by linarith [hθ0le, Real.pi_pos]⟩
      have hmemθ : θ ∈ Icc (0 : ℝ) π :=
        ⟨le_trans (le_of_lt hθ0pos) hθ1, hθpi⟩
      exact Real.antitoneOn_cos hmem0 hmemθ hθ1
    have hθpi2 : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ1, hθ0pos, Real.pi_pos], hθ2⟩
    have hθ0pi2 : 0 ≤ Real.cos θ0 :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ0pos, Real.pi_pos], hθ0le⟩
    have hcos2le : Real.cos θ ^ 2 ≤ Real.cos θ0 ^ 2 := by
      have := pow_le_pow_left₀ hθpi2 hcosle 2
      exact this
    have hcosθ0_sq : Real.cos θ0 ^ 2 ≤ (3 : ℝ) / 20 := by
      have heq : θ0 = 3 * π / 8 := rfl
      rw [heq]
      exact cos_sq_three_pi_eight_le
    have hcos2le2 : Real.cos θ ^ 2 ≤ (3 : ℝ) / 20 := le_trans hcos2le hcosθ0_sq
    have hQIle : QI c s θ ≤ (676 : ℝ) := by
      rw [hQI_eq θ]
      have hfac1 : δ + u * Real.sin θ ^ 2 ≤ (5945 : ℝ) / 100 := by
        have hsin2le1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
        have := mul_le_mul_of_nonneg_left hsin2le1 hu_pos.le
        linarith
      have hfac2 : 2 + u * Real.cos θ ^ 2 ≤ (4367 : ℝ) / 400 := by
        have := mul_le_mul_of_nonneg_left hcos2le2 hu_pos.le
        norm_num at this ⊢
        linarith
      have hf1pos : 0 ≤ δ + u * Real.sin θ ^ 2 := by
        have : 0 ≤ u * Real.sin θ ^ 2 := by positivity
        linarith
      have hf2pos : 0 ≤ 2 + u * Real.cos θ ^ 2 := by
        have : 0 ≤ u * Real.cos θ ^ 2 := by positivity
        linarith
      have hm := mul_le_mul hfac1 hfac2 hf2pos (by norm_num : (0:ℝ) ≤ 5945 / 100)
      norm_num at hm ⊢
      linarith
    have hsqrt_le : Real.sqrt (QI c s θ) ≤ 26 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 26)]
      norm_num
      linarith
    have hpos : 0 < Real.sqrt (QI c s θ) := Real.sqrt_pos.mpr (hQI_pos θ)
    have := one_div_le_one_div_of_le hpos hsqrt_le
    simpa [one_div] using this
  have hgRint : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / 26) volume θ0 (π / 2) :=
    intervalIntegrable_const
  have hmonoR := intervalIntegral.integral_mono_on hθ0le hgRint hint2 hright_pt
  have hRval : (∫ θ in θ0..(π / 2), (1 : ℝ) / 26) = (π / 2 - θ0) / 26 := by
    simp [div_eq_mul_inv]
  have hmonoR' : (π / 2 - θ0) / 26 ≤ ∫ θ in θ0..(π / 2), 1 / Real.sqrt (QI c s θ) := by
    have htmp := hmonoR
    rw [hRval] at htmp
    simpa [one_div] using htmp
  have hright_ge : (157 : ℝ) / 10400 ≤ ∫ θ in θ0..(π / 2), 1 / Real.sqrt (QI c s θ) := by
    have hlen : (157 : ℝ) / 400 ≤ π / 2 - θ0 := by
      dsimp [θ0]
      nlinarith [hpi.1]
    have hdiv : (157 : ℝ) / 400 / 26 ≤ (π / 2 - θ0) / 26 :=
      div_le_div_of_nonneg_right hlen (by norm_num)
    norm_num at hdiv
    simpa [one_div] using le_trans hdiv hmonoR' 
  have hsum : (47 : ℝ) / 500 ≤
      (∫ θ in (0 : ℝ)..θ0, gL θ) + (∫ θ in θ0..(π / 2), 1 / Real.sqrt (QI c s θ)) := by
    have hrat : (47 : ℝ) / 500 ≤ (750 : ℝ) / 9457 + (157 : ℝ) / 10400 := by norm_num
    linarith
  -- rewrite the left integral as the actual integrand integral
  have hpoint_eq : ∀ θ ∈ Icc (0 : ℝ) θ0,
      (1 / Real.sqrt (QI c s θ)) = (fun θ => 1 / Real.sqrt (QI c s θ)) θ := fun _ _ => rfl
  -- replace gL integral by lower comparison directly
  calc (47 : ℝ) / 500 ≤ (∫ θ in (0 : ℝ)..θ0, gL θ) +
        (∫ θ in θ0..(π / 2), 1 / Real.sqrt (QI c s θ)) := hsum
    _ ≤ (∫ θ in (0 : ℝ)..θ0, 1 / Real.sqrt (QI c s θ)) +
        (∫ θ in θ0..(π / 2), 1 / Real.sqrt (QI c s θ)) := by
      have := intervalIntegral.integral_mono_on (le_of_lt hθ0pos) hgLint hint1 hleft_pt
      linarith

/-- Sharper `Qreal ≥ 1` criterion used in the near-`Abar` strip. -/
lemma one_le_Qreal_of_gap56 (c A θ : ℝ) (hc : c < -1) (hc_le : c ≤ -(115 : ℝ) / 2)
    (hgap : (1 : ℝ) / 56 ≤ c - A) : 1 ≤ Qreal c A θ := by
  set u : ℝ := -1 - c with hudef
  set δ : ℝ := c - A with hδdef
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hδ0 : 0 < (1 : ℝ) / 56 := by norm_num
  have hδpos : 0 < δ := lt_of_lt_of_le hδ0 hgap
  set y : ℝ := Real.sin θ ^ 2 with hydef
  have hy0 : 0 ≤ y := sq_nonneg _
  have hy1 : y ≤ 1 := Real.sin_sq_le_one θ
  have hq : Qreal c A θ = (δ + u * y) * (2 + u * (1 - y)) := by
    unfold Qreal
    dsimp [u, δ, y]
    ring
  rw [hq]
  have hq0 : (1 : ℝ) ≤ δ * (2 + u) := by
    have h2 : (2 + u) = 1 - c := by dsimp [u]; ring
    rw [h2]
    have h1c : (58 : ℝ) ≤ 1 - c := by linarith [hc_le]
    nlinarith [hδpos, hgap, h1c]
  have hq1 : (1 : ℝ) ≤ (δ + u) * 2 := by
    have hu_low : (113 : ℝ) / 2 ≤ u := by dsimp [u]; linarith
    nlinarith [hδpos, hu_low]
  -- concavity comparison
  have hconv : (1 - y) * (δ * (2 + u)) + y * ((δ + u) * 2) ≤ (δ + u * y) * (2 + u * (1 - y)) := by
    have : (δ + u * y) * (2 + u * (1 - y)) -
        ((1 - y) * (δ * (2 + u)) + y * ((δ + u) * 2)) = u ^ 2 * y * (1 - y) := by ring
    have hnn : 0 ≤ u ^ 2 * y * (1 - y) := by positivity
    linarith
  have hlow : 1 ≤ (1 - y) * (δ * (2 + u)) + y * ((δ + u) * 2) := by
    have h1 : (1 - y) * 1 ≤ (1 - y) * (δ * (2 + u)) :=
      mul_le_mul_of_nonneg_left hq0 (by linarith)
    have h2 : y * 1 ≤ y * ((δ + u) * 2) :=
      mul_le_mul_of_nonneg_left hq1 hy0
    have hsum := add_le_add h1 h2
    linarith
  linarith

lemma JsDeriv_abs_le_near {s c : ℝ} (hs : s ∈ Icc sLo sHi) (hAc : Abar s < c)
    (hδ : c - Abar s ≤ 1 / 56) :
    -JsDeriv c s ≤ (57 : ℝ) / 4000 := by
  have hop := window_mem_open hs
  have hA_tight := Abar_window_tight hs
  have hc1 : c < -1 := by
    have := hA_tight.2; linarith
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  have hbound := JsDeriv_bound c s hs hAc hc1 hR1
  have hneg := JsDeriv_neg c s hAc hc1 hR1
  have hnum : Real.sqrt (Rbar s - 1) ≤ (1225 : ℝ) / 1000 := by
    have hle : Rbar s - 1 ≤ ((1225 : ℝ) / 1000) ^ 2 := by
      have := hA_tight; have := Rbar_window_tight hs
      norm_num; linarith [Rbar_window_tight hs |>.2]
    calc Real.sqrt (Rbar s - 1) ≤ Real.sqrt (((1225 : ℝ) / 1000) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = (1225 : ℝ) / 1000 := Real.sqrt_sq (by norm_num)
  have hden : (86 : ℝ) ≤ Real.sqrt (2 * (1 - Abar s) * (1 - c)) := by
    have hposarg : 0 ≤ 2 * (1 - Abar s) * (1 - c) := by
      have h1 : 0 < 1 - Abar s := by linarith [hA_tight.2]
      have h2 : 0 < 1 - c := by linarith
      positivity
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 86) hposarg]
    norm_num
    have h1A : (61 : ℝ) ≤ 1 - Abar s := by linarith [hA_tight.2]
    have h1c : (61 : ℝ) ≤ 1 - c := by
      have hcb : c ≤ -(603 : ℝ) / 10 + 1 / 56 := by linarith [hA_tight.2, hδ]
      linarith
    nlinarith
  have hdenpos : 0 < Real.sqrt (2 * (1 - Abar s) * (1 - c)) := by
    apply Real.sqrt_pos.mpr
    have : 0 < 1 - Abar s := by linarith [hA_tight.2]
    have : 0 < 1 - c := by linarith
    positivity
  have hratio : Real.sqrt (Rbar s - 1) / Real.sqrt (2 * (1 - Abar s) * (1 - c)) ≤
      (57 : ℝ) / 4000 := by
    rw [div_le_iff₀ hdenpos]
    have hstep : (57 : ℝ) / 4000 * 86 ≤
        (57 : ℝ) / 4000 * Real.sqrt (2 * (1 - Abar s) * (1 - c)) :=
      mul_le_mul_of_nonneg_left hden (by norm_num)
    have hnum2 : Real.sqrt (Rbar s - 1) ≤ (57 : ℝ) / 4000 * 86 := by
      norm_num at hnum ⊢
      linarith
    linarith
  exact hbound.trans hratio

lemma Nperiod_pos_near_Abar {s c : ℝ} (hs : s ∈ Icc sLo sHi) (hAc : Abar s < c)
    (hδ : c - Abar s ≤ 1 / 56) :
    0 < Nperiod c s := by
  have hA_tight := Abar_window_tight hs
  have hc60 : c ≤ -60 := by
    have hcb : c ≤ -(603 : ℝ) / 10 + 1 / 56 := by linarith [hA_tight.2, hδ]
    linarith
  have hc1 : c < -1 := by linarith
  have hJlo : (1519 : ℝ) / 1000 ≤ Js c s := Js_lower_near hs hAc hc60
  have hIup : Is c s ≤ (24 : ℝ) / 5 := Is_upper_near hs hAc hc60
  have hJd := JsDeriv_abs_le_near hs hAc hδ
  have hId := IsDeriv_abs_ge_near hs hAc hδ
  have hIpos : 0 < Is c s := Is_pos hAc hc1
  have hJpos : 0 < Js c s := Js_pos hAc hc1 (one_lt_Rbar (window_mem_open hs).1 (window_mem_open hs).2)
  have hIdpos : 0 < -IsDeriv c s := by linarith [hId]
  unfold Nperiod
  have hJsDneg := JsDeriv_neg c s hAc hc1 (one_lt_Rbar (window_mem_open hs).1 (window_mem_open hs).2)
  have hIsDneg := IsDeriv_neg c s hAc hc1
  have hlow : (1519 : ℝ) / 1000 * ((47 : ℝ) / 500) ≤ Js c s * (-IsDeriv c s) :=
    mul_le_mul hJlo hId (by norm_num) (by linarith)
  have hhigh : 2 * (-JsDeriv c s) * Is c s ≤ 2 * ((57 : ℝ) / 4000) * ((24 : ℝ) / 5) := by
    have h1 : -JsDeriv c s ≤ 57/4000 := hJd
    have h2 : 0 < -JsDeriv c s := by linarith
    have hIpos' : 0 ≤ Is c s := hIpos.le
    nlinarith [mul_le_mul h1 hIup hIpos' (by norm_num : (0:ℝ) ≤ 57/4000)]
  have hgap : 2 * ((57 : ℝ) / 4000) * ((24 : ℝ) / 5) <
      (1519 : ℝ) / 1000 * ((47 : ℝ) / 500) := by norm_num
  -- rewrite target
  have hrew : 2 * JsDeriv c s * Is c s - Js c s * IsDeriv c s =
      Js c s * (-IsDeriv c s) - 2 * (-JsDeriv c s) * Is c s := by ring
  rw [hrew]
  linarith

end CD005Scalar
