import ScalarIntervalFacts
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

/-- Elementary inverse hyperbolic sine, defined by log without importing Arsinh. -/
noncomputable def asinhR (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (1 + x ^ 2))

lemma asinhR_pos_arg (x : ℝ) : 0 < x + Real.sqrt (1 + x ^ 2) := by
  have hy : 0 ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  rcases le_total 0 x with hx | hx
  · positivity
  · have hlt : -x < Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ -x)]
      apply Real.sqrt_lt_sqrt
      · nlinarith
      · nlinarith
    linarith

lemma hasDerivAt_asinhR (x : ℝ) :
    HasDerivAt asinhR (1 / Real.sqrt (1 + x ^ 2)) x := by
  have hy : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpoly : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    have h := hasDerivAt_pow 2 x
    have hder : ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x := by norm_num
    rw [hder] at h
    simpa [add_comm] using h.const_add 1
  have hsqrt := hpoly.sqrt (ne_of_gt (by positivity : (0 : ℝ) < 1 + x ^ 2))
  have h2 : HasDerivAt (fun y : ℝ => Real.sqrt (1 + y ^ 2))
      ((2 * x) / (2 * Real.sqrt (1 + x ^ 2))) x := hsqrt
  have h3 : HasDerivAt (fun y : ℝ => y + Real.sqrt (1 + y ^ 2))
      (1 + (2 * x) / (2 * Real.sqrt (1 + x ^ 2))) x := by
    have h := (hasDerivAt_id x).add h2
    convert h using 1
    funext y; simp
  have hd : 1 + (2 * x) / (2 * Real.sqrt (1 + x ^ 2)) = 1 + x / Real.sqrt (1 + x ^ 2) := by
    field_simp [hy.ne']
  rw [hd] at h3
  have hlog := h3.log (ne_of_gt (asinhR_pos_arg x))
  unfold asinhR
  convert hlog using 1
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)
  field_simp [hy.ne', (asinhR_pos_arg x).ne']
  nlinarith

lemma Abar_window_tight {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    (-(1209 : ℝ) / 20) < Abar s ∧ Abar s < (-(603 : ℝ) / 10) := by
  -- -151/4 = -37.75? Oops fix later
  have h8 := sin_cos_pi_div_eight_bounds
  have hw := sin_cos_pi_mul_window_bounds hs
  obtain ⟨hs8l, hs8u, hc8l, hc8u⟩ := h8
  obtain ⟨hwl, hwu, hcl, hcu⟩ := hw
  have hdenpos : 0 < Real.sin (π / 8) * Real.sin (π * s) := by
    have h1 : 0 < Real.sin (π / 8) := by linarith
    have h2 : 0 < Real.sin (π * s) := by linarith
    positivity
  unfold Abar
  constructor
  · -- Abar > -60.45  <=> (1 + c8 cos)/(s8 sin) < 60.36
    have hlt : (1 + Real.cos (π / 8) * Real.cos (π * s)) /
        (Real.sin (π / 8) * Real.sin (π * s)) < 60.45 := by
      rw [div_lt_iff₀ hdenpos]
      have hnum : 1 + Real.cos (π / 8) * Real.cos (π * s) <
          1 + (92387954 : ℝ) / 100000000 * ((9966 : ℝ) / 10000) := by nlinarith
      have hden : (38268342 : ℝ) / 100000000 * ((8305 : ℝ) / 100000) <
          Real.sin (π / 8) * Real.sin (π * s) := by nlinarith
      have hkey : 1 + (92387954 : ℝ) / 100000000 * ((9966 : ℝ) / 10000) <
          60.45 * ((38268342 : ℝ) / 100000000 * ((8305 : ℝ) / 100000)) := by norm_num
      nlinarith
    linarith
  · -- Abar < -60.3 <=> 60.3 < (1+c8 cos)/(s8 sin)
    have hgt : (60.3 : ℝ) < (1 + Real.cos (π / 8) * Real.cos (π * s)) /
        (Real.sin (π / 8) * Real.sin (π * s)) := by
      rw [lt_div_iff₀ hdenpos]
      have hnum : 1 + (92387953 : ℝ) / 100000000 * ((9965 : ℝ) / 10000) <
          1 + Real.cos (π / 8) * Real.cos (π * s) := by nlinarith
      have hden : Real.sin (π / 8) * Real.sin (π * s) <
          (38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000) := by nlinarith
      have hkey : 60.3 * ((38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000)) <
          1 + (92387953 : ℝ) / 100000000 * ((9965 : ℝ) / 10000) := by norm_num
      nlinarith
    linarith

lemma Rbar_window_tight {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    (248 : ℝ) / 100 < Rbar s ∧ Rbar s < (5 : ℝ) / 2 := by
  refine ⟨?_, Rbar_window_coarse hs⟩
  have h8 := sin_cos_pi_div_eight_bounds
  have hw := sin_cos_pi_mul_window_bounds hs
  obtain ⟨hs8l, hs8u, hc8l, hc8u⟩ := h8
  obtain ⟨hwl, hwu, hcl, hcu⟩ := hw
  have hdenpos : 0 < Real.sin (π / 8) * Real.sin (π * s) := by
    have h1 : 0 < Real.sin (π / 8) := by linarith
    have h2 : 0 < Real.sin (π * s) := by linarith
    positivity
  unfold Rbar
  rw [lt_div_iff₀ hdenpos]
  have hnum : 1 - (92387954 : ℝ) / 100000000 * ((9966 : ℝ) / 10000) <
      1 - Real.cos (π / 8) * Real.cos (π * s) := by nlinarith
  have hden : Real.sin (π / 8) * Real.sin (π * s) <
      (38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000) := by nlinarith
  have hkey : (248 : ℝ) / 100 * ((38268344 : ℝ) / 100000000 * ((8321 : ℝ) / 100000)) <
      1 - (92387954 : ℝ) / 100000000 * ((9966 : ℝ) / 10000) := by norm_num
  nlinarith


lemma integral_cos_sqrt_identity {v : ℝ} (hv : 0 < v) :
    (∫ θ in (0 : ℝ)..(π / 2),
        2 * Real.sqrt v * Real.cos θ / Real.sqrt (2 + v * Real.sin θ ^ 2)) =
      2 * asinhR (Real.sqrt (v / 2)) := by
  let g : ℝ → ℝ := fun u => 2 * Real.sqrt v / Real.sqrt (2 + v * u ^ 2)
  have hcont : ContinuousOn (fun θ : ℝ => Real.sin θ) (Set.uIcc 0 (π / 2)) :=
    Real.continuous_sin.continuousOn
  have hderiv : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)),
      HasDerivAt (fun θ : ℝ => Real.sin θ) (Real.cos θ) θ := by
    intro θ _; exact Real.hasDerivAt_sin θ
  have hnonneg : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)), 0 ≤ Real.cos θ := by
    intro θ hθ
    rw [min_eq_left (by linarith [Real.pi_pos]), max_eq_right (by linarith [Real.pi_pos])] at hθ
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := π / 2) (f := fun θ : ℝ => Real.sin θ)
    (f' := fun θ : ℝ => Real.cos θ) (g := g) hcont hderiv hnonneg
  have hL : (∫ x in (0 : ℝ)..(π / 2), (g ∘ fun θ : ℝ => Real.sin θ) x * Real.cos x) =
      (∫ θ in (0 : ℝ)..(π / 2),
        2 * Real.sqrt v * Real.cos θ / Real.sqrt (2 + v * Real.sin θ ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [Function.comp_apply, g]
    ring
  have hR : (∫ u in Real.sin (0 : ℝ)..Real.sin (π / 2), g u) =
      ∫ u in (0 : ℝ)..1, 2 * Real.sqrt v / Real.sqrt (2 + v * u ^ 2) := by
    rw [Real.sin_zero, Real.sin_pi_div_two]
  rw [hL, hR] at hsub
  rw [hsub]
  -- FTC for the antiderivative 2 * arsinh (u * sqrt (v/2))
  set a : ℝ := Real.sqrt (v / 2) with hadef
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
  let F : ℝ → ℝ := fun u => 2 * asinhR (u * a)
  have hFderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (g u) u := by
    intro u _
    have hlin : HasDerivAt (fun u : ℝ => u * a) a u := by
      simpa using (hasDerivAt_id u).mul_const a
    have hcomp := (hasDerivAt_asinhR (u * a)).comp u hlin
    have hder2 := hcomp.const_mul 2
    have hder2' : HasDerivAt (fun y : ℝ => 2 * asinhR (y * a))
        (2 * (((Real.sqrt (1 + (u * a) ^ 2))⁻¹) * a)) u := by
      simpa [Function.comp_def] using hder2
    have h1 : 1 + (u * a) ^ 2 = 1 + v * u ^ 2 / 2 := by
      rw [hadef, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ v / 2)]
      ring
    have h2 : Real.sqrt (2 + v * u ^ 2) = Real.sqrt 2 * Real.sqrt (1 + v * u ^ 2 / 2) := by
      rw [show 2 + v * u ^ 2 = 2 * (1 + v * u ^ 2 / 2) by ring,
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hsqv : Real.sqrt v = Real.sqrt 2 * a := by
      rw [hadef, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      ring
    have heq : (2 : ℝ) * (((Real.sqrt (1 + (u * a) ^ 2))⁻¹) * a) = g u := by
      simp only [g]
      rw [h1, h2, hsqv]
      have h2pos : 0 < Real.sqrt (1 + v * u ^ 2 / 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [h2pos.ne', hs2pos.ne']
    convert hder2' using 1
    exact heq.symm
  have hasinh_cont : Continuous asinhR := by
    unfold asinhR
    have hargcont : Continuous (fun x : ℝ => x + Real.sqrt (1 + x ^ 2)) :=
      continuous_id.add ((continuous_const.add (continuous_id.pow 2)).sqrt)
    exact hargcont.log (fun x => (asinhR_pos_arg x).ne')
  have hFcont : ContinuousOn F (Set.Icc 0 1) := by
    have hcontF : Continuous F := by
      dsimp [F]
      exact continuous_const.mul (hasinh_cont.comp (continuous_id.mul continuous_const))
    exact hcontF.continuousOn
  have hint : IntervalIntegrable g volume 0 1 := by
    have : Continuous g := by
      simp only [g]
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro u; positivity
    exact this.intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ) ≤ 1)
    hFcont hFderiv hint
  rw [hFTC]
  simp [F, asinhR]

end CD005Scalar
