import HoleSides
set_option linter.all false

set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma intervalIntegrable_contourFun_line {A c z y : ℝ} (hy : y ≠ 0) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ =>
      contourFun A c z ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b := by
  exact (continuous_contourFun_horizontal (A := A) (c := c) (z := z) hy).intervalIntegrable a b

/-- Full hole boundary around a single plate `[p,q]` tends to the jump-density
integral as the hole thickness tends to zero. -/
theorem tendsto_rectB_hole_plate {A c z p q M : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hpq : p < q)
    (hrp : p = A ∨ p = c ∨ p = -1 ∨ p = 1)
    (hrq : q = A ∨ q = c ∨ q = -1 ∨ q = 1)
    (hpl : ∀ x ∈ Set.Ioo p q, (A < x ∧ x < c) ∨ (-1 < x ∧ x < 1))
    (hzout : z < p ∨ q < z)
    (hbound : ∀ x ∈ Set.Ioo p q, ∀ n ∈ Set.Ioo (0 : ℝ) 1,
      ‖contourFun A c z ((x : ℂ) - (n : ℂ) * Complex.I) -
          contourFun A c z ((x : ℂ) + (n : ℂ) * Complex.I)‖ ≤
        M * ((Real.sqrt (x - p))⁻¹ + (Real.sqrt (q - x))⁻¹)) :
    Tendsto (fun ε : ℝ => rectB (contourFun A c z) (p - ε) (q + ε) (-ε) ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in p..q,
        2 * π * Complex.I * (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ)))) := by
  have hzp : p ≠ z := by
    rcases hzout with h | h
    · exact ne_of_gt h
    · exact ne_of_lt (lt_trans hpq h)
  have hzq : q ≠ z := by
    rcases hzout with h | h
    · exact ne_of_gt (lt_trans h hpq)
    · exact ne_of_lt h
  let Fbot : ℝ → ℝ → ℂ := fun ε x =>
    contourFun A c z ((x : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)
  let Ftop : ℝ → ℝ → ℂ := fun ε x =>
    contourFun A c z ((x : ℂ) + (ε : ℂ) * Complex.I)
  let main : ℝ → ℂ := fun ε => ∫ x in p..q, (Fbot ε x - Ftop ε x)
  let extPbot : ℝ → ℂ := fun ε => ∫ x in p..(p + (-1) * ε), Fbot ε x
  let extQbot : ℝ → ℂ := fun ε => ∫ x in q..(q + 1 * ε), Fbot ε x
  let extPtop : ℝ → ℂ := fun ε => ∫ x in p..(p + (-1) * ε), Ftop ε x
  let extQtop : ℝ → ℂ := fun ε => ∫ x in q..(q + 1 * ε), Ftop ε x
  let vertP : ℝ → ℂ := fun ε => ∫ y in (-ε)..ε,
    contourFun A c z (((p - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  let vertQ : ℝ → ℂ := fun ε => ∫ y in (-ε)..ε,
    contourFun A c z (((q + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  -- Tendsto of the main part.
  have hmain : Tendsto main (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in p..q,
        2 * π * Complex.I * (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ)))) := by
    have h := tendsto_plate_horizontal (A := A) (c := c) (z := z) (p := p) (q := q) (M := M)
      hAc hc1 hpq hpl hzout hbound
    simpa [main, Fbot, Ftop, Complex.ofReal_neg, sub_eq_add_neg] using h
  -- Tendsto of the four horizontal extension pieces.
  have hExtPbot : Tendsto extPbot (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_horizontal_extension_zero (A := A) (c := c) (z := z) (r := p)
      (σ1 := -1) (σ2 := -1) hAc hc1 hrp (Or.inr rfl) (Or.inr rfl) hzp
    simpa [extPbot, Fbot, sub_eq_add_neg] using h
  have hExtQbot : Tendsto extQbot (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_horizontal_extension_zero (A := A) (c := c) (z := z) (r := q)
      (σ1 := 1) (σ2 := -1) hAc hc1 hrq (Or.inl rfl) (Or.inr rfl) hzq
    simpa [extQbot, Fbot, sub_eq_add_neg] using h
  have hExtPtop : Tendsto extPtop (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_horizontal_extension_zero (A := A) (c := c) (z := z) (r := p)
      (σ1 := -1) (σ2 := 1) hAc hc1 hrp (Or.inr rfl) (Or.inl rfl) hzp
    simpa [extPtop, Ftop] using h
  have hExtQtop : Tendsto extQtop (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_horizontal_extension_zero (A := A) (c := c) (z := z) (r := q)
      (σ1 := 1) (σ2 := 1) hAc hc1 hrq (Or.inl rfl) (Or.inl rfl) hzq
    simpa [extQtop, Ftop] using h
  -- Tendsto of the two vertical sides.
  have hvertP : Tendsto vertP (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_vertical_side_zero (A := A) (c := c) (z := z) (r := p) (σ := -1)
      hAc hc1 hrp (Or.inr rfl) hzp
    have hpε : (fun ε : ℝ => p + (-1) * ε) = fun ε : ℝ => p - ε := by
      funext ε; ring
    simpa [vertP, hpε, sub_eq_add_neg] using h
  have hvertQ : Tendsto vertQ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_vertical_side_zero (A := A) (c := c) (z := z) (r := q) (σ := 1)
      hAc hc1 hrq (Or.inl rfl) hzq
    have hqε : (fun ε : ℝ => q + 1 * ε) = fun ε : ℝ => q + ε := by
      funext ε; ring
    have h' : Tendsto (fun ε : ℝ => ∫ y in (-ε)..ε,
        contourFun A c z (((q + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [hqε] using h
    simpa [vertQ] using h'
  -- Combination limit.
  have hcomb : Tendsto (fun ε => main ε + (-extPbot ε + extQbot ε + extPtop ε - extQtop ε)
      + Complex.I • vertQ ε - Complex.I • vertP ε) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in p..q,
        2 * π * Complex.I * (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ)))) := by
    have h1 : Tendsto (fun ε => -extPbot ε + extQbot ε + extPtop ε - extQtop ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h12 : Tendsto (fun ε => -extPbot ε + extQbot ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hExtPbot.neg.add hExtQbot
      have h123 : Tendsto (fun ε => -extPbot ε + extQbot ε + extPtop ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using h12.add hExtPtop
      simpa using h123.sub hExtQtop
    have hIQ : Tendsto (fun ε => Complex.I * vertQ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (Complex.I : ℂ))).mul hvertQ
      simpa using h
    have hIP : Tendsto (fun ε => Complex.I * vertP ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (Complex.I : ℂ))).mul hvertP
      simpa using h
    have hfull := ((hmain.add h1).add hIQ).sub hIP
    simpa [smul_eq_mul] using hfull
  -- Pointwise identification of `rectB` with the combination for `ε > 0`.
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      rectB (contourFun A c z) (p - ε) (q + ε) (-ε) ε =
        main ε + (-extPbot ε + extQbot ε + extPtop ε - extQtop ε)
          + Complex.I • vertQ ε - Complex.I • vertP ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := by simpa using hε
    have hybot : (-ε : ℝ) ≠ 0 := by linarith
    have hytop : ε ≠ 0 := ne_of_gt hεpos
    have hbot1 : IntervalIntegrable (Fbot ε) volume (p - ε) p :=
      intervalIntegrable_contourFun_line (A := A) (c := c) (z := z) (y := -ε) hybot _ _
    have hbot2 : IntervalIntegrable (Fbot ε) volume p q :=
      intervalIntegrable_contourFun_line (A := A) (c := c) (z := z) (y := -ε) hybot _ _
    have hbot3 : IntervalIntegrable (Fbot ε) volume q (q + ε) :=
      intervalIntegrable_contourFun_line (A := A) (c := c) (z := z) (y := -ε) hybot _ _
    have htop1 : IntervalIntegrable (Ftop ε) volume (p - ε) p :=
      intervalIntegrable_contourFun_line (A := A) (c := c) (z := z) (y := ε) hytop _ _
    have htop2 : IntervalIntegrable (Ftop ε) volume p q :=
      intervalIntegrable_contourFun_line (A := A) (c := c) (z := z) (y := ε) hytop _ _
    have htop3 : IntervalIntegrable (Ftop ε) volume q (q + ε) :=
      intervalIntegrable_contourFun_line (A := A) (c := c) (z := z) (y := ε) hytop _ _
    have hbot_split : (∫ x in (p - ε)..(q + ε), Fbot ε x) =
        (∫ x in (p - ε)..p, Fbot ε x) + (∫ x in p..q, Fbot ε x) +
          (∫ x in q..(q + ε), Fbot ε x) := by
      have h12 := intervalIntegral.integral_add_adjacent_intervals hbot1 hbot2
      have h123 := intervalIntegral.integral_add_adjacent_intervals
        (hbot1.trans hbot2) hbot3
      rw [← h123, ← h12]
    have htop_split : (∫ x in (p - ε)..(q + ε), Ftop ε x) =
        (∫ x in (p - ε)..p, Ftop ε x) + (∫ x in p..q, Ftop ε x) +
          (∫ x in q..(q + ε), Ftop ε x) := by
      have h12 := intervalIntegral.integral_add_adjacent_intervals htop1 htop2
      have h123 := intervalIntegral.integral_add_adjacent_intervals
        (htop1.trans htop2) htop3
      rw [← h123, ← h12]
    have hleftbot : (∫ x in (p - ε)..p, Fbot ε x) = - extPbot ε := by
      dsimp [extPbot]
      have hpe : p - ε = p + (-1) * ε := by ring
      rw [hpe, intervalIntegral.integral_symm]
    have hlefttop : (∫ x in (p - ε)..p, Ftop ε x) = - extPtop ε := by
      dsimp [extPtop]
      have hpe : p - ε = p + (-1) * ε := by ring
      rw [hpe, intervalIntegral.integral_symm]
    have hrightbot : (∫ x in q..(q + ε), Fbot ε x) = extQbot ε := by
      dsimp [extQbot]
      have hqe : q + ε = q + 1 * ε := by ring
      rw [hqe]
    have hrighttop : (∫ x in q..(q + ε), Ftop ε x) = extQtop ε := by
      dsimp [extQtop]
      have hqe : q + ε = q + 1 * ε := by ring
      rw [hqe]
    have hmain_split : main ε = (∫ x in p..q, Fbot ε x) - (∫ x in p..q, Ftop ε x) := by
      dsimp [main]
      rw [intervalIntegral.integral_sub hbot2 htop2]
    dsimp [rectB]
    rw [hbot_split, htop_split, hleftbot, hlefttop, hrightbot, hrighttop]
    dsimp [vertP, vertQ]
    rw [hmain_split]
    ring
  have heq_symm : (fun ε : ℝ => main ε + (-extPbot ε + extQbot ε + extPtop ε - extQtop ε)
        + Complex.I • vertQ ε - Complex.I • vertP ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ => rectB (contourFun A c z) (p - ε) (q + ε) (-ε) ε) := by
    filter_upwards [heq] with ε hε
    exact hε.symm
  exact Filter.Tendsto.congr' heq_symm hcomb

end CD005Cauchy
