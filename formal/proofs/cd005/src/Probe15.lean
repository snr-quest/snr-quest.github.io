import Probe14
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope CD005Condenser

namespace CD005Envelope

lemma integral_const_band (s : ℝ) (hs0 : 0 < s) :
    (∫ _w in band s, (1 : ℝ)) = 2 * s * π := by
  rw [setIntegral_const, smul_eq_mul, mul_one]
  have hband : band s = Set.Icc ((1/8 - s) * π) ((1/8 + s) * π) := rfl
  rw [hband, Real.volume_real_Icc_of_le (band_lt hs0).le]
  ring

lemma approxE_zero {s : ℝ} (hs0 : 0 < s) (_hs8 : s < 1 / 8) {n : ℕ} :
    approxE s (0 : Fin (n + 1) → ℝ) = Real.sqrt (2 * s) := by
  unfold approxE
  have hfun : (fun w : ℝ => (1 - q w * polyE (0 : Fin (n + 1) → ℝ) w) ^ 2) =
      fun _ => (1 : ℝ) := by
    funext w
    simp [polyE]
  rw [hfun, integral_const_band s hs0]
  congr 1
  field_simp [Real.pi_ne_zero]

lemma abs_sqrt_sub_sqrt_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |Real.sqrt A - Real.sqrt B| ≤ Real.sqrt |A - B| := by
  apply Real.abs_le_sqrt
  have hmul : Real.sqrt A * Real.sqrt B = Real.sqrt (A * B) := (Real.sqrt_mul hA B).symm
  rcases le_total A B with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hexp : (Real.sqrt A - Real.sqrt B) ^ 2 = A + B - 2 * Real.sqrt (A * B) := by
      rw [sub_sq, Real.sq_sqrt hA, Real.sq_sqrt hB,
        show 2 * Real.sqrt A * Real.sqrt B = 2 * (Real.sqrt A * Real.sqrt B) by ring, hmul]
      ring
    rw [hexp]
    have hAB : A ≤ Real.sqrt (A * B) := by
      apply Real.le_sqrt_of_sq_le
      have h1 : A ^ 2 ≤ A * B := by nlinarith [mul_le_mul_of_nonneg_left h hA]
      simpa [sq] using h1
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hexp : (Real.sqrt A - Real.sqrt B) ^ 2 = A + B - 2 * Real.sqrt (A * B) := by
      rw [sub_sq, Real.sq_sqrt hA, Real.sq_sqrt hB,
        show 2 * Real.sqrt A * Real.sqrt B = 2 * (Real.sqrt A * Real.sqrt B) by ring, hmul]
      ring
    rw [hexp]
    have hAB : B ≤ Real.sqrt (B * A) := by
      apply Real.le_sqrt_of_sq_le
      have h1 : B ^ 2 ≤ B * A := by
        nlinarith [mul_le_mul_of_nonneg_left h hB]
      simpa [sq] using h1
    rw [mul_comm] at hAB
    linarith

lemma abs_approxE_sub_sqrt_le {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) :
    |approxE s c - Real.sqrt (2 * s)| ≤
      Real.sqrt (2 * s * (2 * (∑ k : Fin (n + 1), |c k|) +
        (∑ k : Fin (n + 1), |c k|) ^ 2)) := by
  set S : ℝ := ∑ k : Fin (n + 1), |c k| with hSdef
  have hSnonneg : 0 ≤ S := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hq0 : ∀ w ∈ band s, 0 ≤ q w := fun w hw => (q_pos_of_mem_band hs0 hs8 hw).le
  have hq1 : ∀ w ∈ band s, q w ≤ 1 := by
    intro w hw
    have hw0 := band_pos hs0 hs8 hw
    have hwlt := band_lt_pi hs0 hs8 hw
    have ht0 : 0 < w / 32 := by positivity
    have htpi : w / 32 ≤ π := by nlinarith [Real.pi_pos]
    have hsin0 : 0 ≤ Real.sin (w / 32) := Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htpi
    have hdiv0 : 0 ≤ Real.sin (w / 32) / (w / 32) := div_nonneg hsin0 ht0.le
    unfold q
    linarith
  have hFcont : ContinuousOn (fun w : ℝ => (1 - q w * polyE c w) ^ 2) (band s) :=
    continuous_approxIntegrand hs0 hs8 c
  have hGcont : ContinuousOn (fun _w : ℝ => (1 : ℝ)) (band s) := continuousOn_const
  have hFint : IntegrableOn (fun w : ℝ => (1 - q w * polyE c w) ^ 2) (band s) :=
    hFcont.integrableOn_Icc
  have hGint : IntegrableOn (fun _w : ℝ => (1 : ℝ)) (band s) :=
    hGcont.integrableOn_Icc
  have hA : approxE s c ^ 2 =
      (∫ w in band s, (1 - q w * polyE c w) ^ 2) / π := by
    unfold approxE
    rw [Real.sq_sqrt]
    exact div_nonneg (integral_nonneg (fun w => sq_nonneg _)) Real.pi_pos.le
  have hB : (2 * s) = (∫ _w in band s, (1 : ℝ)) / π := by
    rw [integral_const_band s hs0]
    field_simp [Real.pi_ne_zero]
  have hdiff : approxE s c ^ 2 - 2 * s =
      (∫ w in band s, ((1 - q w * polyE c w) ^ 2 - 1)) / π := by
    rw [hA, hB, ← sub_div]
    congr 1
    exact (integral_sub hFint hGint).symm
  have hpoint : ∀ w ∈ band s,
      |(1 - q w * polyE c w) ^ 2 - 1| ≤ S ^ 2 + 2 * S := by
    intro w hw
    have hqp : |q w * polyE c w| ≤ S := by
      rw [abs_mul, abs_of_nonneg (hq0 w hw)]
      have hp := abs_polyE_le_sum_abs c w
      have hq := hq1 w hw
      calc q w * |polyE c w| ≤ 1 * S :=
            mul_le_mul hq hp (abs_nonneg _) (by norm_num)
        _ = S := one_mul S
    have hqpoly : q w * polyE c w ≤ S := le_trans (le_abs_self _) hqp
    have hqpoly' : -(S) ≤ q w * polyE c w := by
      have := neg_abs_le (q w * polyE c w)
      linarith
    have hsq : (q w * polyE c w) ^ 2 ≤ S ^ 2 := by
      have := sq_le_sq' hqpoly' hqpoly
      simpa using this
    have hEq : (1 - q w * polyE c w) ^ 2 - 1 =
        (q w * polyE c w) ^ 2 - 2 * (q w * polyE c w) := by ring
    rw [hEq]
    have h1 : |(q w * polyE c w) ^ 2 - 2 * (q w * polyE c w)| ≤
        (q w * polyE c w) ^ 2 + 2 * |q w * polyE c w| := by
      have := abs_sub ((q w * polyE c w) ^ 2) (2 * (q w * polyE c w))
      have h2 : |(q w * polyE c w) ^ 2| = (q w * polyE c w) ^ 2 :=
        abs_of_nonneg (sq_nonneg _)
      have h3 : |2 * (q w * polyE c w)| = 2 * |q w * polyE c w| := by
        rw [abs_mul]; norm_num
      linarith
    have h4 : 2 * |q w * polyE c w| ≤ 2 * S := by linarith
    linarith
  have hbound_int : |∫ w in band s, ((1 - q w * polyE c w) ^ 2 - 1)| ≤
      ∫ w in band s, (S ^ 2 + 2 * S) := by
    have h1 := abs_integral_le_integral_abs (μ := volume.restrict (band s))
      (f := fun w : ℝ => (1 - q w * polyE c w) ^ 2 - 1)
    have hcont : ContinuousOn (fun w : ℝ => (1 - q w * polyE c w) ^ 2 - 1) (band s) :=
      hFcont.sub continuousOn_const
    have hint1 : IntegrableOn
        (fun w : ℝ => |(1 - q w * polyE c w) ^ 2 - 1|) (band s) := by
      exact (hcont.abs).integrableOn_Icc
    have hint2 : IntegrableOn (fun _w : ℝ => S ^ 2 + 2 * S) (band s) :=
      continuousOn_const.integrableOn_Icc
    have hmono := setIntegral_mono_on hint1 hint2 measurableSet_Icc hpoint
    exact h1.trans hmono
  have hvolreal : volume.real (band s) = 2 * s * π := by
    have hband : band s = Set.Icc ((1/8 - s) * π) ((1/8 + s) * π) := rfl
    rw [hband, Real.volume_real_Icc_of_le (band_lt hs0).le]
    ring
  have hconstint : (∫ _w in band s, (S ^ 2 + 2 * S)) = (S ^ 2 + 2 * S) * (2 * s * π) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm, hvolreal]
  have hAbsDiff : |approxE s c ^ 2 - 2 * s| ≤ 2 * s * (2 * S + S ^ 2) := by
    rw [hdiff, abs_div, abs_of_pos Real.pi_pos]
    have hpi := Real.pi_pos
    have := div_le_div_of_nonneg_right hbound_int hpi.le
    rw [hconstint] at this
    have heq : (S ^ 2 + 2 * S) * (2 * s * π) / π = 2 * s * (2 * S + S ^ 2) := by
      field_simp [Real.pi_ne_zero]
      ring
    linarith
  have hsqrt := abs_sqrt_sub_sqrt_le (sq_nonneg (approxE s c)) (by positivity : (0:ℝ) ≤ 2 * s)
  have hleft : |Real.sqrt (approxE s c ^ 2) - Real.sqrt (2 * s)| =
      |approxE s c - Real.sqrt (2 * s)| := by
    rw [Real.sqrt_sq (approxE_nonneg s c)]
  rw [hleft] at hsqrt
  refine hsqrt.trans ?_
  apply Real.sqrt_le_sqrt
  exact hAbsDiff

lemma abs_approxE_sub_sqrt_le_small {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) (hsmall : (∑ k : Fin (n + 1), |c k|) ≤ 1 / 48) :
    Real.sqrt (2 * s) / 2 ≤ approxE s c := by
  set S : ℝ := ∑ k : Fin (n + 1), |c k| with hSdef
  have hSnonneg : 0 ≤ S := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hS1 : S ≤ 1 := le_trans hsmall (by norm_num)
  have hbnd := abs_approxE_sub_sqrt_le hs0 hs8 c
  have harg : 2 * s * (2 * S + S ^ 2) ≤ 2 * s * (1 / 4) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith [hSnonneg, hS1, hsmall]
  have hsqrt_le : Real.sqrt (2 * s * (2 * S + S ^ 2)) ≤ Real.sqrt (2 * s) / 2 := by
    have hsq : 2 * s * (1 / 4) = (Real.sqrt (2 * s) / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]
      ring
    calc Real.sqrt (2 * s * (2 * S + S ^ 2))
        ≤ Real.sqrt (2 * s * (1 / 4)) := Real.sqrt_le_sqrt harg
      _ = Real.sqrt ((Real.sqrt (2 * s) / 2) ^ 2) := by rw [hsq]
      _ = Real.sqrt (2 * s) / 2 := Real.sqrt_sq (by positivity)
  have h := (abs_le.mp (hbnd.trans hsqrt_le))
  linarith

theorem analyticEPositive {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {n B : ℕ} (hB : 1 ≤ B) : 0 < analyticE s n B := by
  have hlam : 0 < epsBE B * gainNorm s := mul_pos (epsBE_pos hB) (gainNorm_pos hs0 hs8)
  set L : ℝ := min (Real.sqrt (2 * s) / 2) (epsBE B * gainNorm s * (1 / 48)) with hL
  have hLpos : 0 < L := by
    rw [hL]
    exact lt_min (by positivity) (mul_pos hlam (by norm_num))
  refine lt_of_lt_of_le hLpos ?_
  apply le_analyticE
  intro c
  by_cases hsmall : (∑ k : Fin (n + 1), |c k|) ≤ 1 / 48
  · have hb := abs_approxE_sub_sqrt_le_small hs0 hs8 c hsmall
    have hLle : L ≤ Real.sqrt (2 * s) / 2 := min_le_left _ _
    have h1 : L ≤ approxE s c := le_trans hLle hb
    have h2 : approxE s c ≤ dualE s B c := by
      unfold dualE
      exact le_add_of_nonneg_right (quantE_nonneg s B c)
    exact le_trans h1 h2
  · have hge : (1 / 48 : ℝ) ≤ ∑ k : Fin (n + 1), |c k| := le_of_not_ge hsmall
    have hquant : epsBE B * gainNorm s * (1 / 48) ≤ quantE s B c := by
      unfold quantE
      exact mul_le_mul_of_nonneg_left hge (lambda_nonneg s B)
    have hLle : L ≤ epsBE B * gainNorm s * (1 / 48) := min_le_right _ _
    have h2 : quantE s B c ≤ dualE s B c := by
      unfold dualE
      exact le_add_of_nonneg_left (approxE_nonneg s c)
    exact le_trans hLle (le_trans hquant h2)

end CD005Envelope
