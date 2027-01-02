import Probe3f
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

def phi (y : ℝ) : ℝ := (Real.arccos (1 - y)) ^ 2

def phiD (y : ℝ) : ℝ := 2 * Real.arccos (1 - y) / Real.sqrt (y * (2 - y))

lemma arccos_one_sub_hasDerivAt {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    HasDerivAt (fun z : ℝ => Real.arccos (1 - z))
      (1 / Real.sqrt (y * (2 - y))) y := by
  have hx1 : (1 - y) ≠ -1 := by linarith
  have hx2 : (1 - y) ≠ 1 := by linarith
  have hlin : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
  have hcomp := (Real.hasDerivAt_arccos hx1 hx2).comp y hlin
  have hsq : (1 : ℝ) - (1 - y) ^ 2 = y * (2 - y) := by ring
  simpa [Function.comp_def, hsq, neg_mul_neg] using hcomp

lemma sqrt_y_two_sub_hasDerivAt {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    HasDerivAt (fun z : ℝ => Real.sqrt (z * (2 - z)))
      ((1 - y) / Real.sqrt (y * (2 - y))) y := by
  have hu : 0 < y * (2 - y) := by nlinarith
  have h2z : HasDerivAt (fun z : ℝ => 2 - z) (-1) y := (hasDerivAt_id y).const_sub (2 : ℝ)
  have hmul := (hasDerivAt_id y).mul h2z
  have hmul' : HasDerivAt (fun z : ℝ => z * (2 - z)) (2 - 2 * y) y := by
    have hd : (1 : ℝ) * (2 - y) + id y * (-1) = 2 - 2 * y := by simp; ring
    rw [hd] at hmul
    convert hmul using 1
    ext z
    simp [Pi.mul_apply]
  have hsqrt := hmul'.sqrt (ne_of_gt hu)
  have hrpos : 0 < Real.sqrt (y * (2 - y)) := Real.sqrt_pos.mpr hu
  have hd : (2 - 2 * y) / (2 * Real.sqrt (y * (2 - y))) =
      (1 - y) / Real.sqrt (y * (2 - y)) := by
    field_simp [hrpos.ne']
  rw [hd] at hsqrt
  exact hsqrt

lemma phi_hasDerivAt {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    HasDerivAt phi (phiD y) y := by
  have hw := arccos_one_sub_hasDerivAt hy0 hy2
  have h := hw.pow 2
  have hu : 0 < y * (2 - y) := by nlinarith
  have hrpos : 0 < Real.sqrt (y * (2 - y)) := Real.sqrt_pos.mpr hu
  convert h using 1
  · ext z; simp [phi]
  · simp only [phiD]
    field_simp [hrpos.ne']
    ring

lemma phiD_hasDerivAt {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    HasDerivAt phiD
      (2 * (1 / (y * (2 - y)) -
        (Real.arccos (1 - y) * (1 - y)) / (Real.sqrt (y * (2 - y))) ^ 3)) y := by
  have hw := arccos_one_sub_hasDerivAt hy0 hy2
  have hr := sqrt_y_two_sub_hasDerivAt hy0 hy2
  have hu : 0 < y * (2 - y) := by nlinarith
  have hrpos : 0 < Real.sqrt (y * (2 - y)) := Real.sqrt_pos.mpr hu
  have h2 : HasDerivAt (fun z : ℝ => 2 * Real.arccos (1 - z))
      (2 * (1 / Real.sqrt (y * (2 - y)))) y := hw.const_mul 2
  have h := h2.div hr hrpos.ne'
  have hfun : ((fun z : ℝ => 2 * Real.arccos (1 - z)) / fun z : ℝ => Real.sqrt (z * (2 - z))) = phiD := by
    ext z
    simp only [Pi.div_apply, phiD]
  rw [hfun] at h
  convert h using 1
  have hsq : (Real.sqrt (y * (2 - y))) ^ 2 = y * (2 - y) := Real.sq_sqrt hu.le
  have hr3 : (Real.sqrt (y * (2 - y))) ^ 3 =
      (y * (2 - y)) * Real.sqrt (y * (2 - y)) := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one, hsq]
  rw [hr3, hsq]
  field_simp [hrpos.ne']

end CD005Envelope
