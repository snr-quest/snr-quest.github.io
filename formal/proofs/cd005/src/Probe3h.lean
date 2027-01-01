import Probe3g
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

def phiDD (y : ℝ) : ℝ :=
  2 * (1 / (y * (2 - y)) -
    (Real.arccos (1 - y) * (1 - y)) / (Real.sqrt (y * (2 - y))) ^ 3)

lemma phiD_ODE {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    y * (2 - y) * phiDD y + (1 - y) * phiD y = 2 := by
  have hu : 0 < y * (2 - y) := by nlinarith
  have hrpos : 0 < Real.sqrt (y * (2 - y)) := Real.sqrt_pos.mpr hu
  have hsq : (Real.sqrt (y * (2 - y))) ^ 2 = y * (2 - y) := Real.sq_sqrt hu.le
  set r := Real.sqrt (y * (2 - y)) with hr
  have hr2 : r ^ 2 = y * (2 - y) := hsq
  have hr3 : r ^ 3 = (y * (2 - y)) * r := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one, hr2]
  have hrne : r ≠ 0 := hrpos.ne'
  have h1 : y * (2 - y) * (1 / (y * (2 - y))) = 1 := by
    have h2y : (2 - y) ≠ 0 := by linarith
    field_simp [hu.ne', h2y]
  have h2 : y * (2 - y) * ((Real.arccos (1 - y) * (1 - y)) / r ^ 3) =
      (Real.arccos (1 - y) * (1 - y)) / r := by
    rw [hr3]
    have h2y : (2 - y) ≠ 0 := by linarith
    field_simp [hrne, hu.ne', h2y]
  have hinner : y * (2 - y) *
      (1 / (y * (2 - y)) - (Real.arccos (1 - y) * (1 - y)) / r ^ 3) +
      (1 - y) * (Real.arccos (1 - y) / r) = 1 := by
    rw [mul_sub, h1, h2]
    field_simp [hrne]
    ring
  unfold phiDD phiD
  rw [← hr]
  have hfac : 2 * (y * (2 - y) * (1 / (y * (2 - y)) -
      (Real.arccos (1 - y) * (1 - y)) / r ^ 3)) +
      (1 - y) * (2 * (Real.arccos (1 - y) / r)) = 2 := by
    nlinarith [hinner]
  calc y * (2 - y) * (2 * (1 / (y * (2 - y)) -
        (Real.arccos (1 - y) * (1 - y)) / r ^ 3)) +
        (1 - y) * (2 * Real.arccos (1 - y) / r)
      = 2 * (y * (2 - y) * (1 / (y * (2 - y)) -
          (Real.arccos (1 - y) * (1 - y)) / r ^ 3)) +
        (1 - y) * (2 * (Real.arccos (1 - y) / r)) := by ring
    _ = 2 := hfac

def gW (y : ℝ) : ℝ := (gRealD y - phiD y) * Real.sqrt (y * (2 - y))

lemma gW_hasDerivAt_zero {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    HasDerivAt gW 0 y := by
  have hu : 0 < y * (2 - y) := by nlinarith
  have hrpos : 0 < Real.sqrt (y * (2 - y)) := Real.sqrt_pos.mpr hu
  have hsq : (Real.sqrt (y * (2 - y))) ^ 2 = y * (2 - y) := Real.sq_sqrt hu.le
  have hv : HasDerivAt (fun z => gRealD z - phiD z) (gRealD2 y - phiDD y) y :=
    (gRealD_hasDerivAt hy0 hy2).sub (phiD_hasDerivAt hy0 hy2)
  have hr := sqrt_y_two_sub_hasDerivAt hy0 hy2
  have h := hv.mul hr
  have hzero : (gRealD2 y - phiDD y) * Real.sqrt (y * (2 - y)) +
      (gRealD y - phiD y) * ((1 - y) / Real.sqrt (y * (2 - y))) = 0 := by
    have h1 := gReal_ODE hy0 hy2
    have h2 := phiD_ODE hy0 hy2
    have hr2 : y * (2 - y) = (Real.sqrt (y * (2 - y))) ^ 2 := hsq.symm
    field_simp [hrpos.ne']
    rw [hsq]
    -- linear combination of h1,h2
    nlinarith [h1, h2]
  convert h using 1
  · ext z; rfl
  · exact hzero.symm

lemma gW_const {y z : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2)
    (hz0 : 0 < z) (hz2 : z < 1 / 2) : gW y = gW z := by
  have hdiff : DifferentiableOn ℝ gW (Set.Ioo 0 (1 / 2)) := by
    intro t ht
    exact (gW_hasDerivAt_zero ht.1 ht.2).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv gW) 0 (Set.Ioo 0 (1 / 2)) := by
    intro t ht
    exact (gW_hasDerivAt_zero ht.1 ht.2).deriv
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hzero ⟨hy0, hy2⟩ ⟨hz0, hz2⟩

end CD005Envelope
