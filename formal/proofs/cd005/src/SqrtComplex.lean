import ResearchTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Fourier.AddCircle
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Sqrt

lemma complex_sqrt_mul_self {z : ℂ} (hz : z ≠ 0) :
    Complex.sqrt z * Complex.sqrt z = z := by
  rw [sqrt_eq_exp hz, ← Complex.exp_add]
  have h2 : Complex.log z / 2 + Complex.log z / 2 = Complex.log z := by ring
  rw [h2, Complex.exp_log hz]

lemma complex_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro hs
  have hsq := complex_sqrt_mul_self hz
  rw [hs, zero_mul] at hsq
  exact hz hsq.symm

/-- Complex differentiability of `Complex.sqrt` on the slit plane, proved
inside the official CD-005 import closure from the cpow derivative. -/
lemma hasDerivAt_complex_sqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt z)) z := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp [Complex.mem_slitPlane_iff] at hz
  have hsq := complex_sqrt_mul_self hz0
  have hsne : Complex.sqrt z ≠ 0 := complex_sqrt_ne_zero hz0
  have hd := Complex.hasStrictDerivAt_cpow_const (x := z) (c := (2⁻¹ : ℂ)) hz
  have hval : (2⁻¹ : ℂ) * z ^ ((2⁻¹ : ℂ) - 1) = 1 / (2 * Complex.sqrt z) := by
    have hpow : z ^ ((2⁻¹ : ℂ) - 1) = (Complex.sqrt z)⁻¹ := by
      have h1 : z ^ ((2⁻¹ : ℂ) - 1) * Complex.sqrt z = 1 := by
        dsimp [Complex.sqrt]
        rw [← Complex.cpow_add _ _ hz0]
        norm_num
      calc
        z ^ ((2⁻¹ : ℂ) - 1) = (z ^ ((2⁻¹ : ℂ) - 1) * Complex.sqrt z) /
            Complex.sqrt z := by field_simp [hsne]
        _ = 1 / Complex.sqrt z := by rw [h1]
        _ = (Complex.sqrt z)⁻¹ := by rw [one_div]
    rw [hpow]
    have hhalf : (2⁻¹ : ℂ) = 1 / 2 := by norm_num
    rw [hhalf]
    field_simp [hsne]
  rw [← hval]
  exact hd.hasDerivAt

lemma differentiableAt_complex_sqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ Complex.sqrt z :=
  (hasDerivAt_complex_sqrt hz).differentiableAt

/-- Product of the four principal square roots used on the cosine cover:
`Y(z) = sqrt(z-A) sqrt(z-c) sqrt(z-1) sqrt(z+1)`. -/
def Y (A c : ℝ) (z : ℂ) : ℂ :=
  Complex.sqrt (z - (A : ℂ)) * Complex.sqrt (z - (c : ℂ)) *
    Complex.sqrt (z - (1 : ℂ)) * Complex.sqrt (z - (-1 : ℂ))

lemma mem_slitPlane_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  exact Or.inr (ne_of_gt hw)

lemma im_sub_real {z : ℂ} (r : ℝ) : (z - (r : ℂ)).im = z.im := by simp

lemma ne_zero_of_im_pos_sub_real {z : ℂ} {r : ℝ} (hz : 0 < z.im) :
    z - (r : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  linarith

lemma Y_ne_zero_upper {A c : ℝ} {z : ℂ} (hz : 0 < z.im) : Y A c z ≠ 0 := by
  have hA : z - (A : ℂ) ≠ 0 := ne_zero_of_im_pos_sub_real hz
  have hc : z - (c : ℂ) ≠ 0 := ne_zero_of_im_pos_sub_real hz
  have h1 : z - (1 : ℂ) ≠ 0 := ne_zero_of_im_pos_sub_real hz
  have hm1 : z - (-1 : ℂ) ≠ 0 := ne_zero_of_im_pos_sub_real hz
  unfold Y
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (complex_sqrt_ne_zero hA) (complex_sqrt_ne_zero hc))
    (complex_sqrt_ne_zero h1)) (complex_sqrt_ne_zero hm1)

lemma im_sub_real_pos {z : ℂ} {r : ℝ} (hz : 0 < z.im) : 0 < (z - (r : ℂ)).im := by
  simpa [im_sub_real] using hz

set_option maxHeartbeats 1000000 in
lemma differentiableAt_Y_upper {A c : ℝ} {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun w : ℂ =>
      Complex.sqrt (w - (A : ℂ)) * Complex.sqrt (w - (c : ℂ)) *
        Complex.sqrt (w - (1 : ℂ)) * Complex.sqrt (w - (-1 : ℂ))) z := by
  have hmemA : z - (A : ℂ) ∈ Complex.slitPlane :=
    mem_slitPlane_of_im_pos (im_sub_real_pos hz)
  have hmemc : z - (c : ℂ) ∈ Complex.slitPlane :=
    mem_slitPlane_of_im_pos (im_sub_real_pos hz)
  have hmem1 : z - (1 : ℂ) ∈ Complex.slitPlane :=
    mem_slitPlane_of_im_pos (im_sub_real_pos hz)
  have hmemm1 : z - (-1 : ℂ) ∈ Complex.slitPlane :=
    mem_slitPlane_of_im_pos (im_sub_real_pos hz)
  have hA : DifferentiableAt ℂ (fun w : ℂ => Complex.sqrt (w - (A : ℂ))) z :=
    (differentiableAt_complex_sqrt hmemA).comp z (differentiableAt_id.sub_const (A : ℂ))
  have hc : DifferentiableAt ℂ (fun w : ℂ => Complex.sqrt (w - (c : ℂ))) z :=
    (differentiableAt_complex_sqrt hmemc).comp z (differentiableAt_id.sub_const (c : ℂ))
  have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.sqrt (w - (1 : ℂ))) z :=
    (differentiableAt_complex_sqrt hmem1).comp z (differentiableAt_id.sub_const (1 : ℂ))
  have hm1 : DifferentiableAt ℂ (fun w : ℂ => Complex.sqrt (w - (-1 : ℂ))) z :=
    (differentiableAt_complex_sqrt hmemm1).comp z (differentiableAt_id.sub_const ((-1 : ℝ) : ℂ))
  exact ((hA.mul hc).mul h1).mul hm1

end CD005Sqrt

#print axioms CD005Sqrt.hasDerivAt_complex_sqrt
#print axioms CD005Sqrt.differentiableAt_Y_upper
