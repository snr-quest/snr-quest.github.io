import ScalarLocalization_m8
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Scalar

def sLo : ℝ := 2650 / 100000
def sHi : ℝ := 2651 / 100000

/-! Scalar equilibrium data for CD-005, following the m6 certification layout.

`Abar s` and `Rbar s` are the images of the endpoints `1` and `-1` of the
original cosine interval under the affine map sending the band `band s` to
`[-1,1]`.  `Is` and `Js` are the two Abelian periods of the scalar condenser
problem; `Phis c s = Js c s / sqrt (Is c s)` is the branch rate `J/sqrt I`
up to the positive constant `sqrt (log 2 / 2)`. -/

def Abar (s : ℝ) : ℝ :=
  -((1 + Real.cos (π / 8) * Real.cos (π * s)) / (Real.sin (π / 8) * Real.sin (π * s)))

def Rbar (s : ℝ) : ℝ :=
  ((1 - Real.cos (π / 8) * Real.cos (π * s)) / (Real.sin (π / 8) * Real.sin (π * s)))

def Is (c s : ℝ) : ℝ :=
  ∫ t in c..(-1), Real.sqrt (t - c) / Real.sqrt ((t - Abar s) * (t ^ 2 - 1))

def Js (c s : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..(Rbar s), Real.sqrt (t - c) / Real.sqrt ((t - Abar s) * (t ^ 2 - 1))

def Phis (c s : ℝ) : ℝ := Js c s / Real.sqrt (Is c s)

/-- `J / sqrt I` equals `branchPeak I J` times the constant `sqrt (2 / log 2)`. -/
lemma phi_eq_branchPeak {I J : ℝ} (hI : 0 < I) :
    J / Real.sqrt I = branchPeak I J * Real.sqrt (2 / Real.log 2) := by
  have hlog : 0 < Real.log 2 := log_two_pos
  have hsq : Real.sqrt (2 * Real.log 2 / I) * Real.sqrt (2 / Real.log 2) =
      2 / Real.sqrt I := by
    rw [← Real.sqrt_mul (by positivity)]
    have harg : (2 * Real.log 2 / I) * (2 / Real.log 2) = 4 / I := by
      field_simp [hI.ne', hlog.ne']
      ring
    rw [harg, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4) I,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)]
  unfold branchPeak branchX
  calc J / Real.sqrt I = (J / 2) * (2 / Real.sqrt I) := by
        field_simp
    _ = (J / 2) * (Real.sqrt (2 * Real.log 2 / I) * Real.sqrt (2 / Real.log 2)) := by rw [hsq]
    _ = J * Real.sqrt (2 * Real.log 2 / I) / 2 * Real.sqrt (2 / Real.log 2) := by ring

/-- The ratio of the two branch allocations is the square root of the inverse
ratio of the `I` periods. -/
lemma branchX_div_branchX {I0 I1 : ℝ} (h0 : 0 < I0) (h1 : 0 < I1) :
    branchX I0 / branchX I1 = Real.sqrt (I1 / I0) := by
  have hlog : 0 < Real.log 2 := log_two_pos
  unfold branchX
  rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.log 2 / I0) (2 * Real.log 2 / I1)]
  congr 1
  field_simp [h0.ne', h1.ne']

/-- Certified `I`-enclosures from `m6/allocation_window.txt` give the required
ratio window `29/10 < b/a < 31/10`. -/
lemma sqrt_ratio_window {I1 I0 : ℝ}
    (hl1 : (44827056174 : ℝ) / 10000000000 ≤ I1)
    (hu1 : I1 ≤ (45613667381 : ℝ) / 10000000000)
    (hl0 : (5094014022 : ℝ) / 10000000000 ≤ I0)
    (hu0 : I0 ≤ (5156705660 : ℝ) / 10000000000) :
    (29 : ℝ) / 10 < Real.sqrt (I1 / I0) ∧ Real.sqrt (I1 / I0) < (31 : ℝ) / 10 := by
  have h0 : 0 < I0 := by linarith
  have h1 : 0 < I1 := by linarith
  constructor
  · rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 29 / 10)]
    have hsq : ((29 : ℝ) / 10) ^ 2 = 841 / 100 := by norm_num
    rw [hsq, lt_div_iff₀ h0]
    have hstep : (841 : ℝ) / 100 * I0 ≤ (841 : ℝ) / 100 * (5156705660 / 10000000000) := by
      apply mul_le_mul_of_nonneg_left hu0
      norm_num
    have hnum : (841 : ℝ) / 100 * (5156705660 / 10000000000) <
        44827056174 / 10000000000 := by norm_num
    linarith
  · rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 31 / 10)]
    have hsq : ((31 : ℝ) / 10) ^ 2 = 961 / 100 := by norm_num
    rw [hsq, div_lt_iff₀ h0]
    have hstep : (5094014022 : ℝ) / 10000000000 * (961 / 100) ≤ I0 * (961 / 100) := by
      apply mul_le_mul_of_nonneg_right hl0
      norm_num
    have hnum : 45613667381 / 10000000000 <
        (5094014022 : ℝ) / 10000000000 * (961 / 100) := by norm_num
    linarith

end CD005Scalar
