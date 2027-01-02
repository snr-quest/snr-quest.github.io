import NumericBasic
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Scalar

lemma sin_cos_pi_mul_of_rational_bounds {s l u sl su cl cu : ℝ}
    (hs0 : 0 ≤ s) (hl : 0 ≤ l) (hu : u ≤ (833 : ℝ) / 10000)
    (hargl : l ≤ (3141592653 : ℝ) / 1000000000 * s)
    (hargu : (3141592654 : ℝ) / 1000000000 * s ≤ u)
    (hsl : sl ≤ sinPoly 6 l - sinErr 6 l)
    (hsu : sinPoly 6 u + sinErr 6 u ≤ su)
    (hcl : cl ≤ cosPoly 6 u - cosErr 6 u)
    (hcu : cosPoly 6 l + cosErr 6 l ≤ cu) :
    sl ≤ Real.sin (π * s) ∧ Real.sin (π * s) ≤ su ∧
      cl ≤ Real.cos (π * s) ∧ Real.cos (π * s) ≤ cu := by
  have hpi := pi_bounds
  have hargl' : l ≤ π * s :=
    hargl.trans (mul_le_mul_of_nonneg_right hpi.1.le hs0)
  have hargu' : π * s ≤ u :=
    (mul_le_mul_of_nonneg_right hpi.2.le hs0).trans hargu
  have huπ : u ≤ π / 2 := by linarith [hpi.1]
  have hsin := sin_interval_bounds hl hargl' hargu' huπ 6
  have hcos := cos_interval_bounds hl hargl' hargu' huπ 6
  exact ⟨hsl.trans hsin.1, hsin.2.trans hsu, hcl.trans hcos.1, hcos.2.trans hcu⟩

end CD005Scalar
