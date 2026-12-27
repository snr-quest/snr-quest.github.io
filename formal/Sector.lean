import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Two conditional steps from C-CD-002-Two-Output-Sector. The array identities and trigonometric
   hypotheses are established on paper only. No numerical data enter Lean. -/
namespace Sector

/-- At a zero of F the scaled derivative is at most the left side below.
Here s = sin x, c = cos x, b = beta and h = p'/p. -/
theorem descending {s c b h : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hb : 0 < b) (hb' : b ≤ 1) (unit : s^2 + c^2 = 1)
    (hp : 0 ≤ h) (hh : h*s ≤ c+s) :
    h*s*c*(b-2*c^2) - s^2*(2*c^2+b) < 0 := by
  have sc : s*c ≤ 1/2 := by nlinarith [sq_nonneg (s-c)]
  by_cases hz : b-2*c^2 ≤ 0
  · exact sub_neg.mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hp hs.le) hc.le) hz)
      (mul_pos (sq_pos_of_pos hs) (by nlinarith [sq_nonneg c])))
  · have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hc.le)
        (lt_of_not_ge hz).le
    have hm := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hb')
    have hr := mul_le_mul_of_nonneg_right sc hb.le
    have hl := mul_nonneg (mul_nonneg hs.le hc.le) (sq_nonneg c)
    nlinarith only [hu, hm, hr, hl, hb, congrArg (fun x : ℝ => x*(2*c^2+b)) unit]

/-- If nonnegative terms precede nonpositive ones and sum to zero, increasing
their relative weights across a split cannot increase the sum. -/
theorem reweight (I : Finset ℕ) (a r : ℕ → ℝ) (k : ℕ)
    (balance : ∑ i ∈ I, a i = 0)
    (left : ∀ i ∈ I, i ≤ k → 0 ≤ a i)
    (right : ∀ i ∈ I, k < i → a i ≤ 0)
    (mono : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → r i ≤ r j)
    (pivot : k ∈ I) : ∑ i ∈ I, a i * r i ≤ 0 := by
  calc
    _ ≤ ∑ i ∈ I, a i * r k := by
      apply Finset.sum_le_sum
      intro i hi
      rcases le_or_gt i k with h|h
      · exact mul_le_mul_of_nonneg_left (mono i hi k pivot h) (left i hi h)
      · exact mul_le_mul_of_nonpos_left (mono k pivot i hi h.le) (right i hi h)
    _ = 0 := by rw [← Finset.sum_mul, balance, zero_mul]

end Sector
#print axioms Sector.descending
#print axioms Sector.reweight
