import Std

namespace EdgesExample

def absR (x : Rat) : Rat := if 0 ≤ x then x else -x
def sqR (x : Rat) : Rat := x * x

theorem abs_nonneg (x : Rat) : 0 ≤ absR x := by
  unfold absR
  split <;> grind

theorem sq_nonneg (x : Rat) : 0 ≤ sqR x := by
  unfold sqR
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by grind
    have hmul := Rat.mul_nonneg hn hn
    have hneg : -x * -x = x * x := by grind
    grind

end EdgesExample

#print axioms EdgesExample.abs_nonneg
#print axioms EdgesExample.sq_nonneg
