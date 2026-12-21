import Std

/- FL-003. Standalone agent tasks. The separate Mathlib reference works over ℝ.
   These definitions isolate finite algebra and logic. Rat inputs are exact. -/
namespace Sensing

def inside (m : Int) : Prop := -30 ≤ m ∧ m ≤ 30
def same (a b : Int → Rat) : Prop := ∀ m, inside m → a m = b m
def readout (f : Int → Rat) (m : {i : Int // inside i}) := f m.val
def error (x a : Rat) := x - a
def center (v : Rat) := 1 - v
def weight (c q : Rat) := c / q
def sq (x : Rat) := x*x
def close (x y r : Rat) : Prop := x-y ≤ r ∧ y-x ≤ r
def fit (a b : Rat) (r : Rat) := ∃ z, close a z r ∧ close b z r

end Sensing
