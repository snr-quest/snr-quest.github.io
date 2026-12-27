import Std

/-!
L-FL-005-Conjecture-Prerequisite-Lemmas. Standalone Lean Std building blocks for L-CD-004-RF-Chain-Gap and L-CD-005-Sampling-Phase-Transition prerequisites.
Exact rational and list definitions avoid Mathlib dependencies so community
proofs can run inside the isolated Std verifier.
-/
namespace EdgesStd

def absR (x : Rat) : Rat := if 0 ≤ x then x else -x
def sqR (x : Rat) : Rat := x * x

def countR : List Rat → Rat
  | [] => 0
  | _ :: xs => 1 + countR xs

def sumR : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumR xs

def sumZip (f : Rat → Rat → Rat) : List Rat → List Rat → Rat
  | x :: xs, y :: ys => f x y + sumZip f xs ys
  | _, _ => 0

def evalZip : List (Rat → Rat) → List (Rat → Rat) → Rat → Rat → Rat
  | f :: fs, g :: gs, x, y => f x * g y + evalZip fs gs x y
  | _, _, _, _ => 0

def dotR (a b : List Rat) : Rat := sumZip (fun x y => x * y) a b
def l1R (c : List Rat) : Rat := sumR (c.map absR)
def l2sqR (v : List Rat) : Rat := sumR (v.map sqR)

def taperR : List Rat → Rat → Rat
  | [], _ => 1
  | t :: ts, x => ((x - t) / (x + t)) * taperR ts x

def allPos : List Rat → Prop
  | [] => True
  | x :: xs => 0 < x ∧ allPos xs

def allNonneg : List Rat → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ allNonneg xs

def allLe (b : Rat) : List Rat → Prop
  | [] => True
  | x :: xs => x ≤ b ∧ allLe b xs

def boundedBy (b : Rat) : List Rat → Prop
  | [] => True
  | x :: xs => absR x ≤ b ∧ boundedBy b xs

def coverBound (a : Rat) : List Rat → List Rat → Prop
  | x :: xs, y :: ys => a ≤ x ∧ y ≤ 1 ∧ coverBound a xs ys
  | [], [] => True
  | _, _ => False

def schur2 (d o : Rat) : Rat := d * d - o * o

end EdgesStd
