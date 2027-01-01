import UniformNSigns
set_option linter.all false

set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

noncomputable section
open CD005Scalar CD005Interval

namespace CD005Scalar

/-- Boolean check: the affine derivative box on a cell is bounded in `[-1/256,1/256]`. -/
def ndAbsLe (l u q : Int) : Bool :=
  let b := NdAffineBox 32 (cellBox l u q) AWindowBox RWindowBox
  decide (-(4398046511104 : Int) ≤ b.1 ∧ b.2 ≤ (4398046511104 : Int))

end CD005Scalar
