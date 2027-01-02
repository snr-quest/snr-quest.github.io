import CrossingNumerics2
import CrossingTight
import RatioBoxes
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 400000
set_option maxHeartbeats 20000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval CD005Crossing

namespace CD005Crossing

def cbRef : QBox := ratBox (-571) 10
def cbFull : QBox := ((ratBox (-573) 10).1, (ratBox (-568) 10).2)
def cbC0LoL : QBox := ratBox (-51909) 10000
def cbC0LoU : QBox := ratBox (-51907) 10000
def cbC0HiL : QBox := ratBox (-51892) 10000
def cbC0HiU : QBox := ratBox (-51887) 10000

end CD005Crossing
