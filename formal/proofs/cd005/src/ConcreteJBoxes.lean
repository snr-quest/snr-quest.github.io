import IntervalJ
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval

namespace CD005Scalar

def cbJSLo : QBox := ratBox (-519) 100
def AbJSLo : QBox := ((ratBox (-60357) 1000).1, (ratBox (-60355) 1000).2)
def RbJSLo : QBox := ((ratBox 2492 1000).1, (ratBox 2494 1000).2)

lemma cbJSLo_sound : Sound cbJSLo (-5.19) := by
  have h := ratBox_sound (p := -519) (q := 100) (by norm_num)
  have hv : (((-519 : Int) : ℝ) / ((100 : Int) : ℝ)) = (-5.19 : ℝ) := by norm_num
  change Sound (ratBox (-519) 100) (-5.19)
  rw [← hv]
  exact h

lemma AbJSLo_sound : Sound AbJSLo (Abar sLo) := by
  obtain ⟨h1, h2, _, _⟩ := Abar_Rbar_sLo_bounds
  constructor
  · exact (ratBox_sound (p := -60357) (q := 1000) (by norm_num)).1.trans h1.le
  · exact h2.le.trans (ratBox_sound (p := -60355) (q := 1000) (by norm_num)).2

lemma RbJSLo_sound : Sound RbJSLo (Rbar sLo) := by
  obtain ⟨_, _, h1, h2⟩ := Abar_Rbar_sLo_bounds
  constructor
  · exact (ratBox_sound (p := 2492) (q := 1000) (by norm_num)).1.trans h1.le
  · exact h2.le.trans (ratBox_sound (p := 2494) (q := 1000) (by norm_num)).2

end CD005Scalar
