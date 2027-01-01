import WindowCellBase
set_option linter.all false

set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

noncomputable section
open CD005Scalar CD005Interval

namespace CD005Scalar

lemma nd_pos_I3_4 : 0 < (NdAffineBox 32 (cellBox (-105) (-100) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_5 : 0 < (NdAffineBox 32 (cellBox (-100) (-95) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_6 : 0 < (NdAffineBox 32 (cellBox (-95) (-90) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_7 : 0 < (NdAffineBox 32 (cellBox (-90) (-85) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_8 : 0 < (NdAffineBox 32 (cellBox (-85) (-80) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_9 : 0 < (NdAffineBox 32 (cellBox (-80) (-75) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_10 : 0 < (NdAffineBox 32 (cellBox (-75) (-70) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_11 : 0 < (NdAffineBox 32 (cellBox (-70) (-65) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_12 : 0 < (NdAffineBox 32 (cellBox (-65) (-60) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_13 : 0 < (NdAffineBox 32 (cellBox (-60) (-55) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_14 : 0 < (NdAffineBox 32 (cellBox (-55) (-50) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma n_mid_neg_C_0 : (NAffineBox 32 (ratBox (-495) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_0 : ndAbsLe (-500) (-490) 10 = true := by decide +kernel
lemma n_mid_neg_C_1 : (NAffineBox 32 (ratBox (-485) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_1 : ndAbsLe (-490) (-480) 10 = true := by decide +kernel
lemma n_mid_neg_C_2 : (NAffineBox 32 (ratBox (-475) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_2 : ndAbsLe (-480) (-470) 10 = true := by decide +kernel
lemma n_mid_neg_C_3 : (NAffineBox 32 (ratBox (-465) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_3 : ndAbsLe (-470) (-460) 10 = true := by decide +kernel
lemma n_mid_neg_C_4 : (NAffineBox 32 (ratBox (-455) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_4 : ndAbsLe (-460) (-450) 10 = true := by decide +kernel
lemma n_mid_neg_C_5 : (NAffineBox 32 (ratBox (-445) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_5 : ndAbsLe (-450) (-440) 10 = true := by decide +kernel
lemma n_mid_neg_C_6 : (NAffineBox 32 (ratBox (-435) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_6 : ndAbsLe (-440) (-430) 10 = true := by decide +kernel
lemma n_mid_neg_C_7 : (NAffineBox 32 (ratBox (-425) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_7 : ndAbsLe (-430) (-420) 10 = true := by decide +kernel

end CD005Scalar
