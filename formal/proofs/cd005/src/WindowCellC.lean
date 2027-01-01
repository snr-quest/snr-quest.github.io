import WindowCellBase
set_option linter.all false

set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

noncomputable section
open CD005Scalar CD005Interval

namespace CD005Scalar

lemma n_mid_neg_C_8 : (NAffineBox 32 (ratBox (-415) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_8 : ndAbsLe (-420) (-410) 10 = true := by decide +kernel
lemma n_mid_neg_C_9 : (NAffineBox 32 (ratBox (-405) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_9 : ndAbsLe (-410) (-400) 10 = true := by decide +kernel
lemma n_mid_neg_C_10 : (NAffineBox 32 (ratBox (-395) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_10 : ndAbsLe (-400) (-390) 10 = true := by decide +kernel
lemma n_mid_neg_C_11 : (NAffineBox 32 (ratBox (-385) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_11 : ndAbsLe (-390) (-380) 10 = true := by decide +kernel
lemma n_mid_neg_C_12 : (NAffineBox 32 (ratBox (-375) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_12 : ndAbsLe (-380) (-370) 10 = true := by decide +kernel
lemma n_mid_neg_C_13 : (NAffineBox 32 (ratBox (-365) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_13 : ndAbsLe (-370) (-360) 10 = true := by decide +kernel
lemma n_mid_neg_C_14 : (NAffineBox 32 (ratBox (-355) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_14 : ndAbsLe (-360) (-350) 10 = true := by decide +kernel
lemma n_mid_neg_C_15 : (NAffineBox 32 (ratBox (-345) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_15 : ndAbsLe (-350) (-340) 10 = true := by decide +kernel
lemma n_mid_neg_C_16 : (NAffineBox 32 (ratBox (-335) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_16 : ndAbsLe (-340) (-330) 10 = true := by decide +kernel
lemma n_mid_neg_C_17 : (NAffineBox 32 (ratBox (-325) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_17 : ndAbsLe (-330) (-320) 10 = true := by decide +kernel
lemma n_mid_neg_C_18 : (NAffineBox 32 (ratBox (-315) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_18 : ndAbsLe (-320) (-310) 10 = true := by decide +kernel
lemma n_mid_neg_C_19 : (NAffineBox 32 (ratBox (-305) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_19 : ndAbsLe (-310) (-300) 10 = true := by decide +kernel
lemma n_mid_neg_C_20 : (NAffineBox 32 (ratBox (-295) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_20 : ndAbsLe (-300) (-290) 10 = true := by decide +kernel
lemma n_mid_neg_C_21 : (NAffineBox 32 (ratBox (-285) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel

end CD005Scalar
