import WindowCellBase
set_option linter.all false

set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

noncomputable section
open CD005Scalar CD005Interval

namespace CD005Scalar

lemma nd_abs_C_21 : ndAbsLe (-290) (-280) 10 = true := by decide +kernel
lemma n_mid_neg_C_22 : (NAffineBox 32 (ratBox (-275) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_22 : ndAbsLe (-280) (-270) 10 = true := by decide +kernel
lemma n_mid_neg_C_23 : (NAffineBox 32 (ratBox (-265) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_23 : ndAbsLe (-270) (-260) 10 = true := by decide +kernel
lemma n_mid_neg_C_24 : (NAffineBox 32 (ratBox (-255) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_24 : ndAbsLe (-260) (-250) 10 = true := by decide +kernel
lemma n_mid_neg_C_25 : (NAffineBox 32 (ratBox (-245) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_25 : ndAbsLe (-250) (-240) 10 = true := by decide +kernel
lemma n_mid_neg_C_26 : (NAffineBox 32 (ratBox (-235) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_26 : ndAbsLe (-240) (-230) 10 = true := by decide +kernel
lemma n_mid_neg_C_27 : (NAffineBox 32 (ratBox (-225) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_27 : ndAbsLe (-230) (-220) 10 = true := by decide +kernel
lemma n_mid_neg_C_28 : (NAffineBox 32 (ratBox (-215) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_28 : ndAbsLe (-220) (-210) 10 = true := by decide +kernel
lemma n_mid_neg_C_29 : (NAffineBox 32 (ratBox (-205) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_29 : ndAbsLe (-210) (-200) 10 = true := by decide +kernel
lemma n_mid_neg_C_30 : (NAffineBox 32 (ratBox (-195) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_30 : ndAbsLe (-200) (-190) 10 = true := by decide +kernel
lemma n_mid_neg_C_31 : (NAffineBox 32 (ratBox (-185) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_31 : ndAbsLe (-190) (-180) 10 = true := by decide +kernel
lemma n_mid_neg_C_32 : (NAffineBox 32 (ratBox (-175) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_32 : ndAbsLe (-180) (-170) 10 = true := by decide +kernel
lemma n_mid_neg_C_33 : (NAffineBox 32 (ratBox (-165) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_33 : ndAbsLe (-170) (-160) 10 = true := by decide +kernel
lemma n_mid_neg_C_34 : (NAffineBox 32 (ratBox (-155) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide +kernel
lemma nd_abs_C_34 : ndAbsLe (-160) (-150) 10 = true := by decide +kernel

end CD005Scalar
