import UniformNSigns
set_option linter.all false

set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

noncomputable section
open CD005Scalar CD005Interval

namespace CD005Scalar

/-- Boolean check: the affine derivative box on a cell is bounded in `[-1/256,1/256]`. -/
def ndAbsLe (l u q : Int) : Bool :=
  let b := NdAffineBox 64 (cellBox l u q) AWindowBox RWindowBox
  decide (-(4398046511104 : Int) ≤ b.1 ∧ b.2 ≤ (4398046511104 : Int))

lemma nd_neg_I1_0 : (NdAffineBox 64 (cellBox (-1209) (-1200) 20) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_I1_1 : (NdAffineBox 64 (cellBox (-1200) (-1190) 20) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_I1_2 : (NdAffineBox 64 (cellBox (-1190) (-1180) 20) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_I1_3 : (NdAffineBox 64 (cellBox (-1180) (-1170) 20) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_I1_4 : (NdAffineBox 64 (cellBox (-1170) (-1160) 20) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_I1_5 : (NdAffineBox 64 (cellBox (-1160) (-1150) 20) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_0 : (NdAffineBox 64 (cellBox (-566) (-560) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_1 : (NdAffineBox 64 (cellBox (-560) (-555) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_2 : (NdAffineBox 64 (cellBox (-555) (-550) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_3 : (NdAffineBox 64 (cellBox (-550) (-545) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_4 : (NdAffineBox 64 (cellBox (-545) (-540) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_5 : (NdAffineBox 64 (cellBox (-540) (-535) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_6 : (NdAffineBox 64 (cellBox (-535) (-530) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_7 : (NdAffineBox 64 (cellBox (-530) (-525) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_8 : (NdAffineBox 64 (cellBox (-525) (-520) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_9 : (NdAffineBox 64 (cellBox (-520) (-515) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_10 : (NdAffineBox 64 (cellBox (-515) (-510) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_11 : (NdAffineBox 64 (cellBox (-510) (-505) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_neg_L_12 : (NdAffineBox 64 (cellBox (-505) (-500) 10) AWindowBox RWindowBox).2 < 0 := by decide
lemma nd_pos_R_0 : 0 < (NdAffineBox 64 (cellBox (-150) (-145) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_R_1 : 0 < (NdAffineBox 64 (cellBox (-145) (-140) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_R_2 : 0 < (NdAffineBox 64 (cellBox (-140) (-135) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_R_3 : 0 < (NdAffineBox 64 (cellBox (-135) (-133) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_0 : 0 < (NdAffineBox 64 (cellBox (-126) (-120) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_1 : 0 < (NdAffineBox 64 (cellBox (-120) (-115) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_2 : 0 < (NdAffineBox 64 (cellBox (-115) (-110) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_3 : 0 < (NdAffineBox 64 (cellBox (-110) (-105) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_4 : 0 < (NdAffineBox 64 (cellBox (-105) (-100) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_5 : 0 < (NdAffineBox 64 (cellBox (-100) (-95) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_6 : 0 < (NdAffineBox 64 (cellBox (-95) (-90) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_7 : 0 < (NdAffineBox 64 (cellBox (-90) (-85) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_8 : 0 < (NdAffineBox 64 (cellBox (-85) (-80) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_9 : 0 < (NdAffineBox 64 (cellBox (-80) (-75) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_10 : 0 < (NdAffineBox 64 (cellBox (-75) (-70) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_11 : 0 < (NdAffineBox 64 (cellBox (-70) (-65) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_12 : 0 < (NdAffineBox 64 (cellBox (-65) (-60) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_13 : 0 < (NdAffineBox 64 (cellBox (-60) (-55) 10) AWindowBox RWindowBox).1 := by decide
lemma nd_pos_I3_14 : 0 < (NdAffineBox 64 (cellBox (-55) (-50) 10) AWindowBox RWindowBox).1 := by decide
lemma n_mid_neg_C_0 : (NAffineBox 64 (ratBox (-495) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_0 : ndAbsLe (-500) (-490) 10 = true := by decide
lemma n_mid_neg_C_1 : (NAffineBox 64 (ratBox (-485) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_1 : ndAbsLe (-490) (-480) 10 = true := by decide
lemma n_mid_neg_C_2 : (NAffineBox 64 (ratBox (-475) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_2 : ndAbsLe (-480) (-470) 10 = true := by decide
lemma n_mid_neg_C_3 : (NAffineBox 64 (ratBox (-465) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_3 : ndAbsLe (-470) (-460) 10 = true := by decide
lemma n_mid_neg_C_4 : (NAffineBox 64 (ratBox (-455) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_4 : ndAbsLe (-460) (-450) 10 = true := by decide
lemma n_mid_neg_C_5 : (NAffineBox 64 (ratBox (-445) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_5 : ndAbsLe (-450) (-440) 10 = true := by decide
lemma n_mid_neg_C_6 : (NAffineBox 64 (ratBox (-435) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_6 : ndAbsLe (-440) (-430) 10 = true := by decide
lemma n_mid_neg_C_7 : (NAffineBox 64 (ratBox (-425) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_7 : ndAbsLe (-430) (-420) 10 = true := by decide
lemma n_mid_neg_C_8 : (NAffineBox 64 (ratBox (-415) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_8 : ndAbsLe (-420) (-410) 10 = true := by decide
lemma n_mid_neg_C_9 : (NAffineBox 64 (ratBox (-405) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_9 : ndAbsLe (-410) (-400) 10 = true := by decide
lemma n_mid_neg_C_10 : (NAffineBox 64 (ratBox (-395) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_10 : ndAbsLe (-400) (-390) 10 = true := by decide
lemma n_mid_neg_C_11 : (NAffineBox 64 (ratBox (-385) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_11 : ndAbsLe (-390) (-380) 10 = true := by decide
lemma n_mid_neg_C_12 : (NAffineBox 64 (ratBox (-375) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_12 : ndAbsLe (-380) (-370) 10 = true := by decide
lemma n_mid_neg_C_13 : (NAffineBox 64 (ratBox (-365) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_13 : ndAbsLe (-370) (-360) 10 = true := by decide
lemma n_mid_neg_C_14 : (NAffineBox 64 (ratBox (-355) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_14 : ndAbsLe (-360) (-350) 10 = true := by decide
lemma n_mid_neg_C_15 : (NAffineBox 64 (ratBox (-345) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_15 : ndAbsLe (-350) (-340) 10 = true := by decide
lemma n_mid_neg_C_16 : (NAffineBox 64 (ratBox (-335) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_16 : ndAbsLe (-340) (-330) 10 = true := by decide
lemma n_mid_neg_C_17 : (NAffineBox 64 (ratBox (-325) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_17 : ndAbsLe (-330) (-320) 10 = true := by decide
lemma n_mid_neg_C_18 : (NAffineBox 64 (ratBox (-315) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_18 : ndAbsLe (-320) (-310) 10 = true := by decide
lemma n_mid_neg_C_19 : (NAffineBox 64 (ratBox (-305) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_19 : ndAbsLe (-310) (-300) 10 = true := by decide
lemma n_mid_neg_C_20 : (NAffineBox 64 (ratBox (-295) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_20 : ndAbsLe (-300) (-290) 10 = true := by decide
lemma n_mid_neg_C_21 : (NAffineBox 64 (ratBox (-285) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_21 : ndAbsLe (-290) (-280) 10 = true := by decide
lemma n_mid_neg_C_22 : (NAffineBox 64 (ratBox (-275) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_22 : ndAbsLe (-280) (-270) 10 = true := by decide
lemma n_mid_neg_C_23 : (NAffineBox 64 (ratBox (-265) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_23 : ndAbsLe (-270) (-260) 10 = true := by decide
lemma n_mid_neg_C_24 : (NAffineBox 64 (ratBox (-255) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_24 : ndAbsLe (-260) (-250) 10 = true := by decide
lemma n_mid_neg_C_25 : (NAffineBox 64 (ratBox (-245) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_25 : ndAbsLe (-250) (-240) 10 = true := by decide
lemma n_mid_neg_C_26 : (NAffineBox 64 (ratBox (-235) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_26 : ndAbsLe (-240) (-230) 10 = true := by decide
lemma n_mid_neg_C_27 : (NAffineBox 64 (ratBox (-225) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_27 : ndAbsLe (-230) (-220) 10 = true := by decide
lemma n_mid_neg_C_28 : (NAffineBox 64 (ratBox (-215) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_28 : ndAbsLe (-220) (-210) 10 = true := by decide
lemma n_mid_neg_C_29 : (NAffineBox 64 (ratBox (-205) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_29 : ndAbsLe (-210) (-200) 10 = true := by decide
lemma n_mid_neg_C_30 : (NAffineBox 64 (ratBox (-195) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_30 : ndAbsLe (-200) (-190) 10 = true := by decide
lemma n_mid_neg_C_31 : (NAffineBox 64 (ratBox (-185) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_31 : ndAbsLe (-190) (-180) 10 = true := by decide
lemma n_mid_neg_C_32 : (NAffineBox 64 (ratBox (-175) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_32 : ndAbsLe (-180) (-170) 10 = true := by decide
lemma n_mid_neg_C_33 : (NAffineBox 64 (ratBox (-165) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_33 : ndAbsLe (-170) (-160) 10 = true := by decide
lemma n_mid_neg_C_34 : (NAffineBox 64 (ratBox (-155) 10) AWindowBox RWindowBox).2 < -(2199023255552 : Int) := by decide
lemma nd_abs_C_34 : ndAbsLe (-160) (-150) 10 = true := by decide

end CD005Scalar
