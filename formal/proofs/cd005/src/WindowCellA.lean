import WindowCellBase
set_option linter.all false

set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

noncomputable section
open CD005Scalar CD005Interval

namespace CD005Scalar

lemma nd_neg_I1_0 : (NdAffineBox 32 (cellBox (-1209) (-1200) 20) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_I1_1 : (NdAffineBox 32 (cellBox (-1200) (-1190) 20) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_I1_2 : (NdAffineBox 32 (cellBox (-1190) (-1180) 20) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_I1_3 : (NdAffineBox 32 (cellBox (-1180) (-1170) 20) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_I1_4 : (NdAffineBox 32 (cellBox (-1170) (-1160) 20) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_I1_5 : (NdAffineBox 32 (cellBox (-1160) (-1150) 20) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_0 : (NdAffineBox 32 (cellBox (-566) (-560) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_1 : (NdAffineBox 32 (cellBox (-560) (-555) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_2 : (NdAffineBox 32 (cellBox (-555) (-550) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_3 : (NdAffineBox 32 (cellBox (-550) (-545) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_4 : (NdAffineBox 32 (cellBox (-545) (-540) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_5 : (NdAffineBox 32 (cellBox (-540) (-535) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_6 : (NdAffineBox 32 (cellBox (-535) (-530) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_7 : (NdAffineBox 32 (cellBox (-530) (-525) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_8 : (NdAffineBox 32 (cellBox (-525) (-520) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_9 : (NdAffineBox 32 (cellBox (-520) (-515) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_10 : (NdAffineBox 64 (cellBox (-515) (-510) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_11 : (NdAffineBox 64 (cellBox (-510) (-505) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_neg_L_12 : (NdAffineBox 64 (cellBox (-505) (-500) 10) AWindowBox RWindowBox).2 < 0 := by decide +kernel
lemma nd_pos_R_0 : 0 < (NdAffineBox 32 (cellBox (-150) (-145) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_R_1 : 0 < (NdAffineBox 32 (cellBox (-145) (-140) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_R_2 : 0 < (NdAffineBox 32 (cellBox (-140) (-135) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_R_3 : 0 < (NdAffineBox 32 (cellBox (-135) (-133) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_0 : 0 < (NdAffineBox 64 (cellBox (-126) (-120) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_1 : 0 < (NdAffineBox 32 (cellBox (-120) (-115) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_2 : 0 < (NdAffineBox 32 (cellBox (-115) (-110) 10) AWindowBox RWindowBox).1 := by decide +kernel
lemma nd_pos_I3_3 : 0 < (NdAffineBox 32 (cellBox (-110) (-105) 10) AWindowBox RWindowBox).1 := by decide +kernel

end CD005Scalar
