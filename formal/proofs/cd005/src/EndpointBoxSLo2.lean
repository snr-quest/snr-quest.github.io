import EndpointDefs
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

lemma epL2_JA128refLo2_lo_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * 0 + j) cbRef ATightBox RTightBox).1) = 1266913854113901 := by decide +kernel
lemma epL2_JA128refLo2_lo_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * 1 + j) cbRef ATightBox RTightBox).1) = 446497358024227 := by decide +kernel
lemma epL2_JA128refLo2_lo_sum : (∑ j ∈ Finset.range 128, (JcosAffineCellLow 128 j cbRef ATightBox RTightBox).1) = 1713411212138128 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JcosAffineCellLow 128 j cbRef ATightBox RTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef ATightBox RTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef ATightBox RTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef ATightBox RTightBox).1))]
  rw [epL2_JA128refLo2_lo_ch0, epL2_JA128refLo2_lo_ch1]
  decide +kernel
lemma epL2_JA128refLo2_hi_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * 0 + j) cbRef ATightBox RTightBox).2) = 1266926765521268 := by decide +kernel
lemma epL2_JA128refLo2_hi_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * 1 + j) cbRef ATightBox RTightBox).2) = 446502668277962 := by decide +kernel
lemma epL2_JA128refLo2_hi_sum : (∑ j ∈ Finset.range 128, (JcosAffineCellHigh 128 j cbRef ATightBox RTightBox).2) = 1713429433799230 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JcosAffineCellHigh 128 j cbRef ATightBox RTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef ATightBox RTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef ATightBox RTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef ATightBox RTightBox).2))]
  rw [epL2_JA128refLo2_hi_ch0, epL2_JA128refLo2_hi_ch1]
  decide +kernel
lemma epL2_JA128refLo2 : JcosAffineTotalBox 128 cbRef ATightBox RTightBox = (1713411212138128, 1713429433799230) := by
  unfold JcosAffineTotalBox
  rw [epL2_JA128refLo2_lo_sum, epL2_JA128refLo2_hi_sum]

lemma epL2_IT128fullLo_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 0 + j) cbFull ATightBox).1) = 636514087482985 := by decide +kernel
lemma epL2_IT128fullLo_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 1 + j) cbFull ATightBox).1) = 2925808065382722 := by decide +kernel
lemma epL2_IT128fullLo_lo_sum : (∑ j ∈ Finset.range 128, (I_cellLow 128 j cbFull ATightBox).1) = 3562322152865707 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellLow 128 j cbFull ATightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbFull ATightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbFull ATightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbFull ATightBox).1))]
  rw [epL2_IT128fullLo_lo_ch0, epL2_IT128fullLo_lo_ch1]
  decide +kernel
lemma epL2_IT128fullLo_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 0 + j) cbFull ATightBox).2) = 678363579186899 := by decide +kernel
lemma epL2_IT128fullLo_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 1 + j) cbFull ATightBox).2) = 5512286309867236 := by decide +kernel
lemma epL2_IT128fullLo_hi_sum : (∑ j ∈ Finset.range 128, (I_cellHigh 128 j cbFull ATightBox).2) = 6190649889054135 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellHigh 128 j cbFull ATightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbFull ATightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbFull ATightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbFull ATightBox).2))]
  rw [epL2_IT128fullLo_hi_ch0, epL2_IT128fullLo_hi_ch1]
  decide +kernel
lemma epL2_IT128fullLo : ITotalBox 128 cbFull ATightBox = (3562322152865707, 6190649889054135) := by
  unfold ITotalBox
  rw [epL2_IT128fullLo_lo_sum, epL2_IT128fullLo_hi_sum]

lemma epL2_Jc128fullLo_lo_ch0 : (∑ j ∈ Finset.range 64, (JcosCellLow 128 (64 * 0 + j) cbFull ATightBox RTightBox).1) = 1262050552864397 := by decide +kernel
lemma epL2_Jc128fullLo_lo_ch1 : (∑ j ∈ Finset.range 64, (JcosCellLow 128 (64 * 1 + j) cbFull ATightBox RTightBox).1) = 444764600512087 := by decide +kernel
lemma epL2_Jc128fullLo_lo_sum : (∑ j ∈ Finset.range 128, (JcosCellLow 128 j cbFull ATightBox RTightBox).1) = 1706815153376484 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JcosCellLow 128 j cbFull ATightBox RTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosCellLow 128 (64 * i + j) cbFull ATightBox RTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosCellLow 128 (64 * i + j) cbFull ATightBox RTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosCellLow 128 (64 * i + j) cbFull ATightBox RTightBox).1))]
  rw [epL2_Jc128fullLo_lo_ch0, epL2_Jc128fullLo_lo_ch1]
  decide +kernel
lemma epL2_Jc128fullLo_hi_ch0 : (∑ j ∈ Finset.range 64, (JcosCellHigh 128 (64 * 0 + j) cbFull ATightBox RTightBox).2) = 1270686649953866 := by decide +kernel
lemma epL2_Jc128fullLo_hi_ch1 : (∑ j ∈ Finset.range 64, (JcosCellHigh 128 (64 * 1 + j) cbFull ATightBox RTightBox).2) = 447857133778756 := by decide +kernel
lemma epL2_Jc128fullLo_hi_sum : (∑ j ∈ Finset.range 128, (JcosCellHigh 128 j cbFull ATightBox RTightBox).2) = 1718543783732622 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JcosCellHigh 128 j cbFull ATightBox RTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosCellHigh 128 (64 * i + j) cbFull ATightBox RTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosCellHigh 128 (64 * i + j) cbFull ATightBox RTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosCellHigh 128 (64 * i + j) cbFull ATightBox RTightBox).2))]
  rw [epL2_Jc128fullLo_hi_ch0, epL2_Jc128fullLo_hi_ch1]
  decide +kernel
lemma epL2_Jc128fullLo : JcosTotalBox 128 cbFull ATightBox RTightBox = (1706815153376484, 1718543783732622) := by
  unfold JcosTotalBox
  rw [epL2_Jc128fullLo_lo_sum, epL2_Jc128fullLo_hi_sum]

lemma epL2_Id128fullLo_lo_ch0 : (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * 0 + j) cbFull ATightBox).1) = -42240110309459 := by decide +kernel
lemma epL2_Id128fullLo_lo_ch1 : (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * 1 + j) cbFull ATightBox).1) = -53156322058310 := by decide +kernel
lemma epL2_Id128fullLo_lo_sum : (∑ j ∈ Finset.range 128, (IdAffineCellLow 128 j cbFull ATightBox).1) = -95396432367769 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (IdAffineCellLow 128 j cbFull ATightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * i + j) cbFull ATightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * i + j) cbFull ATightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * i + j) cbFull ATightBox).1))]
  rw [epL2_Id128fullLo_lo_ch0, epL2_Id128fullLo_lo_ch1]
  decide +kernel
lemma epL2_Id128fullLo_hi_ch0 : (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * 0 + j) cbFull ATightBox).2) = -39826794877898 := by decide +kernel
lemma epL2_Id128fullLo_hi_ch1 : (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * 1 + j) cbFull ATightBox).2) = -34990056108599 := by decide +kernel
lemma epL2_Id128fullLo_hi_sum : (∑ j ∈ Finset.range 128, (IdAffineCellHigh 128 j cbFull ATightBox).2) = -74816850986497 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (IdAffineCellHigh 128 j cbFull ATightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * i + j) cbFull ATightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * i + j) cbFull ATightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * i + j) cbFull ATightBox).2))]
  rw [epL2_Id128fullLo_hi_ch0, epL2_Id128fullLo_hi_ch1]
  decide +kernel
lemma epL2_Id128fullLo : IdAffineTotalBox 128 cbFull ATightBox = (-95396432367769, -74816850986497) := by
  unfold IdAffineTotalBox
  rw [epL2_Id128fullLo_lo_sum, epL2_Id128fullLo_hi_sum]

lemma epL2_Jd128fullLo_lo_ch0 : (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * 0 + j) cbFull ATightBox RTightBox).1) = -10886682658668 := by decide +kernel
lemma epL2_Jd128fullLo_lo_ch1 : (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * 1 + j) cbFull ATightBox RTightBox).1) = -3781393888588 := by decide +kernel
lemma epL2_Jd128fullLo_lo_sum : (∑ j ∈ Finset.range 128, (JdAffineCellLow 128 j cbFull ATightBox RTightBox).1) = -14668076547256 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JdAffineCellLow 128 j cbFull ATightBox RTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * i + j) cbFull ATightBox RTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * i + j) cbFull ATightBox RTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * i + j) cbFull ATightBox RTightBox).1))]
  rw [epL2_Jd128fullLo_lo_ch0, epL2_Jd128fullLo_lo_ch1]
  decide +kernel
lemma epL2_Jd128fullLo_hi_ch0 : (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * 0 + j) cbFull ATightBox RTightBox).2) = -10839457459340 := by decide +kernel
lemma epL2_Jd128fullLo_hi_ch1 : (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * 1 + j) cbFull ATightBox RTightBox).2) = -3765213296581 := by decide +kernel
lemma epL2_Jd128fullLo_hi_sum : (∑ j ∈ Finset.range 128, (JdAffineCellHigh 128 j cbFull ATightBox RTightBox).2) = -14604670755921 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JdAffineCellHigh 128 j cbFull ATightBox RTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * i + j) cbFull ATightBox RTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * i + j) cbFull ATightBox RTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * i + j) cbFull ATightBox RTightBox).2))]
  rw [epL2_Jd128fullLo_hi_ch0, epL2_Jd128fullLo_hi_ch1]
  decide +kernel
lemma epL2_Jd128fullLo : JdAffineTotalBox 128 cbFull ATightBox RTightBox = (-14668076547256, -14604670755921) := by
  unfold JdAffineTotalBox
  rw [epL2_Jd128fullLo_lo_sum, epL2_Jd128fullLo_hi_sum]

lemma epL2_I2_128fullLo_lo_ch0 : (∑ j ∈ Finset.range 64, (constCellLow 128 (IppCellBox 128 (64 * 0 + j) cbFull ATightBox)).1) = 2157401329339 := by decide +kernel
lemma epL2_I2_128fullLo_lo_ch1 : (∑ j ∈ Finset.range 64, (constCellLow 128 (IppCellBox 128 (64 * 1 + j) cbFull ATightBox)).1) = -206937331101 := by decide +kernel
lemma epL2_I2_128fullLo_lo_sum : (∑ j ∈ Finset.range 128, (constCellLow 128 (IppCellBox 128 j cbFull ATightBox)).1) = 1950463998238 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (constCellLow 128 (IppCellBox 128 j cbFull ATightBox)).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (constCellLow 128 (IppCellBox 128 (64 * i + j) cbFull ATightBox)).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (constCellLow 128 (IppCellBox 128 (64 * i + j) cbFull ATightBox)).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (constCellLow 128 (IppCellBox 128 (64 * i + j) cbFull ATightBox)).1))]
  rw [epL2_I2_128fullLo_lo_ch0, epL2_I2_128fullLo_lo_ch1]
  decide +kernel
lemma epL2_I2_128fullLo_hi_ch0 : (∑ j ∈ Finset.range 64, (constCellHigh 128 (IppCellBox 128 (64 * 0 + j) cbFull ATightBox)).2) = 2842274356993 := by decide +kernel
lemma epL2_I2_128fullLo_hi_ch1 : (∑ j ∈ Finset.range 64, (constCellHigh 128 (IppCellBox 128 (64 * 1 + j) cbFull ATightBox)).2) = -122944417663 := by decide +kernel
lemma epL2_I2_128fullLo_hi_sum : (∑ j ∈ Finset.range 128, (constCellHigh 128 (IppCellBox 128 j cbFull ATightBox)).2) = 2719329939330 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (constCellHigh 128 (IppCellBox 128 j cbFull ATightBox)).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (constCellHigh 128 (IppCellBox 128 (64 * i + j) cbFull ATightBox)).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (constCellHigh 128 (IppCellBox 128 (64 * i + j) cbFull ATightBox)).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (constCellHigh 128 (IppCellBox 128 (64 * i + j) cbFull ATightBox)).2))]
  rw [epL2_I2_128fullLo_hi_ch0, epL2_I2_128fullLo_hi_ch1]
  decide +kernel
lemma epL2_I2_128fullLo : I2TotalBox 128 cbFull ATightBox = (1950463998238, 2719329939330) := by
  unfold I2TotalBox
  rw [epL2_I2_128fullLo_lo_sum, epL2_I2_128fullLo_hi_sum]

lemma epL2_J2_128fullLo_lo_ch0 : (∑ j ∈ Finset.range 64, (constCellLow 128 (JppCellBox 128 (64 * 0 + j) cbFull ATightBox RTightBox)).1) = -94605429932 := by decide +kernel
lemma epL2_J2_128fullLo_lo_ch1 : (∑ j ∈ Finset.range 64, (constCellLow 128 (JppCellBox 128 (64 * 1 + j) cbFull ATightBox RTightBox)).1) = -32784073427 := by decide +kernel
lemma epL2_J2_128fullLo_lo_sum : (∑ j ∈ Finset.range 128, (constCellLow 128 (JppCellBox 128 j cbFull ATightBox RTightBox)).1) = -127389503359 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (constCellLow 128 (JppCellBox 128 j cbFull ATightBox RTightBox)).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (constCellLow 128 (JppCellBox 128 (64 * i + j) cbFull ATightBox RTightBox)).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (constCellLow 128 (JppCellBox 128 (64 * i + j) cbFull ATightBox RTightBox)).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (constCellLow 128 (JppCellBox 128 (64 * i + j) cbFull ATightBox RTightBox)).1))]
  rw [epL2_J2_128fullLo_lo_ch0, epL2_J2_128fullLo_lo_ch1]
  decide +kernel
lemma epL2_J2_128fullLo_hi_ch0 : (∑ j ∈ Finset.range 64, (constCellHigh 128 (JppCellBox 128 (64 * 0 + j) cbFull ATightBox RTightBox)).2) = -91791472212 := by decide +kernel
lemma epL2_J2_128fullLo_hi_ch1 : (∑ j ∈ Finset.range 64, (constCellHigh 128 (JppCellBox 128 (64 * 1 + j) cbFull ATightBox RTightBox)).2) = -31036487476 := by decide +kernel
lemma epL2_J2_128fullLo_hi_sum : (∑ j ∈ Finset.range 128, (constCellHigh 128 (JppCellBox 128 j cbFull ATightBox RTightBox)).2) = -122827959688 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (constCellHigh 128 (JppCellBox 128 j cbFull ATightBox RTightBox)).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (constCellHigh 128 (JppCellBox 128 (64 * i + j) cbFull ATightBox RTightBox)).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (constCellHigh 128 (JppCellBox 128 (64 * i + j) cbFull ATightBox RTightBox)).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (constCellHigh 128 (JppCellBox 128 (64 * i + j) cbFull ATightBox RTightBox)).2))]
  rw [epL2_J2_128fullLo_hi_ch0, epL2_J2_128fullLo_hi_ch1]
  decide +kernel
lemma epL2_J2_128fullLo : J2TotalBox 128 cbFull ATightBox RTightBox = (-127389503359, -122827959688) := by
  unfold J2TotalBox
  rw [epL2_J2_128fullLo_lo_sum, epL2_J2_128fullLo_hi_sum]

lemma J128_sLo_val :
    (JcosAffineTotalBox 128 cbRef ATightBox RTightBox).1 = 1713411212138128 ∧
      (JcosAffineTotalBox 128 cbRef ATightBox RTightBox).2 = 1713429433799230 := by
  unfold JcosAffineTotalBox
  rw [epL2_JA128refLo2_lo_sum, epL2_JA128refLo2_hi_sum]
  decide +kernel

lemma Nd_sLo_val :
    (NdAffineBox 128 cbFull ATightBox RTightBox).1 = -4581099692634 ∧
      (NdAffineBox 128 cbFull ATightBox RTightBox).2 = -2491255965585 := by
  unfold NdAffineBox NdBoxFrom
  rw [epL2_IT128fullLo, epL2_Jc128fullLo, epL2_Id128fullLo, epL2_Jd128fullLo, epL2_I2_128fullLo, epL2_J2_128fullLo]
  decide +kernel

end CD005Crossing
