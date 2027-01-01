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

lemma epL1_IT128refLo_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 0 + j) cbRef ATightBox).1) = 659158137467866 := by decide +kernel
lemma epL1_IT128refLo_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 1 + j) cbRef ATightBox).1) = 4426045114756344 := by decide +kernel
lemma epL1_IT128refLo_lo_sum : (∑ j ∈ Finset.range 128, (I_cellLow 128 j cbRef ATightBox).1) = 5085203252224210 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellLow 128 j cbRef ATightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbRef ATightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbRef ATightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbRef ATightBox).1))]
  rw [epL1_IT128refLo_lo_ch0, epL1_IT128refLo_lo_ch1]
  decide +kernel
lemma epL1_IT128refLo_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 0 + j) cbRef ATightBox).2) = 659448934910205 := by decide +kernel
lemma epL1_IT128refLo_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 1 + j) cbRef ATightBox).2) = 4428553551472088 := by decide +kernel
lemma epL1_IT128refLo_hi_sum : (∑ j ∈ Finset.range 128, (I_cellHigh 128 j cbRef ATightBox).2) = 5088002486382293 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellHigh 128 j cbRef ATightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbRef ATightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbRef ATightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbRef ATightBox).2))]
  rw [epL1_IT128refLo_hi_ch0, epL1_IT128refLo_hi_ch1]
  decide +kernel
lemma epL1_IT128refLo : ITotalBox 128 cbRef ATightBox = (5085203252224210, 5088002486382293) := by
  unfold ITotalBox
  rw [epL1_IT128refLo_lo_sum, epL1_IT128refLo_hi_sum]

lemma epL1_JA128refLo_lo_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * 0 + j) cbRef ATightBox RTightBox).1) = 1266913854113901 := by decide +kernel
lemma epL1_JA128refLo_lo_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * 1 + j) cbRef ATightBox RTightBox).1) = 446497358024227 := by decide +kernel
lemma epL1_JA128refLo_lo_sum : (∑ j ∈ Finset.range 128, (JcosAffineCellLow 128 j cbRef ATightBox RTightBox).1) = 1713411212138128 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JcosAffineCellLow 128 j cbRef ATightBox RTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef ATightBox RTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef ATightBox RTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef ATightBox RTightBox).1))]
  rw [epL1_JA128refLo_lo_ch0, epL1_JA128refLo_lo_ch1]
  decide +kernel
lemma epL1_JA128refLo_hi_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * 0 + j) cbRef ATightBox RTightBox).2) = 1266926765521268 := by decide +kernel
lemma epL1_JA128refLo_hi_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * 1 + j) cbRef ATightBox RTightBox).2) = 446502668277962 := by decide +kernel
lemma epL1_JA128refLo_hi_sum : (∑ j ∈ Finset.range 128, (JcosAffineCellHigh 128 j cbRef ATightBox RTightBox).2) = 1713429433799230 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JcosAffineCellHigh 128 j cbRef ATightBox RTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef ATightBox RTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef ATightBox RTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef ATightBox RTightBox).2))]
  rw [epL1_JA128refLo_hi_ch0, epL1_JA128refLo_hi_ch1]
  decide +kernel
lemma epL1_JA128refLo : JcosAffineTotalBox 128 cbRef ATightBox RTightBox = (1713411212138128, 1713429433799230) := by
  unfold JcosAffineTotalBox
  rw [epL1_JA128refLo_lo_sum, epL1_JA128refLo_hi_sum]

lemma epL1_Id128refLo_lo_ch0 : (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * 0 + j) cbRef ATightBox).1) = -41235166672024 := by decide +kernel
lemma epL1_Id128refLo_lo_ch1 : (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * 1 + j) cbRef ATightBox).1) = -45517989494350 := by decide +kernel
lemma epL1_Id128refLo_lo_sum : (∑ j ∈ Finset.range 128, (IdAffineCellLow 128 j cbRef ATightBox).1) = -86753156166374 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (IdAffineCellLow 128 j cbRef ATightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * i + j) cbRef ATightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * i + j) cbRef ATightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * i + j) cbRef ATightBox).1))]
  rw [epL1_Id128refLo_lo_ch0, epL1_Id128refLo_lo_ch1]
  decide +kernel
lemma epL1_Id128refLo_hi_ch0 : (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * 0 + j) cbRef ATightBox).2) = -41218681869163 := by decide +kernel
lemma epL1_Id128refLo_hi_ch1 : (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * 1 + j) cbRef ATightBox).2) = -45492652113394 := by decide +kernel
lemma epL1_Id128refLo_hi_sum : (∑ j ∈ Finset.range 128, (IdAffineCellHigh 128 j cbRef ATightBox).2) = -86711333982557 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (IdAffineCellHigh 128 j cbRef ATightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * i + j) cbRef ATightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * i + j) cbRef ATightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * i + j) cbRef ATightBox).2))]
  rw [epL1_Id128refLo_hi_ch0, epL1_Id128refLo_hi_ch1]
  decide +kernel
lemma epL1_Id128refLo : IdAffineTotalBox 128 cbRef ATightBox = (-86753156166374, -86711333982557) := by
  unfold IdAffineTotalBox
  rw [epL1_Id128refLo_lo_sum, epL1_Id128refLo_hi_sum]

lemma epL1_Jd128refLo_lo_ch0 : (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * 0 + j) cbRef ATightBox RTightBox).1) = -10858566425933 := by decide +kernel
lemma epL1_Jd128refLo_lo_ch1 : (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * 1 + j) cbRef ATightBox RTightBox).1) = -3771766475698 := by decide +kernel
lemma epL1_Jd128refLo_lo_sum : (∑ j ∈ Finset.range 128, (JdAffineCellLow 128 j cbRef ATightBox RTightBox).1) = -14630332901631 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JdAffineCellLow 128 j cbRef ATightBox RTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * i + j) cbRef ATightBox RTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * i + j) cbRef ATightBox RTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * i + j) cbRef ATightBox RTightBox).1))]
  rw [epL1_Jd128refLo_lo_ch0, epL1_Jd128refLo_lo_ch1]
  decide +kernel
lemma epL1_Jd128refLo_hi_ch0 : (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * 0 + j) cbRef ATightBox RTightBox).2) = -10858501331440 := by decide +kernel
lemma epL1_Jd128refLo_hi_ch1 : (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * 1 + j) cbRef ATightBox RTightBox).2) = -3771736433544 := by decide +kernel
lemma epL1_Jd128refLo_hi_sum : (∑ j ∈ Finset.range 128, (JdAffineCellHigh 128 j cbRef ATightBox RTightBox).2) = -14630237764984 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JdAffineCellHigh 128 j cbRef ATightBox RTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * i + j) cbRef ATightBox RTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * i + j) cbRef ATightBox RTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * i + j) cbRef ATightBox RTightBox).2))]
  rw [epL1_Jd128refLo_hi_ch0, epL1_Jd128refLo_hi_ch1]
  decide +kernel
lemma epL1_Jd128refLo : JdAffineTotalBox 128 cbRef ATightBox RTightBox = (-14630332901631, -14630237764984) := by
  unfold JdAffineTotalBox
  rw [epL1_Jd128refLo_lo_sum, epL1_Jd128refLo_hi_sum]

lemma epL1_IT512refLo_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 0 + j) cbRef ATightBox).1) = 19807195977646 := by decide +kernel
lemma epL1_IT512refLo_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 1 + j) cbRef ATightBox).1) = 101843736473564 := by decide +kernel
lemma epL1_IT512refLo_lo_ch2 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 2 + j) cbRef ATightBox).1) = 206536093076061 := by decide +kernel
lemma epL1_IT512refLo_lo_ch3 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 3 + j) cbRef ATightBox).1) = 331118846740945 := by decide +kernel
lemma epL1_IT512refLo_lo_ch4 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 4 + j) cbRef ATightBox).1) = 496309922596916 := by decide +kernel
lemma epL1_IT512refLo_lo_ch5 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 5 + j) cbRef ATightBox).1) = 748426463643083 := by decide +kernel
lemma epL1_IT512refLo_lo_ch6 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 6 + j) cbRef ATightBox).1) = 1202893911063401 := by decide +kernel
lemma epL1_IT512refLo_lo_ch7 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 7 + j) cbRef ATightBox).1) = 1979824569461912 := by decide +kernel
lemma epL1_IT512refLo_lo_sum : (∑ j ∈ Finset.range 512, (I_cellLow 512 j cbRef ATightBox).1) = 5086760739033528 := by
  rw [show (512 : Nat) = 64 * 8 by norm_num, sum_range_chunks (fun j => (I_cellLow 512 j cbRef ATightBox).1) 8]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef ATightBox).1)) 7,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef ATightBox).1)) 6,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef ATightBox).1)) 5,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef ATightBox).1)) 4,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef ATightBox).1)) 3,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef ATightBox).1)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef ATightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef ATightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef ATightBox).1))]
  rw [epL1_IT512refLo_lo_ch0, epL1_IT512refLo_lo_ch1, epL1_IT512refLo_lo_ch2, epL1_IT512refLo_lo_ch3, epL1_IT512refLo_lo_ch4, epL1_IT512refLo_lo_ch5, epL1_IT512refLo_lo_ch6, epL1_IT512refLo_lo_ch7]
  decide +kernel
lemma epL1_IT512refLo_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 0 + j) cbRef ATightBox).2) = 19807887195257 := by decide +kernel
lemma epL1_IT512refLo_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 1 + j) cbRef ATightBox).2) = 101847551449447 := by decide +kernel
lemma epL1_IT512refLo_hi_ch2 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 2 + j) cbRef ATightBox).2) = 206542215481217 := by decide +kernel
lemma epL1_IT512refLo_hi_ch3 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 3 + j) cbRef ATightBox).2) = 331127257077750 := by decide +kernel
lemma epL1_IT512refLo_hi_ch4 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 4 + j) cbRef ATightBox).2) = 496323062448565 := by decide +kernel
lemma epL1_IT512refLo_hi_ch5 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 5 + j) cbRef ATightBox).2) = 748452183691605 := by decide +kernel
lemma epL1_IT512refLo_hi_ch6 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 6 + j) cbRef ATightBox).2) = 1202956701709602 := by decide +kernel
lemma epL1_IT512refLo_hi_ch7 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 7 + j) cbRef ATightBox).2) = 1979898618063059 := by decide +kernel
lemma epL1_IT512refLo_hi_sum : (∑ j ∈ Finset.range 512, (I_cellHigh 512 j cbRef ATightBox).2) = 5086955477116502 := by
  rw [show (512 : Nat) = 64 * 8 by norm_num, sum_range_chunks (fun j => (I_cellHigh 512 j cbRef ATightBox).2) 8]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef ATightBox).2)) 7,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef ATightBox).2)) 6,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef ATightBox).2)) 5,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef ATightBox).2)) 4,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef ATightBox).2)) 3,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef ATightBox).2)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef ATightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef ATightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef ATightBox).2))]
  rw [epL1_IT512refLo_hi_ch0, epL1_IT512refLo_hi_ch1, epL1_IT512refLo_hi_ch2, epL1_IT512refLo_hi_ch3, epL1_IT512refLo_hi_ch4, epL1_IT512refLo_hi_ch5, epL1_IT512refLo_hi_ch6, epL1_IT512refLo_hi_ch7]
  decide +kernel
lemma epL1_IT512refLo : ITotalBox 512 cbRef ATightBox = (5086760739033528, 5086955477116502) := by
  unfold ITotalBox
  rw [epL1_IT512refLo_lo_sum, epL1_IT512refLo_hi_sum]

lemma N_sLo_val :
    (NBoxA 128 cbRef ATightBox RTightBox).1 = -271932250080 ∧
      (NBoxA 128 cbRef ATightBox RTightBox).2 = -133274792240 := by
  unfold NBoxA NBoxFrom
  rw [epL1_IT128refLo, epL1_JA128refLo, epL1_Id128refLo, epL1_Jd128refLo]
  decide +kernel

lemma I512_sLo_val :
    (ITotalBox 512 cbRef ATightBox).1 = 5086760739033528 ∧
      (ITotalBox 512 cbRef ATightBox).2 = 5086955477116502 := by
  unfold ITotalBox
  rw [epL1_IT512refLo_lo_sum, epL1_IT512refLo_hi_sum]
  decide +kernel

end CD005Crossing
