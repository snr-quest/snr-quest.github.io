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

lemma epS1_IT128refHi_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 0 + j) cbRef AHiTightBox).1) = 659644776339581 := by decide +kernel
lemma epS1_IT128refHi_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 1 + j) cbRef AHiTightBox).1) = 4427015067851770 := by decide +kernel
lemma epS1_IT128refHi_lo_sum : (∑ j ∈ Finset.range 128, (I_cellLow 128 j cbRef AHiTightBox).1) = 5086659844191351 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellLow 128 j cbRef AHiTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbRef AHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbRef AHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbRef AHiTightBox).1))]
  rw [epS1_IT128refHi_lo_ch0, epS1_IT128refHi_lo_ch1]
  decide +kernel
lemma epS1_IT128refHi_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 0 + j) cbRef AHiTightBox).2) = 659936508013283 := by decide +kernel
lemma epS1_IT128refHi_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 1 + j) cbRef AHiTightBox).2) = 4429524379789954 := by decide +kernel
lemma epS1_IT128refHi_hi_sum : (∑ j ∈ Finset.range 128, (I_cellHigh 128 j cbRef AHiTightBox).2) = 5089460887803237 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellHigh 128 j cbRef AHiTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbRef AHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbRef AHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbRef AHiTightBox).2))]
  rw [epS1_IT128refHi_hi_ch0, epS1_IT128refHi_hi_ch1]
  decide +kernel
lemma epS1_IT128refHi : ITotalBox 128 cbRef AHiTightBox = (5086659844191351, 5089460887803237) := by
  unfold ITotalBox
  rw [epS1_IT128refHi_lo_sum, epS1_IT128refHi_hi_sum]

lemma epS1_JA128refHi_lo_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * 0 + j) cbRef AHiTightBox RHiTightBox).1) = 1266818145067185 := by decide +kernel
lemma epS1_JA128refHi_lo_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * 1 + j) cbRef AHiTightBox RHiTightBox).1) = 446494836074158 := by decide +kernel
lemma epS1_JA128refHi_lo_sum : (∑ j ∈ Finset.range 128, (JcosAffineCellLow 128 j cbRef AHiTightBox RHiTightBox).1) = 1713312981141343 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JcosAffineCellLow 128 j cbRef AHiTightBox RHiTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).1))]
  rw [epS1_JA128refHi_lo_ch0, epS1_JA128refHi_lo_ch1]
  decide +kernel
lemma epS1_JA128refHi_hi_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * 0 + j) cbRef AHiTightBox RHiTightBox).2) = 1266831043217313 := by decide +kernel
lemma epS1_JA128refHi_hi_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * 1 + j) cbRef AHiTightBox RHiTightBox).2) = 446500142731018 := by decide +kernel
lemma epS1_JA128refHi_hi_sum : (∑ j ∈ Finset.range 128, (JcosAffineCellHigh 128 j cbRef AHiTightBox RHiTightBox).2) = 1713331185948331 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JcosAffineCellHigh 128 j cbRef AHiTightBox RHiTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).2))]
  rw [epS1_JA128refHi_hi_ch0, epS1_JA128refHi_hi_ch1]
  decide +kernel
lemma epS1_JA128refHi : JcosAffineTotalBox 128 cbRef AHiTightBox RHiTightBox = (1713312981141343, 1713331185948331) := by
  unfold JcosAffineTotalBox
  rw [epS1_JA128refHi_lo_sum, epS1_JA128refHi_hi_sum]

lemma epS1_Id128refHi_lo_ch0 : (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * 0 + j) cbRef AHiTightBox).1) = -41305044294447 := by decide +kernel
lemma epS1_Id128refHi_lo_ch1 : (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * 1 + j) cbRef AHiTightBox).1) = -45528294147147 := by decide +kernel
lemma epS1_Id128refHi_lo_sum : (∑ j ∈ Finset.range 128, (IdAffineCellLow 128 j cbRef AHiTightBox).1) = -86833338441594 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (IdAffineCellLow 128 j cbRef AHiTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * i + j) cbRef AHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * i + j) cbRef AHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellLow 128 (64 * i + j) cbRef AHiTightBox).1))]
  rw [epS1_Id128refHi_lo_ch0, epS1_Id128refHi_lo_ch1]
  decide +kernel
lemma epS1_Id128refHi_hi_ch0 : (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * 0 + j) cbRef AHiTightBox).2) = -41288454440428 := by decide +kernel
lemma epS1_Id128refHi_hi_ch1 : (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * 1 + j) cbRef AHiTightBox).2) = -45502947343554 := by decide +kernel
lemma epS1_Id128refHi_hi_sum : (∑ j ∈ Finset.range 128, (IdAffineCellHigh 128 j cbRef AHiTightBox).2) = -86791401783982 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (IdAffineCellHigh 128 j cbRef AHiTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (IdAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox).2))]
  rw [epS1_Id128refHi_hi_ch0, epS1_Id128refHi_hi_ch1]
  decide +kernel
lemma epS1_Id128refHi : IdAffineTotalBox 128 cbRef AHiTightBox = (-86833338441594, -86791401783982) := by
  unfold IdAffineTotalBox
  rw [epS1_Id128refHi_lo_sum, epS1_Id128refHi_hi_sum]

lemma epS1_Jd128refHi_lo_ch0 : (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * 0 + j) cbRef AHiTightBox RHiTightBox).1) = -10857770549393 := by decide +kernel
lemma epS1_Jd128refHi_lo_ch1 : (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * 1 + j) cbRef AHiTightBox RHiTightBox).1) = -3771785078136 := by decide +kernel
lemma epS1_Jd128refHi_lo_sum : (∑ j ∈ Finset.range 128, (JdAffineCellLow 128 j cbRef AHiTightBox RHiTightBox).1) = -14629555627529 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JdAffineCellLow 128 j cbRef AHiTightBox RHiTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellLow 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).1))]
  rw [epS1_Jd128refHi_lo_ch0, epS1_Jd128refHi_lo_ch1]
  decide +kernel
lemma epS1_Jd128refHi_hi_ch0 : (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * 0 + j) cbRef AHiTightBox RHiTightBox).2) = -10857705519419 := by decide +kernel
lemma epS1_Jd128refHi_hi_ch1 : (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * 1 + j) cbRef AHiTightBox RHiTightBox).2) = -3771755054060 := by decide +kernel
lemma epS1_Jd128refHi_hi_sum : (∑ j ∈ Finset.range 128, (JdAffineCellHigh 128 j cbRef AHiTightBox RHiTightBox).2) = -14629460573479 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JdAffineCellHigh 128 j cbRef AHiTightBox RHiTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JdAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).2))]
  rw [epS1_Jd128refHi_hi_ch0, epS1_Jd128refHi_hi_ch1]
  decide +kernel
lemma epS1_Jd128refHi : JdAffineTotalBox 128 cbRef AHiTightBox RHiTightBox = (-14629555627529, -14629460573479) := by
  unfold JdAffineTotalBox
  rw [epS1_Jd128refHi_lo_sum, epS1_Jd128refHi_hi_sum]

lemma epS1_IT512refHi_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 0 + j) cbRef AHiTightBox).1) = 19858316471449 := by decide +kernel
lemma epS1_IT512refHi_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 1 + j) cbRef AHiTightBox).1) = 101984702896272 := by decide +kernel
lemma epS1_IT512refHi_lo_ch2 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 2 + j) cbRef AHiTightBox).1) = 206685238996633 := by decide +kernel
lemma epS1_IT512refHi_lo_ch3 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 3 + j) cbRef AHiTightBox).1) = 331264774579134 := by decide +kernel
lemma epS1_IT512refHi_lo_ch4 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 4 + j) cbRef AHiTightBox).1) = 496463528576532 := by decide +kernel
lemma epS1_IT512refHi_lo_ch5 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 5 + j) cbRef AHiTightBox).1) = 748608107122320 := by decide +kernel
lemma epS1_IT512refHi_lo_ch6 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 6 + j) cbRef AHiTightBox).1) = 1203144651048443 := by decide +kernel
lemma epS1_IT512refHi_lo_ch7 : (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * 7 + j) cbRef AHiTightBox).1) = 1980208962586126 := by decide +kernel
lemma epS1_IT512refHi_lo_sum : (∑ j ∈ Finset.range 512, (I_cellLow 512 j cbRef AHiTightBox).1) = 5088218282276909 := by
  rw [show (512 : Nat) = 64 * 8 by norm_num, sum_range_chunks (fun j => (I_cellLow 512 j cbRef AHiTightBox).1) 8]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef AHiTightBox).1)) 7,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef AHiTightBox).1)) 6,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef AHiTightBox).1)) 5,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef AHiTightBox).1)) 4,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef AHiTightBox).1)) 3,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef AHiTightBox).1)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef AHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef AHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 512 (64 * i + j) cbRef AHiTightBox).1))]
  rw [epS1_IT512refHi_lo_ch0, epS1_IT512refHi_lo_ch1, epS1_IT512refHi_lo_ch2, epS1_IT512refHi_lo_ch3, epS1_IT512refHi_lo_ch4, epS1_IT512refHi_lo_ch5, epS1_IT512refHi_lo_ch6, epS1_IT512refHi_lo_ch7]
  decide +kernel
lemma epS1_IT512refHi_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 0 + j) cbRef AHiTightBox).2) = 19859015145863 := by decide +kernel
lemma epS1_IT512refHi_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 1 + j) cbRef AHiTightBox).2) = 101988541129355 := by decide +kernel
lemma epS1_IT512refHi_hi_ch2 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 2 + j) cbRef AHiTightBox).2) = 206691379020800 := by decide +kernel
lemma epS1_IT512refHi_hi_ch3 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 3 + j) cbRef AHiTightBox).2) = 331273197229985 := by decide +kernel
lemma epS1_IT512refHi_hi_ch4 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 4 + j) cbRef AHiTightBox).2) = 496476679123311 := by decide +kernel
lemma epS1_IT512refHi_hi_ch5 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 5 + j) cbRef AHiTightBox).2) = 748633839783909 := by decide +kernel
lemma epS1_IT512refHi_hi_ch6 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 6 + j) cbRef AHiTightBox).2) = 1203207462892317 := by decide +kernel
lemma epS1_IT512refHi_hi_ch7 : (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * 7 + j) cbRef AHiTightBox).2) = 1980283038901020 := by decide +kernel
lemma epS1_IT512refHi_hi_sum : (∑ j ∈ Finset.range 512, (I_cellHigh 512 j cbRef AHiTightBox).2) = 5088413153226560 := by
  rw [show (512 : Nat) = 64 * 8 by norm_num, sum_range_chunks (fun j => (I_cellHigh 512 j cbRef AHiTightBox).2) 8]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef AHiTightBox).2)) 7,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef AHiTightBox).2)) 6,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef AHiTightBox).2)) 5,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef AHiTightBox).2)) 4,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef AHiTightBox).2)) 3,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef AHiTightBox).2)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef AHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef AHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 512 (64 * i + j) cbRef AHiTightBox).2))]
  rw [epS1_IT512refHi_hi_ch0, epS1_IT512refHi_hi_ch1, epS1_IT512refHi_hi_ch2, epS1_IT512refHi_hi_ch3, epS1_IT512refHi_hi_ch4, epS1_IT512refHi_hi_ch5, epS1_IT512refHi_hi_ch6, epS1_IT512refHi_hi_ch7]
  decide +kernel
lemma epS1_IT512refHi : ITotalBox 512 cbRef AHiTightBox = (5088218282276909, 5088413153226560) := by
  unfold ITotalBox
  rw [epS1_IT512refHi_lo_sum, epS1_IT512refHi_hi_sum]

lemma N_sHi_val :
    (NBoxA 128 cbRef AHiTightBox RHiTightBox).1 = -188530983316 ∧
      (NBoxA 128 cbRef AHiTightBox RHiTightBox).2 = -49660320831 := by
  unfold NBoxA NBoxFrom
  rw [epS1_IT128refHi, epS1_JA128refHi, epS1_Id128refHi, epS1_Jd128refHi]
  decide +kernel

lemma I512_sHi_val :
    (ITotalBox 512 cbRef AHiTightBox).1 = 5088218282276909 ∧
      (ITotalBox 512 cbRef AHiTightBox).2 = 5088413153226560 := by
  unfold ITotalBox
  rw [epS1_IT512refHi_lo_sum, epS1_IT512refHi_hi_sum]
  decide +kernel

end CD005Crossing
