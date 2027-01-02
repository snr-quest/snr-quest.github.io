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

lemma epS4_IT128C0HiLHi_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 0 + j) cbC0HiL AHiTightBox).1) = 81430241879886 := by decide +kernel
lemma epS4_IT128C0HiLHi_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 1 + j) cbC0HiL AHiTightBox).1) = 495565755237721 := by decide +kernel
lemma epS4_IT128C0HiLHi_lo_sum : (∑ j ∈ Finset.range 128, (I_cellLow 128 j cbC0HiL AHiTightBox).1) = 576995997117607 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellLow 128 j cbC0HiL AHiTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0HiL AHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0HiL AHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0HiL AHiTightBox).1))]
  rw [epS4_IT128C0HiLHi_lo_ch0, epS4_IT128C0HiLHi_lo_ch1]
  decide +kernel
lemma epS4_IT128C0HiLHi_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 0 + j) cbC0HiL AHiTightBox).2) = 81432044760169 := by decide +kernel
lemma epS4_IT128C0HiLHi_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 1 + j) cbC0HiL AHiTightBox).2) = 495578916863212 := by decide +kernel
lemma epS4_IT128C0HiLHi_hi_sum : (∑ j ∈ Finset.range 128, (I_cellHigh 128 j cbC0HiL AHiTightBox).2) = 577010961623381 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellHigh 128 j cbC0HiL AHiTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0HiL AHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0HiL AHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0HiL AHiTightBox).2))]
  rw [epS4_IT128C0HiLHi_hi_ch0, epS4_IT128C0HiLHi_hi_ch1]
  decide +kernel
lemma epS4_IT128C0HiLHi : ITotalBox 128 cbC0HiL AHiTightBox = (576995997117607, 577010961623381) := by
  unfold ITotalBox
  rw [epS4_IT128C0HiLHi_lo_sum, epS4_IT128C0HiLHi_hi_sum]

lemma epS4_IT128C0HiUHi_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 0 + j) cbC0HiU AHiTightBox).1) = 81423110898351 := by decide +kernel
lemma epS4_IT128C0HiUHi_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 1 + j) cbC0HiU AHiTightBox).1) = 495511934963407 := by decide +kernel
lemma epS4_IT128C0HiUHi_lo_sum : (∑ j ∈ Finset.range 128, (I_cellLow 128 j cbC0HiU AHiTightBox).1) = 576935045861758 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellLow 128 j cbC0HiU AHiTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0HiU AHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0HiU AHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0HiU AHiTightBox).1))]
  rw [epS4_IT128C0HiUHi_lo_ch0, epS4_IT128C0HiUHi_lo_ch1]
  decide +kernel
lemma epS4_IT128C0HiUHi_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 0 + j) cbC0HiU AHiTightBox).2) = 81424913416805 := by decide +kernel
lemma epS4_IT128C0HiUHi_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 1 + j) cbC0HiU AHiTightBox).2) = 495525092935025 := by decide +kernel
lemma epS4_IT128C0HiUHi_hi_sum : (∑ j ∈ Finset.range 128, (I_cellHigh 128 j cbC0HiU AHiTightBox).2) = 576950006351830 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellHigh 128 j cbC0HiU AHiTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0HiU AHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0HiU AHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0HiU AHiTightBox).2))]
  rw [epS4_IT128C0HiUHi_hi_ch0, epS4_IT128C0HiUHi_hi_ch1]
  decide +kernel
lemma epS4_IT128C0HiUHi : ITotalBox 128 cbC0HiU AHiTightBox = (576935045861758, 576950006351830) := by
  unfold ITotalBox
  rw [epS4_IT128C0HiUHi_lo_sum, epS4_IT128C0HiUHi_hi_sum]

lemma I0_Hi_L_val :
    (ITotalBox 128 cbC0HiL AHiTightBox).1 = 576995997117607 ∧
      (ITotalBox 128 cbC0HiL AHiTightBox).2 = 577010961623381 := by
  unfold ITotalBox
  rw [epS4_IT128C0HiLHi_lo_sum, epS4_IT128C0HiLHi_hi_sum]
  decide +kernel

lemma I0_Hi_U_val :
    (ITotalBox 128 cbC0HiU AHiTightBox).1 = 576935045861758 ∧
      (ITotalBox 128 cbC0HiU AHiTightBox).2 = 576950006351830 := by
  unfold ITotalBox
  rw [epS4_IT128C0HiUHi_lo_sum, epS4_IT128C0HiUHi_hi_sum]
  decide +kernel

end CD005Crossing
