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

lemma epL4_IT128C0LoLLo_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 0 + j) cbC0LoL ATightBox).1) = 81438053243131 := by decide +kernel
lemma epL4_IT128C0LoLLo_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 1 + j) cbC0LoL ATightBox).1) = 495652604159524 := by decide +kernel
lemma epL4_IT128C0LoLLo_lo_sum : (∑ j ∈ Finset.range 128, (I_cellLow 128 j cbC0LoL ATightBox).1) = 577090657402655 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellLow 128 j cbC0LoL ATightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0LoL ATightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0LoL ATightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0LoL ATightBox).1))]
  rw [epL4_IT128C0LoLLo_lo_ch0, epL4_IT128C0LoLLo_lo_ch1]
  decide +kernel
lemma epL4_IT128C0LoLLo_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 0 + j) cbC0LoL ATightBox).2) = 81439856884617 := by decide +kernel
lemma epL4_IT128C0LoLLo_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 1 + j) cbC0LoL ATightBox).2) = 495665775176592 := by decide +kernel
lemma epL4_IT128C0LoLLo_hi_sum : (∑ j ∈ Finset.range 128, (I_cellHigh 128 j cbC0LoL ATightBox).2) = 577105632061209 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellHigh 128 j cbC0LoL ATightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0LoL ATightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0LoL ATightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0LoL ATightBox).2))]
  rw [epL4_IT128C0LoLLo_hi_ch0, epL4_IT128C0LoLLo_hi_ch1]
  decide +kernel
lemma epL4_IT128C0LoLLo : ITotalBox 128 cbC0LoL ATightBox = (577090657402655, 577105632061209) := by
  unfold ITotalBox
  rw [epL4_IT128C0LoLLo_lo_sum, epL4_IT128C0LoLLo_hi_sum]

lemma epL4_IT128C0LoULo_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 0 + j) cbC0LoU ATightBox).1) = 81435201961535 := by decide +kernel
lemma epL4_IT128C0LoULo_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * 1 + j) cbC0LoU ATightBox).1) = 495631081688090 := by decide +kernel
lemma epL4_IT128C0LoULo_lo_sum : (∑ j ∈ Finset.range 128, (I_cellLow 128 j cbC0LoU ATightBox).1) = 577066283649625 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellLow 128 j cbC0LoU ATightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0LoU ATightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0LoU ATightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 128 (64 * i + j) cbC0LoU ATightBox).1))]
  rw [epL4_IT128C0LoULo_lo_ch0, epL4_IT128C0LoULo_lo_ch1]
  decide +kernel
lemma epL4_IT128C0LoULo_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 0 + j) cbC0LoU ATightBox).2) = 81437005458290 := by decide +kernel
lemma epL4_IT128C0LoULo_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * 1 + j) cbC0LoU ATightBox).2) = 495644251243079 := by decide +kernel
lemma epL4_IT128C0LoULo_hi_sum : (∑ j ∈ Finset.range 128, (I_cellHigh 128 j cbC0LoU ATightBox).2) = 577081256701369 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (I_cellHigh 128 j cbC0LoU ATightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0LoU ATightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0LoU ATightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 128 (64 * i + j) cbC0LoU ATightBox).2))]
  rw [epL4_IT128C0LoULo_hi_ch0, epL4_IT128C0LoULo_hi_ch1]
  decide +kernel
lemma epL4_IT128C0LoULo : ITotalBox 128 cbC0LoU ATightBox = (577066283649625, 577081256701369) := by
  unfold ITotalBox
  rw [epL4_IT128C0LoULo_lo_sum, epL4_IT128C0LoULo_hi_sum]

lemma I0_Lo_L_val :
    (ITotalBox 128 cbC0LoL ATightBox).1 = 577090657402655 ∧
      (ITotalBox 128 cbC0LoL ATightBox).2 = 577105632061209 := by
  unfold ITotalBox
  rw [epL4_IT128C0LoLLo_lo_sum, epL4_IT128C0LoLLo_hi_sum]
  decide +kernel

lemma I0_Lo_U_val :
    (ITotalBox 128 cbC0LoU ATightBox).1 = 577066283649625 ∧
      (ITotalBox 128 cbC0LoU ATightBox).2 = 577081256701369 := by
  unfold ITotalBox
  rw [epL4_IT128C0LoULo_lo_sum, epL4_IT128C0LoULo_hi_sum]
  decide +kernel

end CD005Crossing
