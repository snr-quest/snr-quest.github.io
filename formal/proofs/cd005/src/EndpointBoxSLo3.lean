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

lemma epL3_JA192C0LoLLo_lo_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 0 + j) cbC0LoL ATightBox RTightBox).1) = 302697790526392 := by decide +kernel
lemma epL3_JA192C0LoLLo_lo_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 1 + j) cbC0LoL ATightBox RTightBox).1) = 204230839524033 := by decide +kernel
lemma epL3_JA192C0LoLLo_lo_ch2 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 2 + j) cbC0LoL ATightBox RTightBox).1) = 70162088623299 := by decide +kernel
lemma epL3_JA192C0LoLLo_lo_sum : (∑ j ∈ Finset.range 192, (JcosAffineCellLow 192 j cbC0LoL ATightBox RTightBox).1) = 577090718673724 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (JcosAffineCellLow 192 j cbC0LoL ATightBox RTightBox).1) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0LoL ATightBox RTightBox).1)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0LoL ATightBox RTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0LoL ATightBox RTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0LoL ATightBox RTightBox).1))]
  rw [epL3_JA192C0LoLLo_lo_ch0, epL3_JA192C0LoLLo_lo_ch1, epL3_JA192C0LoLLo_lo_ch2]
  decide +kernel
lemma epL3_JA192C0LoLLo_hi_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 0 + j) cbC0LoL ATightBox RTightBox).2) = 302698888897983 := by decide +kernel
lemma epL3_JA192C0LoLLo_hi_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 1 + j) cbC0LoL ATightBox RTightBox).2) = 204232616584355 := by decide +kernel
lemma epL3_JA192C0LoLLo_hi_ch2 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 2 + j) cbC0LoL ATightBox RTightBox).2) = 70162421248462 := by decide +kernel
lemma epL3_JA192C0LoLLo_hi_sum : (∑ j ∈ Finset.range 192, (JcosAffineCellHigh 192 j cbC0LoL ATightBox RTightBox).2) = 577093926730800 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (JcosAffineCellHigh 192 j cbC0LoL ATightBox RTightBox).2) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0LoL ATightBox RTightBox).2)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0LoL ATightBox RTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0LoL ATightBox RTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0LoL ATightBox RTightBox).2))]
  rw [epL3_JA192C0LoLLo_hi_ch0, epL3_JA192C0LoLLo_hi_ch1, epL3_JA192C0LoLLo_hi_ch2]
  decide +kernel
lemma epL3_JA192C0LoLLo : JcosAffineTotalBox 192 cbC0LoL ATightBox RTightBox = (577090718673724, 577093926730800) := by
  unfold JcosAffineTotalBox
  rw [epL3_JA192C0LoLLo_lo_sum, epL3_JA192C0LoLLo_hi_sum]

lemma epL3_IT192C0LoLLo_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 0 + j) cbC0LoL ATightBox).1) = 24304156652126 := by decide +kernel
lemma epL3_IT192C0LoLLo_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 1 + j) cbC0LoL ATightBox).1) = 166088022562338 := by decide +kernel
lemma epL3_IT192C0LoLLo_lo_ch2 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 2 + j) cbC0LoL ATightBox).1) = 386703729969406 := by decide +kernel
lemma epL3_IT192C0LoLLo_lo_sum : (∑ j ∈ Finset.range 192, (I_cellLow 192 j cbC0LoL ATightBox).1) = 577095909183870 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (I_cellLow 192 j cbC0LoL ATightBox).1) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0LoL ATightBox).1)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0LoL ATightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0LoL ATightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0LoL ATightBox).1))]
  rw [epL3_IT192C0LoLLo_lo_ch0, epL3_IT192C0LoLLo_lo_ch1, epL3_IT192C0LoLLo_lo_ch2]
  decide +kernel
lemma epL3_IT192C0LoLLo_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 0 + j) cbC0LoL ATightBox).2) = 24304275322813 := by decide +kernel
lemma epL3_IT192C0LoLLo_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 1 + j) cbC0LoL ATightBox).2) = 166090725260068 := by decide +kernel
lemma epL3_IT192C0LoLLo_hi_ch2 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 2 + j) cbC0LoL ATightBox).2) = 386707575195621 := by decide +kernel
lemma epL3_IT192C0LoLLo_hi_sum : (∑ j ∈ Finset.range 192, (I_cellHigh 192 j cbC0LoL ATightBox).2) = 577102575778502 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (I_cellHigh 192 j cbC0LoL ATightBox).2) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0LoL ATightBox).2)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0LoL ATightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0LoL ATightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0LoL ATightBox).2))]
  rw [epL3_IT192C0LoLLo_hi_ch0, epL3_IT192C0LoLLo_hi_ch1, epL3_IT192C0LoLLo_hi_ch2]
  decide +kernel
lemma epL3_IT192C0LoLLo : ITotalBox 192 cbC0LoL ATightBox = (577095909183870, 577102575778502) := by
  unfold ITotalBox
  rw [epL3_IT192C0LoLLo_lo_sum, epL3_IT192C0LoLLo_hi_sum]

lemma epL3_JA192C0LoULo_lo_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 0 + j) cbC0LoU ATightBox RTightBox).1) = 302692994422985 := by decide +kernel
lemma epL3_JA192C0LoULo_lo_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 1 + j) cbC0LoU ATightBox RTightBox).1) = 204227876026683 := by decide +kernel
lemma epL3_JA192C0LoULo_lo_ch2 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 2 + j) cbC0LoU ATightBox RTightBox).1) = 70161151850343 := by decide +kernel
lemma epL3_JA192C0LoULo_lo_sum : (∑ j ∈ Finset.range 192, (JcosAffineCellLow 192 j cbC0LoU ATightBox RTightBox).1) = 577082022300011 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (JcosAffineCellLow 192 j cbC0LoU ATightBox RTightBox).1) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0LoU ATightBox RTightBox).1)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0LoU ATightBox RTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0LoU ATightBox RTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0LoU ATightBox RTightBox).1))]
  rw [epL3_JA192C0LoULo_lo_ch0, epL3_JA192C0LoULo_lo_ch1, epL3_JA192C0LoULo_lo_ch2]
  decide +kernel
lemma epL3_JA192C0LoULo_hi_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 0 + j) cbC0LoU ATightBox RTightBox).2) = 302694092784673 := by decide +kernel
lemma epL3_JA192C0LoULo_hi_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 1 + j) cbC0LoU ATightBox RTightBox).2) = 204229653077198 := by decide +kernel
lemma epL3_JA192C0LoULo_hi_ch2 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 2 + j) cbC0LoU ATightBox RTightBox).2) = 70161484474680 := by decide +kernel
lemma epL3_JA192C0LoULo_hi_sum : (∑ j ∈ Finset.range 192, (JcosAffineCellHigh 192 j cbC0LoU ATightBox RTightBox).2) = 577085230336551 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (JcosAffineCellHigh 192 j cbC0LoU ATightBox RTightBox).2) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0LoU ATightBox RTightBox).2)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0LoU ATightBox RTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0LoU ATightBox RTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0LoU ATightBox RTightBox).2))]
  rw [epL3_JA192C0LoULo_hi_ch0, epL3_JA192C0LoULo_hi_ch1, epL3_JA192C0LoULo_hi_ch2]
  decide +kernel
lemma epL3_JA192C0LoULo : JcosAffineTotalBox 192 cbC0LoU ATightBox RTightBox = (577082022300011, 577085230336551) := by
  unfold JcosAffineTotalBox
  rw [epL3_JA192C0LoULo_lo_sum, epL3_JA192C0LoULo_hi_sum]

lemma epL3_IT192C0LoULo_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 0 + j) cbC0LoU ATightBox).1) = 24303330228561 := by decide +kernel
lemma epL3_IT192C0LoULo_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 1 + j) cbC0LoU ATightBox).1) = 166081838749946 := by decide +kernel
lemma epL3_IT192C0LoULo_lo_ch2 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 2 + j) cbC0LoU ATightBox).1) = 386686365889287 := by decide +kernel
lemma epL3_IT192C0LoULo_lo_sum : (∑ j ∈ Finset.range 192, (I_cellLow 192 j cbC0LoU ATightBox).1) = 577071534867794 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (I_cellLow 192 j cbC0LoU ATightBox).1) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0LoU ATightBox).1)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0LoU ATightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0LoU ATightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0LoU ATightBox).1))]
  rw [epL3_IT192C0LoULo_lo_ch0, epL3_IT192C0LoULo_lo_ch1, epL3_IT192C0LoULo_lo_ch2]
  decide +kernel
lemma epL3_IT192C0LoULo_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 0 + j) cbC0LoU ATightBox).2) = 24303448890641 := by decide +kernel
lemma epL3_IT192C0LoULo_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 1 + j) cbC0LoU ATightBox).2) = 166084541199852 := by decide +kernel
lemma epL3_IT192C0LoULo_hi_ch2 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 2 + j) cbC0LoU ATightBox).2) = 386690210657379 := by decide +kernel
lemma epL3_IT192C0LoULo_hi_sum : (∑ j ∈ Finset.range 192, (I_cellHigh 192 j cbC0LoU ATightBox).2) = 577078200747872 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (I_cellHigh 192 j cbC0LoU ATightBox).2) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0LoU ATightBox).2)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0LoU ATightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0LoU ATightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0LoU ATightBox).2))]
  rw [epL3_IT192C0LoULo_hi_ch0, epL3_IT192C0LoULo_hi_ch1, epL3_IT192C0LoULo_hi_ch2]
  decide +kernel
lemma epL3_IT192C0LoULo : ITotalBox 192 cbC0LoU ATightBox = (577071534867794, 577078200747872) := by
  unfold ITotalBox
  rw [epL3_IT192C0LoULo_lo_sum, epL3_IT192C0LoULo_hi_sum]

lemma P_Lo_L_val :
    (PvalBoxA 192 cbC0LoL ATightBox RTightBox).1 = 1982453070 ∧
      (PvalBoxA 192 cbC0LoL ATightBox RTightBox).2 = 11857104778 := by
  unfold PvalBoxA
  rw [epL3_IT192C0LoLLo, epL3_JA192C0LoLLo]
  decide +kernel

lemma P_Lo_U_val :
    (PvalBoxA 192 cbC0LoU ATightBox RTightBox).1 = -13695468757 ∧
      (PvalBoxA 192 cbC0LoU ATightBox RTightBox).2 = -3821552139 := by
  unfold PvalBoxA
  rw [epL3_IT192C0LoULo, epL3_JA192C0LoULo]
  decide +kernel

end CD005Crossing
