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

lemma epS3_JA192C0HiLHi_lo_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 0 + j) cbC0HiL AHiTightBox RHiTightBox).1) = 302629015950344 := by decide +kernel
lemma epS3_JA192C0HiLHi_lo_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 1 + j) cbC0HiL AHiTightBox RHiTightBox).1) = 204193961263102 := by decide +kernel
lemma epS3_JA192C0HiLHi_lo_ch2 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 2 + j) cbC0HiL AHiTightBox RHiTightBox).1) = 70151495396439 := by decide +kernel
lemma epS3_JA192C0HiLHi_lo_sum : (∑ j ∈ Finset.range 192, (JcosAffineCellLow 192 j cbC0HiL AHiTightBox RHiTightBox).1) = 576974472609885 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (JcosAffineCellLow 192 j cbC0HiL AHiTightBox RHiTightBox).1) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0HiL AHiTightBox RHiTightBox).1)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0HiL AHiTightBox RHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0HiL AHiTightBox RHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0HiL AHiTightBox RHiTightBox).1))]
  rw [epS3_JA192C0HiLHi_lo_ch0, epS3_JA192C0HiLHi_lo_ch1, epS3_JA192C0HiLHi_lo_ch2]
  decide +kernel
lemma epS3_JA192C0HiLHi_hi_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 0 + j) cbC0HiL AHiTightBox RHiTightBox).2) = 302630112994761 := by decide +kernel
lemma epS3_JA192C0HiLHi_hi_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 1 + j) cbC0HiL AHiTightBox RHiTightBox).2) = 204195736548744 := by decide +kernel
lemma epS3_JA192C0HiLHi_hi_ch2 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 2 + j) cbC0HiL AHiTightBox RHiTightBox).2) = 70151827782730 := by decide +kernel
lemma epS3_JA192C0HiLHi_hi_sum : (∑ j ∈ Finset.range 192, (JcosAffineCellHigh 192 j cbC0HiL AHiTightBox RHiTightBox).2) = 576977677326235 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (JcosAffineCellHigh 192 j cbC0HiL AHiTightBox RHiTightBox).2) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0HiL AHiTightBox RHiTightBox).2)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0HiL AHiTightBox RHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0HiL AHiTightBox RHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0HiL AHiTightBox RHiTightBox).2))]
  rw [epS3_JA192C0HiLHi_hi_ch0, epS3_JA192C0HiLHi_hi_ch1, epS3_JA192C0HiLHi_hi_ch2]
  decide +kernel
lemma epS3_JA192C0HiLHi : JcosAffineTotalBox 192 cbC0HiL AHiTightBox RHiTightBox = (576974472609885, 576977677326235) := by
  unfold JcosAffineTotalBox
  rw [epS3_JA192C0HiLHi_lo_sum, epS3_JA192C0HiLHi_hi_sum]

lemma epS3_IT192C0HiLHi_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 0 + j) cbC0HiL AHiTightBox).1) = 24302094006520 := by decide +kernel
lemma epS3_IT192C0HiLHi_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 1 + j) cbC0HiL AHiTightBox).1) = 166068384297029 := by decide +kernel
lemma epS3_IT192C0HiLHi_lo_ch2 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 2 + j) cbC0HiL AHiTightBox).1) = 386630766951701 := by decide +kernel
lemma epS3_IT192C0HiLHi_lo_sum : (∑ j ∈ Finset.range 192, (I_cellLow 192 j cbC0HiL AHiTightBox).1) = 577001245255250 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (I_cellLow 192 j cbC0HiL AHiTightBox).1) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0HiL AHiTightBox).1)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0HiL AHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0HiL AHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0HiL AHiTightBox).1))]
  rw [epS3_IT192C0HiLHi_lo_ch0, epS3_IT192C0HiLHi_lo_ch1, epS3_IT192C0HiLHi_lo_ch2]
  decide +kernel
lemma epS3_IT192C0HiLHi_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 0 + j) cbC0HiL AHiTightBox).2) = 24302212636185 := by decide +kernel
lemma epS3_IT192C0HiLHi_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 1 + j) cbC0HiL AHiTightBox).2) = 166071085550611 := by decide +kernel
lemma epS3_IT192C0HiLHi_hi_ch2 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 2 + j) cbC0HiL AHiTightBox).2) = 386634609149150 := by decide +kernel
lemma epS3_IT192C0HiLHi_hi_sum : (∑ j ∈ Finset.range 192, (I_cellHigh 192 j cbC0HiL AHiTightBox).2) = 577007907335946 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (I_cellHigh 192 j cbC0HiL AHiTightBox).2) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0HiL AHiTightBox).2)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0HiL AHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0HiL AHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0HiL AHiTightBox).2))]
  rw [epS3_IT192C0HiLHi_hi_ch0, epS3_IT192C0HiLHi_hi_ch1, epS3_IT192C0HiLHi_hi_ch2]
  decide +kernel
lemma epS3_IT192C0HiLHi : ITotalBox 192 cbC0HiL AHiTightBox = (577001245255250, 577007907335946) := by
  unfold ITotalBox
  rw [epS3_IT192C0HiLHi_lo_sum, epS3_IT192C0HiLHi_hi_sum]

lemma epS3_JA192C0HiUHi_lo_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 0 + j) cbC0HiU AHiTightBox RHiTightBox).1) = 302617024914883 := by decide +kernel
lemma epS3_JA192C0HiUHi_lo_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 1 + j) cbC0HiU AHiTightBox RHiTightBox).1) = 204186551518731 := by decide +kernel
lemma epS3_JA192C0HiUHi_lo_ch2 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * 2 + j) cbC0HiU AHiTightBox RHiTightBox).1) = 70149153028137 := by decide +kernel
lemma epS3_JA192C0HiUHi_lo_sum : (∑ j ∈ Finset.range 192, (JcosAffineCellLow 192 j cbC0HiU AHiTightBox RHiTightBox).1) = 576952729461751 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (JcosAffineCellLow 192 j cbC0HiU AHiTightBox RHiTightBox).1) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0HiU AHiTightBox RHiTightBox).1)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0HiU AHiTightBox RHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0HiU AHiTightBox RHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 192 (64 * i + j) cbC0HiU AHiTightBox RHiTightBox).1))]
  rw [epS3_JA192C0HiUHi_lo_ch0, epS3_JA192C0HiUHi_lo_ch1, epS3_JA192C0HiUHi_lo_ch2]
  decide +kernel
lemma epS3_JA192C0HiUHi_hi_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 0 + j) cbC0HiU AHiTightBox RHiTightBox).2) = 302618121934570 := by decide +kernel
lemma epS3_JA192C0HiUHi_hi_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 1 + j) cbC0HiU AHiTightBox RHiTightBox).2) = 204188326779885 := by decide +kernel
lemma epS3_JA192C0HiUHi_hi_ch2 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * 2 + j) cbC0HiU AHiTightBox RHiTightBox).2) = 70149485412324 := by decide +kernel
lemma epS3_JA192C0HiUHi_hi_sum : (∑ j ∈ Finset.range 192, (JcosAffineCellHigh 192 j cbC0HiU AHiTightBox RHiTightBox).2) = 576955934126779 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (JcosAffineCellHigh 192 j cbC0HiU AHiTightBox RHiTightBox).2) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0HiU AHiTightBox RHiTightBox).2)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0HiU AHiTightBox RHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0HiU AHiTightBox RHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 192 (64 * i + j) cbC0HiU AHiTightBox RHiTightBox).2))]
  rw [epS3_JA192C0HiUHi_hi_ch0, epS3_JA192C0HiUHi_hi_ch1, epS3_JA192C0HiUHi_hi_ch2]
  decide +kernel
lemma epS3_JA192C0HiUHi : JcosAffineTotalBox 192 cbC0HiU AHiTightBox RHiTightBox = (576952729461751, 576955934126779) := by
  unfold JcosAffineTotalBox
  rw [epS3_JA192C0HiUHi_lo_sum, epS3_JA192C0HiUHi_hi_sum]

lemma epS3_IT192C0HiUHi_lo_ch0 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 0 + j) cbC0HiU AHiTightBox).1) = 24300027121394 := by decide +kernel
lemma epS3_IT192C0HiUHi_lo_ch1 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 1 + j) cbC0HiU AHiTightBox).1) = 166052919164735 := by decide +kernel
lemma epS3_IT192C0HiUHi_lo_ch2 : (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * 2 + j) cbC0HiU AHiTightBox).1) = 386587346306872 := by decide +kernel
lemma epS3_IT192C0HiUHi_lo_sum : (∑ j ∈ Finset.range 192, (I_cellLow 192 j cbC0HiU AHiTightBox).1) = 576940292593001 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (I_cellLow 192 j cbC0HiU AHiTightBox).1) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0HiU AHiTightBox).1)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0HiU AHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0HiU AHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellLow 192 (64 * i + j) cbC0HiU AHiTightBox).1))]
  rw [epS3_IT192C0HiUHi_lo_ch0, epS3_IT192C0HiUHi_lo_ch1, epS3_IT192C0HiUHi_lo_ch2]
  decide +kernel
lemma epS3_IT192C0HiUHi_hi_ch0 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 0 + j) cbC0HiU AHiTightBox).2) = 24300145729535 := by decide +kernel
lemma epS3_IT192C0HiUHi_hi_ch1 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 1 + j) cbC0HiU AHiTightBox).2) = 166055619798407 := by decide +kernel
lemma epS3_IT192C0HiUHi_hi_ch2 : (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * 2 + j) cbC0HiU AHiTightBox).2) = 386591187359824 := by decide +kernel
lemma epS3_IT192C0HiUHi_hi_sum : (∑ j ∈ Finset.range 192, (I_cellHigh 192 j cbC0HiU AHiTightBox).2) = 576946952887766 := by
  rw [show (192 : Nat) = 64 * 3 by norm_num, sum_range_chunks (fun j => (I_cellHigh 192 j cbC0HiU AHiTightBox).2) 3]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0HiU AHiTightBox).2)) 2,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0HiU AHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0HiU AHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (I_cellHigh 192 (64 * i + j) cbC0HiU AHiTightBox).2))]
  rw [epS3_IT192C0HiUHi_hi_ch0, epS3_IT192C0HiUHi_hi_ch1, epS3_IT192C0HiUHi_hi_ch2]
  decide +kernel
lemma epS3_IT192C0HiUHi : ITotalBox 192 cbC0HiU AHiTightBox = (576940292593001, 576946952887766) := by
  unfold ITotalBox
  rw [epS3_IT192C0HiUHi_lo_sum, epS3_IT192C0HiUHi_hi_sum]

lemma P_Hi_L_val :
    (PvalBoxA 192 cbC0HiL AHiTightBox RHiTightBox).1 = 23567929015 ∧
      (PvalBoxA 192 cbC0HiL AHiTightBox RHiTightBox).2 = 33434726061 := by
  unfold PvalBoxA
  rw [epS3_IT192C0HiLHi, epS3_JA192C0HiLHi]
  decide +kernel

lemma P_Hi_U_val :
    (PvalBoxA 192 cbC0HiU AHiTightBox RHiTightBox).1 = -15641533778 ∧
      (PvalBoxA 192 cbC0HiU AHiTightBox RHiTightBox).2 = -5776573985 := by
  unfold PvalBoxA
  rw [epS3_IT192C0HiUHi, epS3_JA192C0HiUHi]
  decide +kernel

end CD005Crossing
