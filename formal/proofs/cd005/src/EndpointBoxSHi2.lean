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

lemma epS2_JA128refHi2_lo_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * 0 + j) cbRef AHiTightBox RHiTightBox).1) = 1266818145067185 := by decide +kernel
lemma epS2_JA128refHi2_lo_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * 1 + j) cbRef AHiTightBox RHiTightBox).1) = 446494836074158 := by decide +kernel
lemma epS2_JA128refHi2_lo_sum : (∑ j ∈ Finset.range 128, (JcosAffineCellLow 128 j cbRef AHiTightBox RHiTightBox).1) = 1713312981141343 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JcosAffineCellLow 128 j cbRef AHiTightBox RHiTightBox).1) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).1)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).1)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellLow 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).1))]
  rw [epS2_JA128refHi2_lo_ch0, epS2_JA128refHi2_lo_ch1]
  decide +kernel
lemma epS2_JA128refHi2_hi_ch0 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * 0 + j) cbRef AHiTightBox RHiTightBox).2) = 1266831043217313 := by decide +kernel
lemma epS2_JA128refHi2_hi_ch1 : (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * 1 + j) cbRef AHiTightBox RHiTightBox).2) = 446500142731018 := by decide +kernel
lemma epS2_JA128refHi2_hi_sum : (∑ j ∈ Finset.range 128, (JcosAffineCellHigh 128 j cbRef AHiTightBox RHiTightBox).2) = 1713331185948331 := by
  rw [show (128 : Nat) = 64 * 2 by norm_num, sum_range_chunks (fun j => (JcosAffineCellHigh 128 j cbRef AHiTightBox RHiTightBox).2) 2]
  rw [Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).2)) 1,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).2)) 0,
      Finset.sum_range_zero (fun i => (∑ j ∈ Finset.range 64, (JcosAffineCellHigh 128 (64 * i + j) cbRef AHiTightBox RHiTightBox).2))]
  rw [epS2_JA128refHi2_hi_ch0, epS2_JA128refHi2_hi_ch1]
  decide +kernel
lemma epS2_JA128refHi2 : JcosAffineTotalBox 128 cbRef AHiTightBox RHiTightBox = (1713312981141343, 1713331185948331) := by
  unfold JcosAffineTotalBox
  rw [epS2_JA128refHi2_lo_sum, epS2_JA128refHi2_hi_sum]

lemma J128_sHi_val :
    (JcosAffineTotalBox 128 cbRef AHiTightBox RHiTightBox).1 = 1713312981141343 ∧
      (JcosAffineTotalBox 128 cbRef AHiTightBox RHiTightBox).2 = 1713331185948331 := by
  unfold JcosAffineTotalBox
  rw [epS2_JA128refHi2_lo_sum, epS2_JA128refHi2_hi_sum]
  decide +kernel

end CD005Crossing
