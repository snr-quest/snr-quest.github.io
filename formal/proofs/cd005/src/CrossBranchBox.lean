import CrossRootA0
import CrossRootA1
import CrossRootA2
import CrossRootA3
import RatioBoxes
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval CD005Crossing

namespace CD005Crossing

lemma Nperiod_pos_573 {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    0 < Nperiod (ratio (-573) 10) s := by
  by_cases h0 : s ≤ (42404 : ℝ) / 1600000
  · have hlo : (42400 : ℝ) / 1600000 = sLo := by norm_num [sLo]
    exact Nperiod_pos_573_G0 ⟨by rw [hlo]; exact hs.1, h0⟩
  · have h0' : (42404 : ℝ) / 1600000 ≤ s := le_of_not_ge h0
    by_cases h1 : s ≤ (42408 : ℝ) / 1600000
    · exact Nperiod_pos_573_G1 ⟨h0', h1⟩
    · have h1' : (42408 : ℝ) / 1600000 ≤ s := le_of_not_ge h1
      by_cases h2 : s ≤ (42412 : ℝ) / 1600000
      · exact Nperiod_pos_573_G2 ⟨h1', h2⟩
      · have h2' : (42412 : ℝ) / 1600000 ≤ s := le_of_not_ge h2
        have hhi : (42416 : ℝ) / 1600000 = sHi := by norm_num [sHi]
        exact Nperiod_pos_573_G3 ⟨h2', by rw [hhi]; exact hs.2⟩

lemma lt_branchStar_of_Npos {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10))
    (hpos : 0 < Nperiod c s) : c < branchStar s := by
  by_contra! h
  rcases eq_or_lt_of_le h with heq | hlt
  · subst c
    have hroot := (branchStar_spec hs).2
    linarith
  · have hneg := Nperiod_neg_of_branchStar_lt hs hc hlt
    linarith

lemma branchStar_gt_573 {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    ratio (-573) 10 < branchStar s := by
  apply lt_branchStar_of_Npos hs (by constructor <;> norm_num [ratio])
  exact Nperiod_pos_573 hs

lemma branchStar_lt_568' {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    branchStar s < ratio (-568) 10 := branchStar_lt_568 hs

lemma branchStar_mem_full {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    branchStar s ∈ Set.Icc (ratio (-573) 10) (ratio (-568) 10) :=
  ⟨(branchStar_gt_573 hs).le, (branchStar_lt_568' hs).le⟩

end CD005Crossing
