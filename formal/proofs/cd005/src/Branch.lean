import C0Certificate
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

noncomputable def branchStar (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc sLo sHi then Classical.choose (windowStarRoot hs) else 0

noncomputable def branchMin (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc sLo sHi then Classical.choose (windowMinRoot hs) else 0

lemma branchStar_spec {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    branchStar s ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10) ∧
      Nperiod (branchStar s) s = 0 := by
  unfold branchStar
  rw [dif_pos hs]
  exact (Classical.choose_spec (windowStarRoot hs)).1

lemma branchMin_spec {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    branchMin s ∈ Set.Icc (ratio (-133) 10) (ratio (-126) 10) ∧
      Nperiod (branchMin s) s = 0 := by
  unfold branchMin
  rw [dif_pos hs]
  exact (Classical.choose_spec (windowMinRoot hs)).1

lemma branchStar_unique {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10))
    (hN : Nperiod c s = 0) : c = branchStar s := by
  unfold branchStar
  rw [dif_pos hs]
  exact (windowStarRoot hs).unique ⟨hc, hN⟩ (Classical.choose_spec (windowStarRoot hs)).1

lemma branchMin_unique {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-133) 10) (ratio (-126) 10))
    (hN : Nperiod c s = 0) : c = branchMin s := by
  unfold branchMin
  rw [dif_pos hs]
  exact (windowMinRoot hs).unique ⟨hc, hN⟩ (Classical.choose_spec (windowMinRoot hs)).1

lemma branch_order {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    Abar s < branchStar s ∧ branchStar s < branchMin s ∧ branchMin s < c0Fun s := by
  obtain ⟨hsStar, _⟩ := branchStar_spec hs
  obtain ⟨hsMin, _⟩ := branchMin_spec hs
  have hc0br := c0Fun_mem_bracket hs
  have hAw := Abar_window_coarse hs
  norm_num [ratio] at hsStar hsMin hc0br ⊢
  refine ⟨by linarith [hAw.2, hsStar.1], by linarith [hsStar.2, hsMin.1], ?_⟩
  linarith [hsMin.2, hc0br.1]

end CD005Scalar
