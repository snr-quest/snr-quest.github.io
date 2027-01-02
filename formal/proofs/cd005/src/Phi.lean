import Branch
import ScalarWindow
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

def PhiDeriv (c s : ℝ) : ℝ := Nperiod c s / (2 * Is c s * Real.sqrt (Is c s))

lemma hasDerivAt_PhiOf (c s : ℝ) (hA : Abar s < c) (hc : c < -1)
    (hR : 1 < Rbar s) : HasDerivAt (fun z => PhiOf Is Js z s) (PhiDeriv c s) c := by
  have hIpos : 0 < Is c s := Is_pos hA hc
  have hI := hasDerivAt_Is' c s hA hc
  have hJ := hasDerivAt_Js' c s hA hc hR
  have hsqrt := hI.sqrt hIpos.ne'
  have hdiv := hJ.div hsqrt (Real.sqrt_pos.mpr hIpos).ne'
  unfold PhiDeriv Nperiod
  convert hdiv using 1
  · funext z
    rfl
  · have hsq : (Real.sqrt (Is c s)) ^ 2 = Is c s := Real.sq_sqrt hIpos.le
    rw [hsq]
    field_simp [hIpos.ne', (Real.sqrt_pos.mpr hIpos).ne']
    rw [hsq]

lemma branchStar_domain {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    ∀ c ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10),
      Abar s < c ∧ c < -1 ∧ 1 < Rbar s := by
  intro c hc
  have hAw := Abar_window_coarse hs
  have hR := Rbar_window_lower hs
  norm_num [ratio] at hc
  exact ⟨by linarith [hAw.2, hc.1], by linarith [hc.2], by linarith⟩

lemma branchMin_domain {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    ∀ c ∈ Set.Icc (ratio (-133) 10) (ratio (-126) 10),
      Abar s < c ∧ c < -1 ∧ 1 < Rbar s := by
  intro c hc
  have hAw := Abar_window_coarse hs
  have hR := Rbar_window_lower hs
  norm_num [ratio] at hc
  exact ⟨by linarith [hAw.2, hc.1], by linarith [hc.2], by linarith⟩

lemma branchStar_strictAnti {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    StrictAntiOn (fun c => Nperiod c s)
      (Set.Icc (ratio (-575) 10) (ratio (-566) 10)) := by
  have hdom := branchStar_domain hs
  have hcont : ContinuousOn (fun c => Nperiod c s)
      (Set.Icc (ratio (-575) 10) (ratio (-566) 10)) := by
    intro c hc
    obtain ⟨hA, hc1, hR⟩ := hdom c hc
    exact (hasDerivAt_Nperiod c s hA hc1 hR).continuousAt.continuousWithinAt
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hcont
  · intro c hc
    obtain ⟨hA, hc1, hR⟩ := hdom c (interior_subset hc)
    exact (hasDerivAt_Nperiod c s hA hc1 hR).hasDerivWithinAt
  · intro c hc
    exact windowStarDeriv_neg hs c (interior_subset hc)

lemma branchMin_strictMono {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    StrictMonoOn (fun c => Nperiod c s)
      (Set.Icc (ratio (-133) 10) (ratio (-126) 10)) := by
  have hdom := branchMin_domain hs
  have hcont : ContinuousOn (fun c => Nperiod c s)
      (Set.Icc (ratio (-133) 10) (ratio (-126) 10)) := by
    intro c hc
    obtain ⟨hA, hc1, hR⟩ := hdom c hc
    exact (hasDerivAt_Nperiod c s hA hc1 hR).continuousAt.continuousWithinAt
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont
  · intro c hc
    obtain ⟨hA, hc1, hR⟩ := hdom c (interior_subset hc)
    exact (hasDerivAt_Nperiod c s hA hc1 hR).hasDerivWithinAt
  · intro c hc
    exact windowMinDeriv_pos hs c (interior_subset hc)

lemma Nperiod_pos_of_lt_branchStar {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10))
    (hlt : c < branchStar s) : 0 < Nperiod c s := by
  have hroot := branchStar_spec hs
  have h := branchStar_strictAnti hs hc hroot.1 hlt
  dsimp only at h
  rwa [hroot.2] at h

lemma Nperiod_neg_of_branchStar_lt {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10))
    (hlt : branchStar s < c) : Nperiod c s < 0 := by
  have hroot := branchStar_spec hs
  have h := branchStar_strictAnti hs hroot.1 hc hlt
  dsimp only at h
  rwa [hroot.2] at h

lemma Nperiod_neg_of_lt_branchMin {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-133) 10) (ratio (-126) 10))
    (hlt : c < branchMin s) : Nperiod c s < 0 := by
  have hroot := branchMin_spec hs
  have h := branchMin_strictMono hs hc hroot.1 hlt
  dsimp only at h
  rwa [hroot.2] at h

lemma Nperiod_pos_of_branchMin_lt {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-133) 10) (ratio (-126) 10))
    (hlt : branchMin s < c) : 0 < Nperiod c s := by
  have hroot := branchMin_spec hs
  have h := branchMin_strictMono hs hroot.1 hc hlt
  dsimp only at h
  rwa [hroot.2] at h

end CD005Scalar
