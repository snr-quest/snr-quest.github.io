import ContinuityExtra
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

lemma continuousOn_unique_root_strictAnti
    {f : ℝ → ℝ → ℝ} {a b : ℝ} {g : ℝ → ℝ}
    (_hab : a < b)
    (hanti : ∀ s ∈ Icc sLo sHi, StrictAntiOn (fun c => f c s) (Icc a b))
    (hcont_s : ∀ c ∈ Icc a b, ContinuousOn (fun s => f c s) (Icc sLo sHi))
    (hgmem : ∀ s ∈ Icc sLo sHi, g s ∈ Icc a b)
    (hgroot : ∀ s ∈ Icc sLo sHi, f (g s) s = 0)
    (hgint : ∀ s ∈ Icc sLo sHi, a < g s ∧ g s < b) :
    ContinuousOn g (Icc sLo sHi) := by
  intro s0 hs0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set g0 := g s0 with hg0def
  have hg0 := hgint s0 hs0
  set e : ℝ := min ε (min ((g0 - a) / 2) ((b - g0) / 2)) with hedef
  have he_le_eps : e ≤ ε := min_le_left _ _
  have he_pos : 0 < e := by
    rw [hedef]
    exact lt_min hε (lt_min (by linarith [hg0.1]) (by linarith [hg0.2]))
  have he_le_left : e ≤ (g0 - a) / 2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have he_le_right : e ≤ (b - g0) / 2 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  set cm : ℝ := g0 - e with hcmdef
  set cp : ℝ := g0 + e with hcpdef
  have hcm_mem : cm ∈ Icc a b := by
    rw [hcmdef]
    constructor <;> linarith
  have hcp_mem : cp ∈ Icc a b := by
    rw [hcpdef]
    constructor <;> linarith
  have hcm_lt : cm < g0 := by rw [hcmdef]; linarith
  have hg0_lt_cp : g0 < cp := by rw [hcpdef]; linarith
  have hg0mem : g0 ∈ Icc a b := hgmem s0 hs0
  have hLpos : 0 < f cm s0 := by
    have h : f (g s0) s0 < f cm s0 := (hanti s0 hs0) hcm_mem hg0mem hcm_lt
    rw [hgroot s0 hs0] at h
    exact h
  have hRneg : f cp s0 < 0 := by
    have h : f cp s0 < f (g s0) s0 := (hanti s0 hs0) hg0mem hcp_mem hg0_lt_cp
    rw [hgroot s0 hs0] at h
    exact h
  have hLt := (hcont_s cm hcm_mem).continuousWithinAt (x := s0) hs0
  have hRt := (hcont_s cp hcp_mem).continuousWithinAt (x := s0) hs0
  have hevL : ∀ᶠ s in 𝓝[Icc sLo sHi] s0, 0 < f cm s :=
    hLt.eventually (Ioi_mem_nhds hLpos)
  have hevR : ∀ᶠ s in 𝓝[Icc sLo sHi] s0, f cp s < 0 :=
    hRt.eventually (Iio_mem_nhds hRneg)
  rw [eventually_nhdsWithin_iff] at hevL hevR
  rw [Metric.eventually_nhds_iff] at hevL hevR
  obtain ⟨δL, hδL, hLprop⟩ := hevL
  obtain ⟨δR, hδR, hRprop⟩ := hevR
  refine ⟨min δL δR, lt_min hδL hδR, ?_⟩
  intro s hs hdist
  have hdistL : dist s s0 < δL := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdistR : dist s s0 < δR := lt_of_lt_of_le hdist (min_le_right _ _)
  have hLs : 0 < f cm s := hLprop hdistL hs
  have hRs : f cp s < 0 := hRprop hdistR hs
  have hgsmem : g s ∈ Icc a b := hgmem s hs
  have hgsroot : f (g s) s = 0 := hgroot s hs
  have hcm_lt_gs : cm < g s := by
    by_contra hnot
    have hle : g s ≤ cm := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hcontr : f cm s < f (g s) s := (hanti s hs) hgsmem hcm_mem hlt
      rw [hgsroot] at hcontr
      linarith
    · rw [← heq] at hLs
      rw [hgsroot] at hLs
      exact lt_irrefl 0 hLs
  have hgs_lt_cp : g s < cp := by
    by_contra hnot
    have hle : cp ≤ g s := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hcontr : f (g s) s < f cp s := (hanti s hs) hcp_mem hgsmem hlt
      rw [hgsroot] at hcontr
      linarith
    · rw [heq] at hRs
      rw [hgsroot] at hRs
      linarith
  rw [Real.dist_eq]
  have habs : |g s - g0| < e := by
    rw [abs_lt]
    constructor <;> linarith
  exact lt_of_lt_of_le habs he_le_eps

lemma continuousOn_unique_root_strictMono
    {f : ℝ → ℝ → ℝ} {a b : ℝ} {g : ℝ → ℝ}
    (_hab : a < b)
    (hmono : ∀ s ∈ Icc sLo sHi, StrictMonoOn (fun c => f c s) (Icc a b))
    (hcont_s : ∀ c ∈ Icc a b, ContinuousOn (fun s => f c s) (Icc sLo sHi))
    (hgmem : ∀ s ∈ Icc sLo sHi, g s ∈ Icc a b)
    (hgroot : ∀ s ∈ Icc sLo sHi, f (g s) s = 0)
    (hgint : ∀ s ∈ Icc sLo sHi, a < g s ∧ g s < b) :
    ContinuousOn g (Icc sLo sHi) := by
  intro s0 hs0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set g0 := g s0 with hg0def
  have hg0 := hgint s0 hs0
  set e : ℝ := min ε (min ((g0 - a) / 2) ((b - g0) / 2)) with hedef
  have he_le_eps : e ≤ ε := min_le_left _ _
  have he_pos : 0 < e := by
    rw [hedef]
    exact lt_min hε (lt_min (by linarith [hg0.1]) (by linarith [hg0.2]))
  have he_le_left : e ≤ (g0 - a) / 2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have he_le_right : e ≤ (b - g0) / 2 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  set cm : ℝ := g0 - e with hcmdef
  set cp : ℝ := g0 + e with hcpdef
  have hcm_mem : cm ∈ Icc a b := by
    rw [hcmdef]
    constructor <;> linarith
  have hcp_mem : cp ∈ Icc a b := by
    rw [hcpdef]
    constructor <;> linarith
  have hcm_lt : cm < g0 := by rw [hcmdef]; linarith
  have hg0_lt_cp : g0 < cp := by rw [hcpdef]; linarith
  have hg0mem : g0 ∈ Icc a b := hgmem s0 hs0
  have hLneg : f cm s0 < 0 := by
    have h : f cm s0 < f (g s0) s0 := (hmono s0 hs0) hcm_mem hg0mem hcm_lt
    rw [hgroot s0 hs0] at h
    exact h
  have hRpos : 0 < f cp s0 := by
    have h : f (g s0) s0 < f cp s0 := (hmono s0 hs0) hg0mem hcp_mem hg0_lt_cp
    rw [hgroot s0 hs0] at h
    exact h
  have hLt := (hcont_s cm hcm_mem).continuousWithinAt (x := s0) hs0
  have hRt := (hcont_s cp hcp_mem).continuousWithinAt (x := s0) hs0
  have hevL : ∀ᶠ s in 𝓝[Icc sLo sHi] s0, f cm s < 0 :=
    hLt.eventually (Iio_mem_nhds hLneg)
  have hevR : ∀ᶠ s in 𝓝[Icc sLo sHi] s0, 0 < f cp s :=
    hRt.eventually (Ioi_mem_nhds hRpos)
  rw [eventually_nhdsWithin_iff] at hevL hevR
  rw [Metric.eventually_nhds_iff] at hevL hevR
  obtain ⟨δL, hδL, hLprop⟩ := hevL
  obtain ⟨δR, hδR, hRprop⟩ := hevR
  refine ⟨min δL δR, lt_min hδL hδR, ?_⟩
  intro s hs hdist
  have hdistL : dist s s0 < δL := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdistR : dist s s0 < δR := lt_of_lt_of_le hdist (min_le_right _ _)
  have hLs : f cm s < 0 := hLprop hdistL hs
  have hRs : 0 < f cp s := hRprop hdistR hs
  have hgsmem : g s ∈ Icc a b := hgmem s hs
  have hgsroot : f (g s) s = 0 := hgroot s hs
  have hcm_lt_gs : cm < g s := by
    by_contra hnot
    have hle : g s ≤ cm := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hcontr : f (g s) s < f cm s := (hmono s hs) hgsmem hcm_mem hlt
      rw [hgsroot] at hcontr
      linarith
    · rw [← heq] at hLs
      rw [hgsroot] at hLs
      linarith
  have hgs_lt_cp : g s < cp := by
    by_contra hnot
    have hle : cp ≤ g s := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hcontr : f cp s < f (g s) s := (hmono s hs) hcp_mem hgsmem hlt
      rw [hgsroot] at hcontr
      linarith
    · rw [heq] at hRs
      rw [hgsroot] at hRs
      linarith
  rw [Real.dist_eq]
  have habs : |g s - g0| < e := by
    rw [abs_lt]
    constructor <;> linarith
  exact lt_of_lt_of_le habs he_le_eps

lemma branchStar_mem_interior {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ratio (-575) 10 < branchStar s ∧ branchStar s < ratio (-566) 10 := by
  obtain ⟨hspec, _⟩ := branchStar_spec hs
  refine ⟨?_, ?_⟩
  · by_contra h
    have hle : branchStar s ≤ ratio (-575) 10 := le_of_not_gt h
    have heq : branchStar s = ratio (-575) 10 := le_antisymm hle hspec.1
    have hpos := windowStarLeft_pos hs
    rw [← heq] at hpos
    have hzero := branchStar_spec hs |>.2
    rw [heq] at hzero
    linarith
  · by_contra h
    have hle : ratio (-566) 10 ≤ branchStar s := le_of_not_gt h
    have heq : branchStar s = ratio (-566) 10 := le_antisymm hspec.2 hle
    have hneg := windowStarRight_neg hs
    have hzero := branchStar_spec hs |>.2
    rw [heq] at hzero
    linarith

lemma branchMin_mem_interior {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ratio (-133) 10 < branchMin s ∧ branchMin s < ratio (-126) 10 := by
  obtain ⟨hspec, _⟩ := branchMin_spec hs
  refine ⟨?_, ?_⟩
  · by_contra h
    have hle : branchMin s ≤ ratio (-133) 10 := le_of_not_gt h
    have heq : branchMin s = ratio (-133) 10 := le_antisymm hle hspec.1
    have hneg := windowMinLeft_neg hs
    have hzero := branchMin_spec hs |>.2
    rw [heq] at hzero
    linarith
  · by_contra h
    have hle : ratio (-126) 10 ≤ branchMin s := le_of_not_gt h
    have heq : branchMin s = ratio (-126) 10 := le_antisymm hspec.2 hle
    have hpos := windowMinRight_pos hs
    have hzero := branchMin_spec hs |>.2
    rw [heq] at hzero
    linarith

lemma continuousOn_Nperiod_in_s_of_bracket {c : ℝ}
    (hc1 : ratio (-575) 10 ≤ c) (hc2 : c ≤ ratio (-126) 10) :
    ContinuousOn (fun s => Nperiod c s) (Icc sLo sHi) := by
  have hc_low : ((-115 : ℝ) / 2) ≤ c := by
    have h : ratio (-575) 10 = ((-575 : Int) : ℝ) / 10 := rfl
    rw [h] at hc1
    norm_num at hc1 ⊢
    exact hc1
  have hc_high : c ≤ ((-63 : ℝ) / 5) := by
    have h : ratio (-126) 10 = ((-126 : Int) : ℝ) / 10 := rfl
    rw [h] at hc2
    norm_num at hc2 ⊢
    exact hc2
  apply continuousOn_Nperiod_in_s c
  · intro s hs
    have hAw := Abar_window_coarse hs
    linarith [hAw.2]
  · linarith
  · intro s hs
    have hAw := Abar_window_coarse hs
    linarith [hAw.2]

lemma continuousOn_branchStar : ContinuousOn branchStar (Icc sLo sHi) := by
  refine continuousOn_unique_root_strictAnti (f := fun c s => Nperiod c s)
    (a := ratio (-575) 10) (b := ratio (-566) 10) (g := branchStar) ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [ratio]
  · intro s hs; exact branchStar_strictAnti hs
  · intro c hc
    apply continuousOn_Nperiod_in_s_of_bracket
    · exact hc.1
    · have hle : ratio (-566) 10 ≤ ratio (-126) 10 := by norm_num [ratio]
      exact le_trans hc.2 hle
  · intro s hs; exact (branchStar_spec hs).1
  · intro s hs; exact (branchStar_spec hs).2
  · intro s hs; exact branchStar_mem_interior hs

lemma continuousOn_branchMin : ContinuousOn branchMin (Icc sLo sHi) := by
  refine continuousOn_unique_root_strictMono (f := fun c s => Nperiod c s)
    (a := ratio (-133) 10) (b := ratio (-126) 10) (g := branchMin) ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [ratio]
  · intro s hs; exact branchMin_strictMono hs
  · intro c hc
    apply continuousOn_Nperiod_in_s_of_bracket
    · have hle : ratio (-575) 10 ≤ ratio (-133) 10 := by norm_num [ratio]
      exact le_trans hle hc.1
    · exact hc.2
  · intro s hs; exact (branchMin_spec hs).1
  · intro s hs; exact (branchMin_spec hs).2
  · intro s hs; exact branchMin_mem_interior hs

lemma continuousOn_Is_branchStar : ContinuousOn (fun s => Is (branchStar s) s) (Icc sLo sHi) := by
  have hdom : ∀ c ∈ Icc (ratio (-575) 10) (ratio (-566) 10),
      ∀ s ∈ Icc sLo sHi, Abar s < c ∧ c < -1 := by
    intro c hc s hs
    obtain ⟨h1, h2, _⟩ := branchStar_domain hs c hc
    exact ⟨h1, h2⟩
  have hjoint := continuousOn_Is_joint hdom
  have hmap : ContinuousOn (fun s : ℝ => (branchStar s, s)) (Icc sLo sHi) :=
    continuousOn_branchStar.prodMk continuousOn_id
  have hmaps : Set.MapsTo (fun s : ℝ => (branchStar s, s)) (Icc sLo sHi)
      (Icc (ratio (-575) 10) (ratio (-566) 10) ×ˢ Icc sLo sHi) := by
    intro s hs
    exact ⟨(branchStar_spec hs).1, hs⟩
  have h := ContinuousOn.comp hjoint hmap hmaps
  exact h

theorem obligationContinuity_branchStar : ObligationContinuity branchStar c0Fun :=
  ⟨continuousOn_Is_branchStar, continuousOn_I_c0Fun⟩

end CD005Scalar
