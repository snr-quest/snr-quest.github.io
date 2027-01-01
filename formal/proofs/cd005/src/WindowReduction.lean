import ScalarIntervalFacts
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

/-- Uniform sign certificate for `Nperiod` outside the two small brackets where
`branchStar` and `branchMin` are isolated.  These are the exact three scalar
intervals left to the numerical interval engine. -/
def UniformNSigns : Prop :=
  ∀ s ∈ Icc sLo sHi,
    (∀ c : ℝ, Abar s < c → c ≤ ratio (-575) 10 → 0 < Nperiod c s) ∧
    (∀ c : ℝ, ratio (-566) 10 ≤ c → c ≤ ratio (-133) 10 → Nperiod c s < 0) ∧
    (∀ c : ℝ, ratio (-126) 10 ≤ c → c ≤ (-5 : ℝ) → 0 < Nperiod c s)

lemma NSigns_of_uniform {s : ℝ} (hs : s ∈ Icc sLo sHi) (hU : UniformNSigns) :
    (∀ c : ℝ, Abar s < c → c < branchStar s → 0 < Nperiod c s) ∧
    (∀ c : ℝ, branchStar s < c → c < branchMin s → Nperiod c s < 0) ∧
    (∀ c : ℝ, branchMin s < c → c < c0Fun s → 0 < Nperiod c s) := by
  obtain ⟨h1, h2, h3⟩ := hU s hs
  obtain ⟨hstarmem, hstarroot⟩ := branchStar_spec hs
  obtain ⟨hminmem, hminroot⟩ := branchMin_spec hs
  have hc0mem := c0Fun_mem_bracket hs
  have hc0lt : c0Fun s < -1 := (c0Fun_spec hs).2.1
  have hstar_lo : ratio (-575) 10 ≤ branchStar s := hstarmem.1
  have hstar_hi : branchStar s ≤ ratio (-566) 10 := hstarmem.2
  have hmin_lo : ratio (-133) 10 ≤ branchMin s := hminmem.1
  have hmin_hi : branchMin s ≤ ratio (-126) 10 := hminmem.2
  refine ⟨?_, ?_, ?_⟩
  · intro c hAc hcs
    by_cases hcle : c ≤ ratio (-575) 10
    · exact h1 c hAc hcle
    · have hcge : ratio (-575) 10 ≤ c := le_of_not_ge hcle
      have hcbr : c ∈ Icc (ratio (-575) 10) (ratio (-566) 10) :=
        ⟨hcge, le_trans hcs.le hstar_hi⟩
      exact Nperiod_pos_of_lt_branchStar hs hcbr hcs
  · intro c hsc hcm
    by_cases hcle : c ≤ ratio (-566) 10
    · have hcge : ratio (-575) 10 ≤ c := le_trans hstar_lo hsc.le
      have hcbr : c ∈ Icc (ratio (-575) 10) (ratio (-566) 10) := ⟨hcge, hcle⟩
      exact Nperiod_neg_of_branchStar_lt hs hcbr hsc
    · have hcge : ratio (-566) 10 ≤ c := le_of_not_ge hcle
      by_cases hcle2 : c ≤ ratio (-133) 10
      · exact h2 c hcge hcle2
      · have hcge2 : ratio (-133) 10 ≤ c := le_of_not_ge hcle2
        have hcbr : c ∈ Icc (ratio (-133) 10) (ratio (-126) 10) :=
          ⟨hcge2, le_trans hcm.le hmin_hi⟩
        exact Nperiod_neg_of_lt_branchMin hs hcbr hcm
  · intro c hmc hcc0
    by_cases hcle : c ≤ ratio (-126) 10
    · have hcge : ratio (-133) 10 ≤ c := le_trans hmin_lo hmc.le
      have hcbr : c ∈ Icc (ratio (-133) 10) (ratio (-126) 10) := ⟨hcge, hcle⟩
      exact Nperiod_pos_of_branchMin_lt hs hcbr hmc
    · have hcge : ratio (-126) 10 ≤ c := le_of_not_ge hcle
      have hm5 : ratio (-5) 1 = (-5 : ℝ) := by norm_num [ratio]
      have hcle5 : c ≤ (-5 : ℝ) := by
        have h := hc0mem.2
        rw [hm5] at h
        linarith [hcc0.le, h]
      exact h3 c hcge hcle5

lemma Phi_continuousOn_gt {s a b : ℝ} (hs : s ∈ Icc sLo sHi)
    (_hab : a < b) (hAa : Abar s < a) (hb1 : b < -1) :
    ContinuousOn (fun c : ℝ => PhiOf Is Js c s) (Icc a b) := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  intro c hc
  have hAc : Abar s < c := lt_of_lt_of_le hAa hc.1
  have hc1 : c < -1 := lt_of_le_of_lt hc.2 hb1
  exact (hasDerivAt_PhiOf c s hAc hc1 hR1).continuousAt.continuousWithinAt

lemma Phi_strictMono_Icc_of_sign {s a b : ℝ} (hs : s ∈ Icc sLo sHi)
    (hab : a < b) (hAa : Abar s < a) (hb1 : b < -1)
    (hsign : ∀ c : ℝ, a < c → c < b → 0 < Nperiod c s) :
    StrictMonoOn (fun c : ℝ => PhiOf Is Js c s) (Icc a b) := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  have hcont := Phi_continuousOn_gt hs hab hAa hb1
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => PhiDeriv x s) (convex_Icc a b) hcont ?_ ?_
  · intro x hx
    have hx' : x ∈ Ioo a b := by
      simpa [interior_Icc] using hx
    have hAx : Abar s < x := lt_trans hAa hx'.1
    have hx1 : x < -1 := lt_trans hx'.2 hb1
    exact (hasDerivAt_PhiOf x s hAx hx1 hR1).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Ioo a b := by
      simpa [interior_Icc] using hx
    have hAx : Abar s < x := lt_trans hAa hx'.1
    have hx1 : x < -1 := lt_trans hx'.2 hb1
    have hIpos : 0 < Is x s := Is_pos hAx hx1
    have hN : 0 < Nperiod x s := hsign x hx'.1 hx'.2
    have hsqrtpos : 0 < Real.sqrt (Is x s) := Real.sqrt_pos.mpr hIpos
    have hdenpos : 0 < 2 * Is x s * Real.sqrt (Is x s) := by positivity
    rw [PhiDeriv]
    exact div_pos hN hdenpos

lemma Phi_strictAnti_Icc_of_sign {s a b : ℝ} (hs : s ∈ Icc sLo sHi)
    (hab : a < b) (hAa : Abar s < a) (hb1 : b < -1)
    (hsign : ∀ c : ℝ, a < c → c < b → Nperiod c s < 0) :
    StrictAntiOn (fun c : ℝ => PhiOf Is Js c s) (Icc a b) := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  have hcont := Phi_continuousOn_gt hs hab hAa hb1
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x => PhiDeriv x s) (convex_Icc a b) hcont ?_ ?_
  · intro x hx
    have hx' : x ∈ Ioo a b := by
      simpa [interior_Icc] using hx
    have hAx : Abar s < x := lt_trans hAa hx'.1
    have hx1 : x < -1 := lt_trans hx'.2 hb1
    exact (hasDerivAt_PhiOf x s hAx hx1 hR1).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Ioo a b := by
      simpa [interior_Icc] using hx
    have hAx : Abar s < x := lt_trans hAa hx'.1
    have hx1 : x < -1 := lt_trans hx'.2 hb1
    have hIpos : 0 < Is x s := Is_pos hAx hx1
    have hN : Nperiod x s < 0 := hsign x hx'.1 hx'.2
    have hsqrtpos : 0 < Real.sqrt (Is x s) := Real.sqrt_pos.mpr hIpos
    have hdenpos : 0 < 2 * Is x s * Real.sqrt (Is x s) := by positivity
    rw [PhiDeriv]
    exact div_neg_of_neg_of_pos hN hdenpos

lemma Phi_continuousOn_Abar_star {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ContinuousOn (fun c : ℝ => PhiOf Is Js c s) (Icc (Abar s) (branchStar s)) := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  have hAstar : Abar s < branchStar s := (branch_order hs).1
  have hstarneg : branchStar s < -1 := by
    have hmem := (branchStar_spec hs).1
    have hub : ratio (-566) 10 = ((-566 : Int) : ℝ) / 10 := rfl
    rw [hub] at hmem
    norm_num at hmem
    linarith [hmem.2]
  intro c hc
  rcases eq_or_lt_of_le hc.1 with hcA | hcA
  · -- c = Abar s
    have hcont := continuousWithinAt_Phi_Abar hs
    have hmono : Icc (Abar s) (branchStar s) ⊆ Ici (Abar s) := fun x hx => hx.1
    have hcont' := ContinuousWithinAt.mono hcont hmono
    simpa [hcA] using hcont'
  · have hAc : Abar s < c := hcA
    have hc1 : c < -1 := lt_of_le_of_lt hc.2 hstarneg
    exact (hasDerivAt_PhiOf c s hAc hc1 hR1).continuousAt.continuousWithinAt

lemma branch_c0_lt_neg1 {s : ℝ} (hs : s ∈ Icc sLo sHi) : c0Fun s < -1 := (c0Fun_spec hs).2.1

lemma Phi_strictMono_Abar_star {s : ℝ} (hs : s ∈ Icc sLo sHi)
    (hsign : ∀ c : ℝ, Abar s < c → c < branchStar s → 0 < Nperiod c s) :
    StrictMonoOn (fun c : ℝ => PhiOf Is Js c s) (Icc (Abar s) (branchStar s)) := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  have hAstar : Abar s < branchStar s := (branch_order hs).1
  have hstarneg : branchStar s < -1 := by
    have hmem := (branchStar_spec hs).1
    have hub : ratio (-566) 10 = ((-566 : Int) : ℝ) / 10 := rfl
    rw [hub] at hmem
    norm_num at hmem
    linarith [hmem.2]
  have hcont := Phi_continuousOn_Abar_star hs
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => PhiDeriv x s) (convex_Icc _ _) hcont ?_ ?_
  · intro x hx
    have hx' : x ∈ Ioo (Abar s) (branchStar s) := by
      simpa [interior_Icc, hAstar] using hx
    have hx1 : x < -1 := lt_trans hx'.2 hstarneg
    exact (hasDerivAt_PhiOf x s hx'.1 hx1 hR1).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Ioo (Abar s) (branchStar s) := by
      simpa [interior_Icc, hAstar] using hx
    have hx1 : x < -1 := lt_trans hx'.2 hstarneg
    have hIpos : 0 < Is x s := Is_pos hx'.1 hx1
    have hN : 0 < Nperiod x s := hsign x hx'.1 hx'.2
    have hsqrtpos : 0 < Real.sqrt (Is x s) := Real.sqrt_pos.mpr hIpos
    have hdenpos : 0 < 2 * Is x s * Real.sqrt (Is x s) := by positivity
    rw [PhiDeriv]
    exact div_pos hN hdenpos

theorem obligationMonotonicity_of_uniformNSigns (hU : UniformNSigns) :
    ObligationMonotonicity branchStar branchMin c0Fun := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs a b ha hab hbc
    obtain ⟨hN1, _, _⟩ := NSigns_of_uniform hs hU
    have hAstar : Abar s < branchStar s := (branch_order hs).1
    have hmono := Phi_strictMono_Abar_star hs hN1
    exact hmono ⟨ha, le_trans hab.le hbc⟩ ⟨le_trans ha hab.le, hbc⟩ hab
  · intro s hs a b ha hab hbc
    obtain ⟨_, hN2, _⟩ := NSigns_of_uniform hs hU
    have hord := branch_order hs
    have hAstar : Abar s < branchStar s := hord.1
    have hstarmin : branchStar s < branchMin s := hord.2.1
    have hminmem := (branchMin_spec hs).1
    have hminneg : branchMin s < -1 := by
      have hub : ratio (-126) 10 = ((-126 : Int) : ℝ) / 10 := rfl
      have h := hminmem.2
      rw [hub] at h
      norm_num at h
      linarith
    have hAa : Abar s < a := lt_of_lt_of_le hAstar ha
    have hb1 : b < -1 := lt_of_le_of_lt hbc hminneg
    have hanti := Phi_strictAnti_Icc_of_sign hs hab hAa hb1
      (fun c hc1 hc2 => hN2 c (lt_of_le_of_lt ha hc1) (lt_of_lt_of_le hc2 hbc))
    exact hanti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  · intro s hs a b ha hab hbc
    obtain ⟨_, _, hN3⟩ := NSigns_of_uniform hs hU
    have hord := branch_order hs
    have hAstar : Abar s < branchStar s := hord.1
    have hstarmin : branchStar s < branchMin s := hord.2.1
    have hc0lt : c0Fun s < -1 := branch_c0_lt_neg1 hs
    have hAa : Abar s < a := lt_of_lt_of_le (lt_trans hAstar hstarmin) ha
    have hb1 : b < -1 := lt_of_le_of_lt hbc hc0lt
    have hmono := Phi_strictMono_Icc_of_sign hs hab hAa hb1
      (fun c hc1 hc2 => hN3 c (lt_of_le_of_lt ha hc1) (lt_of_lt_of_le hc2 hbc))
    exact hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

theorem obligationBranches_branchStar : ObligationBranches branchStar branchMin c0Fun :=
  fun _ hs => branch_order hs

lemma strictMax_branchStar_of_Hpos (hU : UniformNSigns) {s : ℝ} (hs : s ∈ Icc sLo sHi)
    (hH : 0 < HOf Is Js branchStar c0Fun s) :
    ∀ c ∈ Icc (Abar s) (c0Fun s), c ≠ branchStar s →
      PhiOf Is Js c s < PhiOf Is Js (branchStar s) s := by
  intro c hc hne
  have hord := branch_order hs
  obtain ⟨hup1, hdown, hup2⟩ := obligationMonotonicity_of_uniformNSigns hU
  rcases lt_trichotomy c (branchStar s) with hlt | heq | hgt
  · exact hup1 s hs c (branchStar s) hc.1 hlt le_rfl
  · exact absurd heq hne
  · by_cases hcm : c ≤ branchMin s
    · exact hdown s hs (branchStar s) c le_rfl hgt hcm
    · have hminlt : branchMin s < c := lt_of_not_ge hcm
      have hcle : c ≤ c0Fun s := hc.2
      have hle : PhiOf Is Js c s ≤ PhiOf Is Js (c0Fun s) s := by
        rcases lt_or_eq_of_le hcle with hclt | hceq
        · exact (hup2 s hs c (c0Fun s) hminlt.le hclt le_rfl).le
        · rw [hceq]
      have hlt2 : PhiOf Is Js (c0Fun s) s < PhiOf Is Js (branchStar s) s := by
        unfold HOf at hH
        linarith
      linarith

lemma strictMax_c0_of_Hneg (hU : UniformNSigns) {s : ℝ} (hs : s ∈ Icc sLo sHi)
    (hH : HOf Is Js branchStar c0Fun s < 0) :
    ∀ c ∈ Icc (Abar s) (c0Fun s), c ≠ c0Fun s →
      PhiOf Is Js c s < PhiOf Is Js (c0Fun s) s := by
  intro c hc hne
  obtain ⟨hup1, hdown, hup2⟩ := obligationMonotonicity_of_uniformNSigns hU
  have hlt2 : PhiOf Is Js (branchStar s) s < PhiOf Is Js (c0Fun s) s := by
    unfold HOf at hH
    linarith
  rcases lt_trichotomy c (branchStar s) with hlt | heq | hgt
  · have h1 := hup1 s hs c (branchStar s) hc.1 hlt le_rfl
    linarith
  · rw [heq]
    exact hlt2
  · by_cases hcm : c ≤ branchMin s
    · have h1 := hdown s hs (branchStar s) c le_rfl hgt hcm
      linarith
    · have hminlt : branchMin s < c := lt_of_not_ge hcm
      rcases lt_or_eq_of_le hc.2 with hclt | hceq
      · exact hup2 s hs c (c0Fun s) hminlt.le hclt le_rfl
      · exact absurd hceq hne

theorem concreteWindow_of_uniformNSigns_cross_ratio
    (hSign : UniformNSigns)
    (hcross : ObligationCrossing branchStar c0Fun)
    (hratio : ObligationRatio branchStar c0Fun) :
    ConcreteWindow := by
  refine ⟨branchStar, branchMin, c0Fun, ?_⟩
  rw [concreteWindow_components]
  exact ⟨obligationBranches_branchStar,
    obligationMonotonicity_of_uniformNSigns hSign,
    hcross, hratio, obligationContinuity_branchStar⟩

end CD005Scalar
