import WindowReduction
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

lemma continuousOn_Js_branchStar : ContinuousOn (fun s => Js (branchStar s) s) (Icc sLo sHi) := by
  have hdom : ∀ c ∈ Icc (ratio (-575) 10) (ratio (-566) 10),
      ∀ s ∈ Icc sLo sHi, Abar s < c ∧ c < -1 := by
    intro c hc s hs
    obtain ⟨h1, h2, _⟩ := branchStar_domain hs c hc
    exact ⟨h1, h2⟩
  have hjoint := continuousOn_Js_joint hdom
  have hmap : ContinuousOn (fun s : ℝ => (branchStar s, s)) (Icc sLo sHi) :=
    continuousOn_branchStar.prodMk continuousOn_id
  have hmaps : Set.MapsTo (fun s : ℝ => (branchStar s, s)) (Icc sLo sHi)
      (Icc (ratio (-575) 10) (ratio (-566) 10) ×ˢ Icc sLo sHi) := by
    intro s hs
    exact ⟨(branchStar_spec hs).1, hs⟩
  have h := ContinuousOn.comp hjoint hmap hmaps
  exact h

lemma continuousOn_Phi_branchStar :
    ContinuousOn (fun s => PhiOf Is Js (branchStar s) s) (Icc sLo sHi) := by
  have hI := continuousOn_Is_branchStar
  have hJ := continuousOn_Js_branchStar
  have hIpos : ∀ s ∈ Icc sLo sHi, 0 < Is (branchStar s) s := by
    intro s hs
    have hop := window_mem_open hs
    have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
    have hmem := (branchStar_spec hs).1
    have hub : ratio (-575) 10 = ((-575 : Int) : ℝ) / 10 := rfl
    have h := hmem.1
    rw [hub] at h
    norm_num at h
    have hAstar : Abar s < branchStar s := (branch_order hs).1
    have hstar1 : branchStar s < -1 := by
      have hm := (branchStar_spec hs).1
      have hub2 : ratio (-566) 10 = ((-566 : Int) : ℝ) / 10 := rfl
      rw [hub2] at hm
      norm_num at hm
      linarith [hm.2]
    exact Is_pos hAstar hstar1
  unfold PhiOf
  exact hJ.div hI.sqrt (fun s hs => (Real.sqrt_pos.mpr (hIpos s hs)).ne')

lemma continuousOn_HOf :
    ContinuousOn (fun s => HOf Is Js branchStar c0Fun s) (Icc sLo sHi) := by
  have h1 := continuousOn_Phi_branchStar
  have h2 : ContinuousOn (fun s => PhiOf Is Js (c0Fun s) s) (Icc sLo sHi) := by
    have hI := continuousOn_I_c0Fun
    have hJ := continuousOn_J_c0Fun
    have hIpos : ∀ s ∈ Icc sLo sHi, 0 < Is (c0Fun s) s := by
      intro s hs
      have hc0 := (c0Fun_spec hs).1
      have hc1 := (c0Fun_spec hs).2.1
      exact Is_pos hc0 hc1
    unfold PhiOf
    exact hJ.div hI.sqrt (fun s hs => (Real.sqrt_pos.mpr (hIpos s hs)).ne')
  unfold HOf
  exact h1.sub h2

lemma exists_HOf_zero_of_sign_change {sA sB : ℝ}
    (hAs : sA ∈ Icc sLo sHi) (hBs : sB ∈ Icc sLo sHi) (hAB : sA ≤ sB)
    (hpos : 0 < HOf Is Js branchStar c0Fun sA)
    (hneg : HOf Is Js branchStar c0Fun sB < 0) :
    ∃ s0 ∈ Icc sA sB, HOf Is Js branchStar c0Fun s0 = 0 := by
  have hcont : ContinuousOn (fun s => HOf Is Js branchStar c0Fun s) (Icc sA sB) :=
    continuousOn_HOf.mono (fun x hx => ⟨le_trans hAs.1 hx.1, le_trans hx.2 hBs.2⟩)
  have hmem : (0 : ℝ) ∈ Icc (HOf Is Js branchStar c0Fun sB) (HOf Is Js branchStar c0Fun sA) :=
    ⟨hneg.le, hpos.le⟩
  obtain ⟨s0, hs0, hzero⟩ := intermediate_value_Icc' hAB hcont hmem
  exact ⟨s0, hs0, hzero⟩

end CD005Scalar
