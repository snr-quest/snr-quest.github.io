import UpperBranch
import WindowContinuity2
import WindowBounds
import UpperLogBound
set_option linter.all false

noncomputable section

namespace CD005Upper

open CD005Condenser CD005Envelope CD005Scalar CD005NearUniformity
open LCD005_SamplingPhaseTransition
open Real Filter MeasureTheory
open scoped Topology

/-! ### Alignment of the m3 envelope endpoints with the m2 scalar window -/

lemma sLo_window_eq : CD005Scalar.sLo = CD005Envelope.sLo := rfl
lemma sHi_window_eq : CD005Scalar.sHi = CD005Envelope.sHi := rfl

lemma Abar_eq_A (s : ℝ) : CD005Scalar.Abar s = CD005Envelope.A s := by
  unfold CD005Scalar.Abar CD005Envelope.A CD005Envelope.zOfX CD005Envelope.xMid
    CD005Envelope.zScale
  ring

lemma Rbar_eq_R (s : ℝ) : CD005Scalar.Rbar s = CD005Envelope.R s := by
  unfold CD005Scalar.Rbar CD005Envelope.R CD005Envelope.zOfX CD005Envelope.xMid
    CD005Envelope.zScale
  rfl

lemma Is_eq_Iint (c s : ℝ) :
    CD005Scalar.Is c s = CD005Condenser.Iint (CD005Scalar.Abar s) c := by
  unfold CD005Scalar.Is CD005Condenser.Iint
  simp only [pow_two]

lemma Js_eq_Jint (c s : ℝ) :
    CD005Scalar.Js c s = CD005Condenser.Jint (CD005Scalar.Abar s) (CD005Scalar.Rbar s) c := by
  unfold CD005Scalar.Js CD005Condenser.Jint
  simp only [pow_two]

lemma window_mem {s : ℝ}
    (hs : s ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi) :
    s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi := by
  simpa only [sLo_window_eq, sHi_window_eq] using hs

lemma Iint_branchStar_eq (s : ℝ) :
    CD005Condenser.Iint (CD005Envelope.A s) (CD005Scalar.branchStar s) =
      CD005Scalar.Is (CD005Scalar.branchStar s) s := by
  rw [← Abar_eq_A s]
  exact (Is_eq_Iint (CD005Scalar.branchStar s) s).symm

lemma Jint_branchStar_eq (s : ℝ) :
    CD005Condenser.Jint (CD005Envelope.A s) (CD005Envelope.R s)
        (CD005Scalar.branchStar s) =
      CD005Scalar.Js (CD005Scalar.branchStar s) s := by
  rw [← Abar_eq_A s, ← Rbar_eq_R s]
  exact (Js_eq_Jint (CD005Scalar.branchStar s) s).symm

lemma Iint_c0Fun_eq (s : ℝ) :
    CD005Condenser.Iint (CD005Envelope.A s) (CD005Scalar.c0Fun s) =
      CD005Scalar.Is (CD005Scalar.c0Fun s) s := by
  rw [← Abar_eq_A s]
  exact (Is_eq_Iint (CD005Scalar.c0Fun s) s).symm

lemma Jint_c0Fun_eq (s : ℝ) :
    CD005Condenser.Jint (CD005Envelope.A s) (CD005Envelope.R s) (CD005Scalar.c0Fun s) =
      CD005Scalar.Js (CD005Scalar.c0Fun s) s := by
  rw [← Abar_eq_A s, ← Rbar_eq_R s]
  exact (Js_eq_Jint (CD005Scalar.c0Fun s) s).symm

/-! ### Pointwise window facts for `branchStar` -/

lemma branchStar_lt_neg_one {s : ℝ}
    (hs : s ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi) :
    CD005Scalar.branchStar s < -1 := by
  have hs' := window_mem hs
  have hmem := (CD005Scalar.branchStar_spec hs').1
  have h2 : CD005Scalar.ratio (-566) 10 = ((-566 : Int) : ℝ) / 10 := rfl
  rw [h2] at hmem
  norm_num at hmem
  linarith [hmem.2]

lemma branchStar_J_le_I {s : ℝ}
    (hs : s ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi) :
    CD005Scalar.Js (CD005Scalar.branchStar s) s ≤
      CD005Scalar.Is (CD005Scalar.branchStar s) s := by
  have hs' := window_mem hs
  have hord := CD005Scalar.branch_order hs'
  have hlt : CD005Scalar.branchStar s < CD005Scalar.c0Fun s :=
    lt_trans hord.2.1 hord.2.2
  have hmem1 : CD005Scalar.branchStar s ∈
      Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s) :=
    ⟨hord.1.le, hlt.le⟩
  have hmem0 : CD005Scalar.c0Fun s ∈
      Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s) :=
    ⟨(lt_trans hord.1 hlt).le, le_rfl⟩
  have hanti := CD005Scalar.Pval_strictAnti_Icc_Abar_c0 hs' hmem1 hmem0 hlt
  have hP0 : CD005Scalar.Is (CD005Scalar.c0Fun s) s -
      CD005Scalar.Js (CD005Scalar.c0Fun s) s = 0 :=
    (CD005Scalar.c0Fun_spec hs').2.2
  unfold CD005Scalar.Pval at hanti
  dsimp only at hanti
  rw [hP0] at hanti
  linarith

lemma branchStar_I_pos {s : ℝ}
    (hs : s ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi) :
    0 < CD005Condenser.Iint (CD005Envelope.A s) (CD005Scalar.branchStar s) := by
  have hs' := window_mem hs
  have hpos : 0 < CD005Scalar.Is (CD005Scalar.branchStar s) s :=
    CD005Scalar.Is_pos (CD005Scalar.branch_order hs').1 (branchStar_lt_neg_one hs)
  rwa [← Iint_branchStar_eq s] at hpos

/-! ### Pointwise window facts for `c0Fun` -/

lemma c0Fun_lt_neg_one {s : ℝ}
    (hs : s ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi) :
    CD005Scalar.c0Fun s < -1 :=
  (CD005Scalar.c0Fun_spec (window_mem hs)).2.1

lemma c0Fun_J_le_I {s : ℝ}
    (hs : s ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi) :
    CD005Scalar.Js (CD005Scalar.c0Fun s) s ≤
      CD005Scalar.Is (CD005Scalar.c0Fun s) s := by
  have hs' := window_mem hs
  have h := CD005Scalar.Is_c0Fun_eq_Js hs'
  linarith

lemma c0Fun_I_pos {s : ℝ}
    (hs : s ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi) :
    0 < CD005Condenser.Iint (CD005Envelope.A s) (CD005Scalar.c0Fun s) := by
  have hs' := window_mem hs
  have hspec := CD005Scalar.c0Fun_spec hs'
  have hpos : 0 < CD005Scalar.Is (CD005Scalar.c0Fun s) s :=
    CD005Scalar.Is_pos hspec.1 hspec.2.1
  rwa [← Iint_c0Fun_eq s] at hpos

/-! ### Continuity of the transported period paths -/

lemma continuousOn_Iint_branchStar :
    ContinuousOn (fun s => CD005Condenser.Iint (CD005Envelope.A s)
      (CD005Scalar.branchStar s))
      (Set.Icc CD005Envelope.sLo CD005Envelope.sHi) := by
  have h : ContinuousOn (fun s => CD005Scalar.Is (CD005Scalar.branchStar s) s)
      (Set.Icc CD005Envelope.sLo CD005Envelope.sHi) := by
    simpa only [sLo_window_eq, sHi_window_eq] using
      CD005Scalar.continuousOn_Is_branchStar
  refine ContinuousOn.congr h ?_
  intro s _
  exact Iint_branchStar_eq s

lemma continuousOn_Jint_branchStar :
    ContinuousOn (fun s => CD005Condenser.Jint (CD005Envelope.A s)
      (CD005Envelope.R s) (CD005Scalar.branchStar s))
      (Set.Icc CD005Envelope.sLo CD005Envelope.sHi) := by
  have h : ContinuousOn (fun s => CD005Scalar.Js (CD005Scalar.branchStar s) s)
      (Set.Icc CD005Envelope.sLo CD005Envelope.sHi) := by
    simpa only [sLo_window_eq, sHi_window_eq] using
      CD005Scalar.continuousOn_Js_branchStar
  refine ContinuousOn.congr h ?_
  intro s _
  exact Jint_branchStar_eq s

lemma continuousOn_Iint_c0Fun :
    ContinuousOn (fun s => CD005Condenser.Iint (CD005Envelope.A s)
      (CD005Scalar.c0Fun s))
      (Set.Icc CD005Envelope.sLo CD005Envelope.sHi) := by
  have h : ContinuousOn (fun s => CD005Scalar.Is (CD005Scalar.c0Fun s) s)
      (Set.Icc CD005Envelope.sLo CD005Envelope.sHi) := by
    simpa only [sLo_window_eq, sHi_window_eq] using
      CD005Scalar.continuousOn_I_c0Fun
  refine ContinuousOn.congr h ?_
  intro s _
  exact Iint_c0Fun_eq s

lemma continuousOn_Jint_c0Fun :
    ContinuousOn (fun s => CD005Condenser.Jint (CD005Envelope.A s)
      (CD005Envelope.R s) (CD005Scalar.c0Fun s))
      (Set.Icc CD005Envelope.sLo CD005Envelope.sHi) := by
  have h : ContinuousOn (fun s => CD005Scalar.Js (CD005Scalar.c0Fun s) s)
      (Set.Icc CD005Envelope.sLo CD005Envelope.sHi) := by
    simpa only [sLo_window_eq, sHi_window_eq] using
      CD005Scalar.continuousOn_J_c0Fun
  refine ContinuousOn.congr h ?_
  intro s _
  exact Jint_c0Fun_eq s

/-! ### Instantiation of `branchPeakCompetitor_of_continuous` at the two concrete branches -/

theorem branchPeakCompetitor_branchStar {t : RT5.Candidate}
    (hs0lo : CD005Envelope.sLo < t.s₀) (hs0hi : t.s₀ < CD005Envelope.sHi) :
    BranchPeakCompetitor t true
      (CD005Condenser.Iint (CD005Envelope.A t.s₀) (CD005Scalar.branchStar t.s₀))
      (CD005Condenser.Jint (CD005Envelope.A t.s₀) (CD005Envelope.R t.s₀)
        (CD005Scalar.branchStar t.s₀)) := by
  refine branchPeakCompetitor_of_continuous (left := true) (c := CD005Scalar.branchStar)
    (I0 := CD005Condenser.Iint (CD005Envelope.A t.s₀) (CD005Scalar.branchStar t.s₀))
    (J0 := CD005Condenser.Jint (CD005Envelope.A t.s₀) (CD005Envelope.R t.s₀)
      (CD005Scalar.branchStar t.s₀)) hs0lo hs0hi ?_ ?_ ?_ rfl rfl ?_ ?_
  · intro s hs
    have hs' := window_mem hs
    have hord := CD005Scalar.branch_order hs'
    refine ⟨?_, branchStar_lt_neg_one hs, ?_, ?_⟩
    · have h := hord.1
      rwa [Abar_eq_A s] at h
    · have h := CD005Scalar.Rbar_window_lower hs'
      rw [Rbar_eq_R s] at h
      linarith
    · rw [Jint_branchStar_eq s, Iint_branchStar_eq s]
      exact branchStar_J_le_I hs
  · exact continuousOn_Iint_branchStar
  · exact continuousOn_Jint_branchStar
  · have hs0mem : t.s₀ ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi :=
      ⟨hs0lo.le, hs0hi.le⟩
    exact branchStar_I_pos hs0mem
  · have hs0mem : t.s₀ ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi :=
      ⟨hs0lo.le, hs0hi.le⟩
    have hs0' := window_mem hs0mem
    have hord := CD005Scalar.branch_order hs0'
    have hlt1 : CD005Scalar.branchStar t.s₀ < -1 := branchStar_lt_neg_one hs0mem
    have hR2 := CD005Scalar.Rbar_window_lower hs0'
    have hR5 := CD005Scalar.Rbar_window_coarse hs0'
    have hA : CD005Envelope.A t.s₀ < CD005Scalar.branchStar t.s₀ := by
      have h := hord.1
      rwa [Abar_eq_A t.s₀] at h
    have hR1 : (1 : ℝ) < CD005Envelope.R t.s₀ := by
      rw [← Rbar_eq_R t.s₀]; linarith
    have hRle : CD005Envelope.R t.s₀ ≤ (5 : ℝ) / 2 := by
      rw [← Rbar_eq_R t.s₀]; exact hR5.le
    exact Jint_lt_log_six hA hlt1 hR1 hRle

theorem branchPeakCompetitor_c0Fun {t : RT5.Candidate}
    (hs0lo : CD005Envelope.sLo < t.s₀) (hs0hi : t.s₀ < CD005Envelope.sHi) :
    BranchPeakCompetitor t false
      (CD005Condenser.Iint (CD005Envelope.A t.s₀) (CD005Scalar.c0Fun t.s₀))
      (CD005Condenser.Jint (CD005Envelope.A t.s₀) (CD005Envelope.R t.s₀)
        (CD005Scalar.c0Fun t.s₀)) := by
  refine branchPeakCompetitor_of_continuous (left := false) (c := CD005Scalar.c0Fun)
    (I0 := CD005Condenser.Iint (CD005Envelope.A t.s₀) (CD005Scalar.c0Fun t.s₀))
    (J0 := CD005Condenser.Jint (CD005Envelope.A t.s₀) (CD005Envelope.R t.s₀)
      (CD005Scalar.c0Fun t.s₀)) hs0lo hs0hi ?_ ?_ ?_ rfl rfl ?_ ?_
  · intro s hs
    have hs' := window_mem hs
    have hspec := CD005Scalar.c0Fun_spec hs'
    refine ⟨?_, c0Fun_lt_neg_one hs, ?_, ?_⟩
    · have h := hspec.1
      rwa [Abar_eq_A s] at h
    · have h := CD005Scalar.Rbar_window_lower hs'
      rw [Rbar_eq_R s] at h
      linarith
    · rw [Jint_c0Fun_eq s, Iint_c0Fun_eq s]
      exact c0Fun_J_le_I hs
  · exact continuousOn_Iint_c0Fun
  · exact continuousOn_Jint_c0Fun
  · have hs0mem : t.s₀ ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi :=
      ⟨hs0lo.le, hs0hi.le⟩
    exact c0Fun_I_pos hs0mem
  · have hs0mem : t.s₀ ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi :=
      ⟨hs0lo.le, hs0hi.le⟩
    have hs0' := window_mem hs0mem
    have hspec := CD005Scalar.c0Fun_spec hs0'
    have hlt1 : CD005Scalar.c0Fun t.s₀ < -1 := hspec.2.1
    have hR2 := CD005Scalar.Rbar_window_lower hs0'
    have hR5 := CD005Scalar.Rbar_window_coarse hs0'
    have hA : CD005Envelope.A t.s₀ < CD005Scalar.c0Fun t.s₀ := by
      have h := hspec.1
      rwa [Abar_eq_A t.s₀] at h
    have hR1 : (1 : ℝ) < CD005Envelope.R t.s₀ := by
      rw [← Rbar_eq_R t.s₀]; linarith
    have hRle : CD005Envelope.R t.s₀ ≤ (5 : ℝ) / 2 := by
      rw [← Rbar_eq_R t.s₀]; exact hR5.le
    exact Jint_lt_log_six hA hlt1 hR1 hRle

/-! ### The concrete rational candidate -/

/-- The rational candidate witness for the CD-005 tree. -/
def candidateStar : RT5.Candidate :=
  ⟨26504 / 1000000, 5537 / 10000, 16447 / 10000⟩

lemma candidateStar_s₀_mem :
    CD005Envelope.sLo < candidateStar.s₀ ∧
      candidateStar.s₀ < CD005Envelope.sHi := by
  constructor <;> norm_num [candidateStar, CD005Envelope.sLo, CD005Envelope.sHi]

lemma candidateStar_valid : RT5.valid candidateStar := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [RT5.valid, candidateStar, CD005Envelope.sLo,
    CD005Envelope.sHi]

/-- Both branch competitor bounds hold at the concrete candidate `candidateStar`. -/
theorem branchPeakCompetitor_candidateStar :
    BranchPeakCompetitor candidateStar true
      (CD005Condenser.Iint (CD005Envelope.A candidateStar.s₀)
        (CD005Scalar.branchStar candidateStar.s₀))
      (CD005Condenser.Jint (CD005Envelope.A candidateStar.s₀) (CD005Envelope.R candidateStar.s₀)
        (CD005Scalar.branchStar candidateStar.s₀))
    ∧ BranchPeakCompetitor candidateStar false
      (CD005Condenser.Iint (CD005Envelope.A candidateStar.s₀)
        (CD005Scalar.c0Fun candidateStar.s₀))
      (CD005Condenser.Jint (CD005Envelope.A candidateStar.s₀) (CD005Envelope.R candidateStar.s₀)
        (CD005Scalar.c0Fun candidateStar.s₀)) :=
  ⟨branchPeakCompetitor_branchStar candidateStar_s₀_mem.1 candidateStar_s₀_mem.2,
    branchPeakCompetitor_c0Fun candidateStar_s₀_mem.1 candidateStar_s₀_mem.2⟩

/-- The two competitor bounds at `candidateStar` written in the scalar-period
normalisation `Is`/`Js` used by the m2 window data. -/
theorem branchPeakCompetitor_candidateStar_scalar :
    BranchPeakCompetitor candidateStar true
      (CD005Scalar.Is (CD005Scalar.branchStar candidateStar.s₀) candidateStar.s₀)
      (CD005Scalar.Js (CD005Scalar.branchStar candidateStar.s₀) candidateStar.s₀)
    ∧ BranchPeakCompetitor candidateStar false
      (CD005Scalar.Is (CD005Scalar.c0Fun candidateStar.s₀) candidateStar.s₀)
      (CD005Scalar.Js (CD005Scalar.c0Fun candidateStar.s₀) candidateStar.s₀) := by
  have h := branchPeakCompetitor_candidateStar
  constructor
  · have h1 := h.1
    rw [Iint_branchStar_eq, Jint_branchStar_eq] at h1
    exact h1
  · have h2 := h.2
    rw [Iint_c0Fun_eq, Jint_c0Fun_eq] at h2
    exact h2

end CD005Upper
