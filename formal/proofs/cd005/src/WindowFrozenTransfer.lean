import PointwiseBranchRight
import WindowContinuity2
set_option linter.all false

set_option maxHeartbeats 1200000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope
open CD005Concrete

namespace CD005Concrete

/-! ### Lipschitz comparison of the branch tent -/

lemma abs_min_sub_min_le_max (a b c d : ℝ) :
    |min a b - min c d| ≤ max |a - c| |b - d| := by
  set M : ℝ := max |a - c| |b - d| with hM
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hac : |a - c| ≤ M := le_max_left _ _
  have hbd : |b - d| ≤ M := le_max_right _ _
  have ha1 : c - M ≤ a := by linarith [(abs_le.mp hac).1]
  have ha2 : a ≤ c + M := by linarith [(abs_le.mp hac).2]
  have hb1 : d - M ≤ b := by linarith [(abs_le.mp hbd).1]
  have hb2 : b ≤ d + M := by linarith [(abs_le.mp hbd).2]
  rw [abs_le]
  constructor
  · have h1 : min c d ≤ min (a + M) (b + M) := min_le_min
      (by linarith [(abs_le.mp hac).1]) (by linarith [(abs_le.mp hbd).1])
    rw [min_add_add_right] at h1
    linarith
  · have h1 : min a b ≤ min (c + M) (d + M) := min_le_min ha2 hb2
    rw [min_add_add_right] at h1
    linarith

lemma abs_branchE_sub_le {I J I0 J0 x ε R : ℝ}
    (hx : 0 < x) (hxR : x ≤ R)
    (hI : |I - I0| ≤ ε) (hJ : |J - J0| ≤ ε) (hε0 : 0 ≤ ε) :
    |branchE I J x - branchE I0 J0 x| ≤ ε * R := by
  unfold branchE
  have hmin := abs_min_sub_min_le_max (J * x / 2)
    (Real.log 2 / x - (I - J) * x / 2)
    (J0 * x / 2) (Real.log 2 / x - (I0 - J0) * x / 2)
  refine hmin.trans ?_
  rw [max_le_iff]
  constructor
  · have h1 : |J * x / 2 - J0 * x / 2| = |J - J0| * x / 2 := by
      have : J * x / 2 - J0 * x / 2 = (J - J0) * (x / 2) := by ring
      rw [this, abs_mul, abs_of_pos (by linarith : 0 < x / 2)]
      ring
    rw [h1]
    have hx2 : x / 2 ≤ R / 2 := by linarith
    have := mul_le_mul hJ hx2 (by positivity : 0 ≤ x / 2) hε0
    nlinarith [hε0, hxR]
  · have hdiff : Real.log 2 / x - (I - J) * x / 2 -
        (Real.log 2 / x - (I0 - J0) * x / 2) =
        -((I - I0) - (J - J0)) * x / 2 := by ring
    have hrew : -((I - I0) - (J - J0)) * x / 2 =
        (-((I - I0) - (J - J0))) * (x / 2) := by ring
    rw [hdiff, hrew, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < x / 2)]
    have hsub : |(I - I0) - (J - J0)| ≤ |I - I0| + |J - J0| := by
      rw [abs_le]
      constructor
      · have hA := neg_abs_le (I - I0)
        have hB := le_abs_self (J - J0)
        linarith
      · have hA := le_abs_self (I - I0)
        have hB := neg_abs_le (J - J0)
        linarith
    have hsum : |(I - I0) - (J - J0)| ≤ 2 * ε := by linarith
    have hxle : |(I - I0) - (J - J0)| * (x / 2) ≤ (2 * ε) * (R / 2) := by
      exact mul_le_mul hsum (by linarith) (by positivity) (by positivity)
    nlinarith [hε0]

/-- Near a point inside the window, the actual branch parameters on the
`branchStar` or `c0Fun` path are uniformly close to their frozen values. -/
lemma exists_near_of_continuous_frozen
    {f : ℝ → ℝ} {s0 ε : ℝ} (hs0 : s0 ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi)
    (hcont : ContinuousOn f (Set.Icc CD005Scalar.sLo CD005Scalar.sHi))
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi,
      |s - s0| < δ → |f s - f s0| < ε := by
  have hcat := hcont.continuousWithinAt hs0
  obtain ⟨δ, hδ, hδprop⟩ := Metric.continuousWithinAt_iff.mp hcat ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs hdist
  have := hδprop (x := s) hs (by simpa [Real.dist_eq] using hdist)
  simpa [Real.dist_eq] using this

lemma continuousOn_X_branchStar :
    ContinuousOn (fun s => branchX (CD005Scalar.Is (CD005Scalar.branchStar s) s))
      (Set.Icc CD005Scalar.sLo CD005Scalar.sHi) := by
  have hI := CD005Scalar.continuousOn_Is_branchStar
  have hpos : ∀ s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi,
      0 < CD005Scalar.Is (CD005Scalar.branchStar s) s := by
    intro s hs
    have hord := CD005Scalar.branch_order hs
    exact CD005Scalar.Is_pos_Icc_Abar_c0 hs _ ⟨hord.1.le, (hord.2.1.trans hord.2.2).le⟩
  exact continuousOn_branchX_comp hI hpos

lemma continuousOn_X_c0Fun :
    ContinuousOn (fun s => branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s))
      (Set.Icc CD005Scalar.sLo CD005Scalar.sHi) := by
  have hI := CD005Scalar.continuousOn_I_c0Fun
  have hpos : ∀ s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi,
      0 < CD005Scalar.Is (CD005Scalar.c0Fun s) s := by
    intro s hs
    exact CD005Scalar.Is_pos_Icc_Abar_c0 hs _ ⟨(CD005Scalar.c0Fun_spec hs).1.le, le_rfl⟩
  exact continuousOn_branchX_comp hI hpos

/-- Frozen `BranchLowerFromAnalyticE` at the left branch from a strict left
crossing sign. -/
theorem branchLower_left_of_sign
    {s0 : ℝ} (hs0lo : CD005Scalar.sLo < s0) (hs0hi : s0 < CD005Scalar.sHi)
    (hsign : ∃ δ0 > 0, ∀ t : ℝ, CD005Scalar.sLo ≤ t → t < s0 → s0 - δ0 < t →
      0 < CD005Scalar.HOf CD005Scalar.Is CD005Scalar.Js
        CD005Scalar.branchStar CD005Scalar.c0Fun t) :
    CD005Envelope.BranchLowerFromAnalyticE
      ⟨s0, branchX (CD005Scalar.Is (CD005Scalar.branchStar s0) s0),
        branchX (CD005Scalar.Is (CD005Scalar.c0Fun s0) s0)⟩ true
      (CD005Scalar.Is (CD005Scalar.branchStar s0) s0)
      (CD005Scalar.Js (CD005Scalar.branchStar s0) s0) := by
  intro η hη
  set I0 : ℝ := CD005Scalar.Is (CD005Scalar.branchStar s0) s0 with hI0def
  set J0 : ℝ := CD005Scalar.Js (CD005Scalar.branchStar s0) s0 with hJ0def
  set X0 : ℝ := branchX I0 with hX0def
  have hs0Icc : s0 ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi := ⟨hs0lo.le, hs0hi.le⟩
  have hord0 := CD005Scalar.branch_order hs0Icc
  have hX0_pos : 0 < X0 := branchX_pos
    (CD005Scalar.Is_pos_Icc_Abar_c0 hs0Icc _ ⟨hord0.1.le, (hord0.2.1.trans hord0.2.2).le⟩)
  let R : ℝ := 3 * (X0 + 1) / 2
  have hRpos : 0 < R := by dsimp [R]; linarith
  let εdata : ℝ := η / (4 * R)
  have hεdata : 0 < εdata := by positivity
  obtain ⟨δI, hδI, hIclose⟩ := exists_near_of_continuous_frozen
    (f := fun s => CD005Scalar.Is (CD005Scalar.branchStar s) s)
    hs0Icc CD005Scalar.continuousOn_Is_branchStar hεdata
  obtain ⟨δJ, hδJ, hJclose⟩ := exists_near_of_continuous_frozen
    (f := fun s => CD005Scalar.Js (CD005Scalar.branchStar s) s)
    hs0Icc CD005Scalar.continuousOn_Js_branchStar hεdata
  obtain ⟨δX, hδX, hXclose⟩ := exists_near_of_continuous_frozen
    (f := fun s => branchX (CD005Scalar.Is (CD005Scalar.branchStar s) s))
    hs0Icc continuousOn_X_branchStar (by norm_num : (0 : ℝ) < 1)
  obtain ⟨δ0, hδ0pos, hsign'⟩ := hsign
  let δ : ℝ := min δI (min δJ (min δX (min (s0 - CD005Scalar.sLo) δ0)))
  have hδpos : 0 < δ := by
    apply lt_min hδI
    apply lt_min hδJ
    apply lt_min hδX
    exact lt_min (by linarith) hδ0pos
  have hδIle : δ ≤ δI := min_le_left _ _
  have hδJle : δ ≤ δJ := (min_le_right _ _).trans (min_le_left _ _)
  have hδXle : δ ≤ δX := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδwle : δ ≤ s0 - CD005Scalar.sLo :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ0le : δ ≤ δ0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨δ, hδpos, ?_⟩
  intro s hs0s hs8s hside hdist
  have hside' : s < s0 := hside
  have hdistδI : |s - s0| < δI := lt_of_lt_of_le hdist hδIle
  have hdistδJ : |s - s0| < δJ := lt_of_lt_of_le hdist hδJle
  have hdistδX : |s - s0| < δX := lt_of_lt_of_le hdist hδXle
  have hdistw : |s - s0| < s0 - CD005Scalar.sLo := lt_of_lt_of_le hdist hδwle
  have hdist0 : |s - s0| < δ0 := lt_of_lt_of_le hdist hδ0le
  have hs_window : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi := by
    have habs : |s - s0| = s0 - s := by
      rw [abs_of_neg (by linarith : s - s0 < 0)]
      ring
    rw [habs] at hdistw
    exact ⟨by linarith, le_of_lt (lt_trans hside' hs0hi)⟩
  have hHpos : 0 < CD005Scalar.HOf CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.c0Fun s := by
    apply hsign' s hs_window.1 hside'
    have habs : |s - s0| = s0 - s := by
      rw [abs_of_neg (by linarith : s - s0 < 0)]
      ring
    rw [habs] at hdist0
    linarith
  obtain ⟨Cs, hCs, ds, hds, hdsX, hpt⟩ :=
    pointwise_branchLower_left (s := s) (η := η / 2) hs_window (by linarith) hHpos
      CD005Scalar.uniformNSigns
  refine ⟨Cs, hCs, ?_⟩
  intro C hCC p hp
  have hCpos : 0 < C := hCs.trans_le hCC
  have hres := hpt C hCC p hp
  obtain ⟨hxloc, hbound⟩ := hres
  have hxpos : 0 < x C p := CD005Gap.x_pos hCpos p
  set Xs : ℝ := branchX (CD005Scalar.Is (CD005Scalar.branchStar s) s)
  have hXle : Xs ≤ X0 + 1 := by
    have h := hXclose s hs_window hdistδX
    have h' := (abs_lt.mp h).2
    linarith
  have hxR : x C p ≤ R := by
    have h1 : x C p - Xs < ds := (abs_lt.mp hxloc).2
    have h2 : ds ≤ Xs / 2 := hdsX
    have hXeq : Xs = branchX (CD005Scalar.Is (CD005Scalar.branchStar s) s) := rfl
    dsimp [R]
    nlinarith [hX0_pos, hXeq, h1, h2, hXle]
  have hI_cl : |CD005Scalar.Is (CD005Scalar.branchStar s) s - I0| < εdata :=
    hIclose s hs_window hdistδI
  have hJ_cl : |CD005Scalar.Js (CD005Scalar.branchStar s) s - J0| < εdata :=
    hJclose s hs_window hdistδJ
  have hdiff := abs_branchE_sub_le (I := CD005Scalar.Is (CD005Scalar.branchStar s) s)
    (J := CD005Scalar.Js (CD005Scalar.branchStar s) s) (I0 := I0) (J0 := J0)
    (x := x C p) (ε := εdata) (R := R) hxpos hxR hI_cl.le hJ_cl.le hεdata.le
  have hdiffη : |branchE (CD005Scalar.Is (CD005Scalar.branchStar s) s)
      (CD005Scalar.Js (CD005Scalar.branchStar s) s) (x C p) -
      branchE I0 J0 (x C p)| ≤ η / 4 := by
    have hprod : εdata * R = η / 4 := by
      dsimp [εdata]; field_simp [hRpos.ne']
    linarith
  have hBEle : branchE (CD005Scalar.Is (CD005Scalar.branchStar s) s)
      (CD005Scalar.Js (CD005Scalar.branchStar s) s) (x C p) ≤
      branchE I0 J0 (x C p) + η / 4 := by
    have := (abs_le.mp hdiffη).2
    linarith
  have hsqrt := Real.sqrt_nonneg (C : ℝ)
  have hmul := mul_le_mul_of_nonneg_left hBEle hsqrt
  have hηsqrt := mul_le_mul_of_nonneg_right (by linarith : η / 2 + η / 4 ≤ η) hsqrt
  nlinarith [hbound, hmul, hηsqrt]

/-- Frozen `BranchLowerFromAnalyticE` at the right (`c0Fun`) branch from a
strict right crossing sign. -/
theorem branchLower_right_of_sign
    {s0 : ℝ} (hs0lo : CD005Scalar.sLo < s0) (hs0hi : s0 < CD005Scalar.sHi)
    (hsign : ∃ δ0 > 0, ∀ t : ℝ, s0 < t → t ≤ CD005Scalar.sHi → t < s0 + δ0 →
      CD005Scalar.HOf CD005Scalar.Is CD005Scalar.Js
        CD005Scalar.branchStar CD005Scalar.c0Fun t < 0) :
    CD005Envelope.BranchLowerFromAnalyticE
      ⟨s0, branchX (CD005Scalar.Is (CD005Scalar.branchStar s0) s0),
        branchX (CD005Scalar.Is (CD005Scalar.c0Fun s0) s0)⟩ false
      (CD005Scalar.Is (CD005Scalar.c0Fun s0) s0)
      (CD005Scalar.Js (CD005Scalar.c0Fun s0) s0) := by
  intro η hη
  set I0 : ℝ := CD005Scalar.Is (CD005Scalar.c0Fun s0) s0 with hI0def
  set J0 : ℝ := CD005Scalar.Js (CD005Scalar.c0Fun s0) s0 with hJ0def
  set X0 : ℝ := branchX I0 with hX0def
  have hs0Icc : s0 ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi := ⟨hs0lo.le, hs0hi.le⟩
  have hI0pos : 0 < I0 :=
    CD005Scalar.Is_pos_Icc_Abar_c0 hs0Icc _ ⟨(CD005Scalar.c0Fun_spec hs0Icc).1.le, le_rfl⟩
  have hX0_pos : 0 < X0 := branchX_pos hI0pos
  let R : ℝ := 3 * (X0 + 1) / 2
  have hRpos : 0 < R := by dsimp [R]; linarith
  let εdata : ℝ := η / (4 * R)
  have hεdata : 0 < εdata := by positivity
  obtain ⟨δI, hδI, hIclose⟩ := exists_near_of_continuous_frozen
    (f := fun s => CD005Scalar.Is (CD005Scalar.c0Fun s) s)
    hs0Icc CD005Scalar.continuousOn_I_c0Fun hεdata
  obtain ⟨δJ, hδJ, hJclose⟩ := exists_near_of_continuous_frozen
    (f := fun s => CD005Scalar.Js (CD005Scalar.c0Fun s) s)
    hs0Icc CD005Scalar.continuousOn_J_c0Fun hεdata
  obtain ⟨δX, hδX, hXclose⟩ := exists_near_of_continuous_frozen
    (f := fun s => branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s))
    hs0Icc continuousOn_X_c0Fun (by norm_num : (0 : ℝ) < 1)
  obtain ⟨δ0, hδ0pos, hsign'⟩ := hsign
  let δ : ℝ := min δI (min δJ (min δX (min (CD005Scalar.sHi - s0) δ0)))
  have hδpos : 0 < δ := by
    apply lt_min hδI
    apply lt_min hδJ
    apply lt_min hδX
    exact lt_min (by linarith) hδ0pos
  have hδIle : δ ≤ δI := min_le_left _ _
  have hδJle : δ ≤ δJ := (min_le_right _ _).trans (min_le_left _ _)
  have hδXle : δ ≤ δX := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδwle : δ ≤ CD005Scalar.sHi - s0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ0le : δ ≤ δ0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨δ, hδpos, ?_⟩
  intro s hs0s hs8s hside hdist
  have hside' : s0 < s := hside
  have hdistδI : |s - s0| < δI := lt_of_lt_of_le hdist hδIle
  have hdistδJ : |s - s0| < δJ := lt_of_lt_of_le hdist hδJle
  have hdistδX : |s - s0| < δX := lt_of_lt_of_le hdist hδXle
  have hdistw : |s - s0| < CD005Scalar.sHi - s0 := lt_of_lt_of_le hdist hδwle
  have hdist0 : |s - s0| < δ0 := lt_of_lt_of_le hdist hδ0le
  have hs_window : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi := by
    have habs : |s - s0| = s - s0 := abs_of_pos (by linarith)
    rw [habs] at hdistw
    exact ⟨le_of_lt (lt_trans hs0lo hside'), by linarith⟩
  have hHneg : CD005Scalar.HOf CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.c0Fun s < 0 := by
    apply hsign' s hside' hs_window.2
    have habs : |s - s0| = s - s0 := abs_of_pos (by linarith)
    rw [habs] at hdist0
    linarith
  obtain ⟨Cs, hCs, ds, hds, hdsX, hpt⟩ :=
    pointwise_branchLower_right (s := s) (η := η / 2) hs_window (by linarith) hHneg
      CD005Scalar.uniformNSigns
  refine ⟨Cs, hCs, ?_⟩
  intro C hCC p hp
  have hCpos : 0 < C := hCs.trans_le hCC
  have hres := hpt C hCC p hp
  obtain ⟨hxloc, hbound⟩ := hres
  have hxpos : 0 < x C p := CD005Gap.x_pos hCpos p
  set Xs : ℝ := branchX (CD005Scalar.Is (CD005Scalar.c0Fun s) s)
  have hXle : Xs ≤ X0 + 1 := by
    have h := hXclose s hs_window hdistδX
    have h' := (abs_lt.mp h).2
    linarith
  have hxR : x C p ≤ R := by
    have h1 : x C p - Xs < ds := (abs_lt.mp hxloc).2
    have h2 : ds ≤ Xs / 2 := hdsX
    dsimp [R]
    nlinarith [hX0_pos, h1, h2, hXle]
  have hI_cl : |CD005Scalar.Is (CD005Scalar.c0Fun s) s - I0| < εdata :=
    hIclose s hs_window hdistδI
  have hJ_cl : |CD005Scalar.Js (CD005Scalar.c0Fun s) s - J0| < εdata :=
    hJclose s hs_window hdistδJ
  have hdiff := abs_branchE_sub_le (I := CD005Scalar.Is (CD005Scalar.c0Fun s) s)
    (J := CD005Scalar.Js (CD005Scalar.c0Fun s) s) (I0 := I0) (J0 := J0)
    (x := x C p) (ε := εdata) (R := R) hxpos hxR hI_cl.le hJ_cl.le hεdata.le
  have hdiffη : |branchE (CD005Scalar.Is (CD005Scalar.c0Fun s) s)
      (CD005Scalar.Js (CD005Scalar.c0Fun s) s) (x C p) -
      branchE I0 J0 (x C p)| ≤ η / 4 := by
    have hprod : εdata * R = η / 4 := by
      dsimp [εdata]; field_simp [hRpos.ne']
    linarith
  have hBEle : branchE (CD005Scalar.Is (CD005Scalar.c0Fun s) s)
      (CD005Scalar.Js (CD005Scalar.c0Fun s) s) (x C p) ≤
      branchE I0 J0 (x C p) + η / 4 := by
    have := (abs_le.mp hdiffη).2
    linarith
  have hsqrt := Real.sqrt_nonneg (C : ℝ)
  have hmul := mul_le_mul_of_nonneg_left hBEle hsqrt
  have hηsqrt := mul_le_mul_of_nonneg_right (by linarith : η / 2 + η / 4 ≤ η) hsqrt
  nlinarith [hbound, hmul, hηsqrt]

/-- Both concrete branch lower models at the crossing root of a `WindowData`
certificate. -/
theorem exists_crossing_branchLower_of_windowData
    (hW : CD005Scalar.WindowData CD005Scalar.Is CD005Scalar.Js
      CD005Scalar.branchStar CD005Scalar.branchMin CD005Scalar.c0Fun) :
    ∃ s0 : ℝ, CD005Scalar.sLo < s0 ∧ s0 < CD005Scalar.sHi ∧
      CD005Scalar.HOf CD005Scalar.Is CD005Scalar.Js
        CD005Scalar.branchStar CD005Scalar.c0Fun s0 = 0 ∧
      CD005Envelope.BranchLowerFromAnalyticE
        ⟨s0, branchX (CD005Scalar.Is (CD005Scalar.branchStar s0) s0),
          branchX (CD005Scalar.Is (CD005Scalar.c0Fun s0) s0)⟩ true
        (CD005Scalar.Is (CD005Scalar.branchStar s0) s0)
        (CD005Scalar.Js (CD005Scalar.branchStar s0) s0) ∧
      CD005Envelope.BranchLowerFromAnalyticE
        ⟨s0, branchX (CD005Scalar.Is (CD005Scalar.branchStar s0) s0),
          branchX (CD005Scalar.Is (CD005Scalar.c0Fun s0) s0)⟩ false
        (CD005Scalar.Is (CD005Scalar.c0Fun s0) s0)
        (CD005Scalar.Js (CD005Scalar.c0Fun s0) s0) := by
  obtain ⟨s0, hs0lo, hs0hi, hroot, δ0, hδ0, hleft, hright⟩ := hW.hcross
  refine ⟨s0, hs0lo, hs0hi, hroot, ?_, ?_⟩
  · exact branchLower_left_of_sign hs0lo hs0hi ⟨δ0, hδ0, hleft⟩
  · exact branchLower_right_of_sign hs0lo hs0hi ⟨δ0, hδ0, hright⟩

end CD005Concrete

#print axioms CD005Concrete.abs_min_sub_min_le_max
#print axioms CD005Concrete.abs_branchE_sub_le
#print axioms CD005Concrete.branchLower_left_of_sign
#print axioms CD005Concrete.branchLower_right_of_sign
#print axioms CD005Concrete.exists_crossing_branchLower_of_windowData
