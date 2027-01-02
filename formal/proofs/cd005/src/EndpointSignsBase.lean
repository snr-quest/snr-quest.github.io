import EndpointArith
import Phi
import CrossingNumerics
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

lemma qval_diff_ge_one {a b : QBox} (h : SCALE ≤ a.1 - b.2) :
    1 ≤ qval a.1 - qval b.2 := by
  have h1 : qval SCALE ≤ qval (a.1 - b.2) := qval_mono h
  rwa [qval_sub, qval_scale] at h1

lemma IBox_sound_of_box {N : Nat} (hN : 2 ≤ N) {cb Ab : QBox} {c s : ℝ}
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hAlt : Abar s < c) (hcneg : c < -1)
    (hca : 1 ≤ qval cb.1 - qval Ab.2) :
    Sound (ITotalBox N cb Ab) (Is c s) :=
  Is_bounds hN hc hA hAlt hcneg (fun j hj θ _hθ => Qreal_ge_one hc hA hcneg hca θ)

lemma phi_sq_eq {c s : ℝ} (hI : 0 < Is c s) :
    (PhiOf Is Js c s) ^ 2 = (Js c s) ^ 2 / Is c s := by
  unfold PhiOf
  rw [div_pow, Real.sq_sqrt hI.le]

lemma phi0_sq_eq {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    (PhiOf Is Js (c0Fun s) s) ^ 2 = Is (c0Fun s) s := by
  have hspec := c0Fun_spec hs
  have hI0 : 0 < Is (c0Fun s) s := Is_pos hspec.1 hspec.2.1
  have hJ0 : Js (c0Fun s) s = Is (c0Fun s) s := by
    have hP := hspec.2.2
    unfold Pval at hP
    linarith
  unfold PhiOf
  rw [hJ0, div_pow, Real.sq_sqrt hI0.le]
  field_simp [hI0.ne']

lemma Is_strictAntiOn_Icc {s a b : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hAa : Abar s < a) (hb1 : b < -1) :
    StrictAntiOn (fun c : ℝ => Is c s) (Set.Icc a b) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun c => IsDeriv c s)
    (convex_Icc a b) ?_ ?_ ?_
  · intro c hc
    have hAc : Abar s < c := lt_of_lt_of_le hAa hc.1
    have hc1 : c < -1 := lt_of_le_of_lt hc.2 hb1
    exact (hasDerivAt_Is' c s hAc hc1).continuousAt.continuousWithinAt
  · intro c hc
    have hcI := interior_subset hc
    have hAc : Abar s < c := lt_of_lt_of_le hAa hcI.1
    have hc1 : c < -1 := lt_of_le_of_lt hcI.2 hb1
    exact (hasDerivAt_Is' c s hAc hc1).hasDerivWithinAt
  · intro c hc
    have hcI := interior_subset hc
    have hAc : Abar s < c := lt_of_lt_of_le hAa hcI.1
    have hc1 : c < -1 := lt_of_le_of_lt hcI.2 hb1
    exact IsDeriv_neg c s hAc hc1

lemma branchStar_lt_ref_of_Nneg {s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hneg : Nperiod (ratio (-571) 10) s < 0) :
    branchStar s < ratio (-571) 10 := by
  have hspec := branchStar_spec hs
  have hanti := branchStar_strictAnti hs
  have hmem : ratio (-571) 10 ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10) := by
    constructor <;> norm_num [ratio]
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hneg
    linarith [hspec.2]
  · have h := hanti hmem hspec.1 hlt
    dsimp only at h
    rw [hspec.2] at h
    linarith

/-- Curvature bound around the branch `c = -571/10` on `[branchStar s, -571/10]`. -/
lemma phi_star_le_ref_add {s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    {Nabs Ilo : Int} (hNabs : (0 : Int) < Nabs) (hIlo4 : (4 : Int) * SCALE ≤ Ilo)
    (hstar_gt : ratio (-573) 10 < branchStar s)
    (hstar_lt : branchStar s < ratio (-571) 10)
    (hNbound : -qval Nabs ≤ Nperiod (ratio (-571) 10) s)
    (hIbound : qval Ilo ≤ Is (ratio (-571) 10) s) :
    PhiOf Is Js (branchStar s) s ≤
      PhiOf Is Js (ratio (-571) 10) s + qval Nabs / (20 * qval Ilo) := by
  -- positivity and basic bounds
  have hNabs_pos : 0 < qval Nabs := qval_gt_of_int hNabs
  have h4le : (4 : ℝ) ≤ qval Ilo := by
    have h := qval_mono hIlo4
    have hq4 : qval ((4 : Int) * SCALE) = (4 : ℝ) := by
      rw [qval_int_mul, qval_scale]; norm_num
    rwa [hq4] at h
  have hIlo_pos : 0 < qval Ilo := by linarith
  have hR1 : 1 < Rbar s := by linarith [Rbar_window_lower hs]
  have hAstar : Abar s < branchStar s := (branch_order hs).1
  have hspec := branchStar_spec hs
  have hstar_mem : branchStar s ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10) := hspec.1
  have hroot : Nperiod (branchStar s) s = 0 := hspec.2
  have hantiN := branchStar_strictAnti hs
  have hbmem : ratio (-571) 10 ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10) := by
    constructor <;> norm_num [ratio]
  have hstar_gt' : (-573 : ℝ) / 10 < branchStar s := by simpa [ratio] using hstar_gt
  have hstar_lt' : branchStar s < (-571 : ℝ) / 10 := by simpa [ratio] using hstar_lt
  have hb_neg1 : ratio (-571) 10 < -1 := by norm_num [ratio]
  have hb_c0 : ratio (-571) 10 < c0Fun s := by
    have h := (c0Fun_mem_bracket hs).1
    have h1 : ratio (-571) 10 < ratio (-55) 10 := by norm_num [ratio]
    exact lt_of_lt_of_le h1 h
  have hstar_c0 : branchStar s < c0Fun s := lt_trans hstar_lt hb_c0
  have hAb_b : Abar s < ratio (-571) 10 := lt_trans hAstar hstar_lt
  have hantiIs := Is_strictAnti_Icc_Abar_c0 hs
  -- derivative bound on the closed bracket
  set D : ℝ := qval Nabs / (4 * qval Ilo) with hDdef
  have hD_nonneg : 0 ≤ D := by
    rw [hDdef]
    exact div_nonneg (le_of_lt hNabs_pos) (by linarith)
  have hbound : ∀ z ∈ Set.Icc (branchStar s) (ratio (-571) 10),
      ‖PhiDeriv z s‖ ≤ D := by
    intro z hz
    have hza : branchStar s ≤ z := hz.1
    have hzb : z ≤ ratio (-571) 10 := hz.2
    have hAz : Abar s < z := lt_of_lt_of_le hAstar hza
    have hz_neg1 : z < -1 := lt_of_le_of_lt hzb hb_neg1
    have hzmem : z ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10) := by
      constructor
      · exact le_trans hstar_mem.1 hza
      · have hup : ratio (-571) 10 ≤ ratio (-566) 10 := by norm_num [ratio]
        exact le_trans hzb hup
    -- sign and size of Nperiod on the bracket
    have hNz_nonpos : Nperiod z s ≤ 0 := by
      rcases eq_or_lt_of_le hza with heq | hlt
      · rw [← heq]
        linarith [hroot]
      · have h := hantiN hstar_mem hzmem hlt
        dsimp only at h
        rw [hroot] at h
        linarith
    have hNz_ge : Nperiod (ratio (-571) 10) s ≤ Nperiod z s := by
      rcases eq_or_lt_of_le hzb with heq | hlt
      · rw [heq]
      · have h := hantiN hzmem hbmem hlt
        linarith
    have hNz_le_abs : -Nperiod z s ≤ qval Nabs := by
      linarith
    have hnormN : ‖Nperiod z s‖ ≤ qval Nabs := by
      rw [Real.norm_eq_abs, abs_of_nonpos hNz_nonpos]
      linarith
    -- size of the Is denominator
    have hIz_ge_ref : Is (ratio (-571) 10) s ≤ Is z s := by
      have hzIcc : z ∈ Set.Icc (Abar s) (c0Fun s) :=
        ⟨hAz.le, le_trans hzb (le_of_lt hb_c0)⟩
      have hbIcc : ratio (-571) 10 ∈ Set.Icc (Abar s) (c0Fun s) :=
        ⟨hAb_b.le, hb_c0.le⟩
      rcases eq_or_lt_of_le hzb with heq | hlt
      · rw [heq]
      · have h := hantiIs hzIcc hbIcc hlt
        linarith
    have hIz_ge : qval Ilo ≤ Is z s := le_trans hIbound hIz_ge_ref
    have hIz_pos : 0 < Is z s := lt_of_lt_of_le hIlo_pos hIz_ge
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (Is z s) := by
      have h4z : (4 : ℝ) ≤ Is z s := le_trans h4le hIz_ge
      nlinarith [Real.sq_sqrt hIz_pos.le, Real.sqrt_nonneg (Is z s)]
    have hprod : qval Ilo * 2 ≤ Is z s * Real.sqrt (Is z s) :=
      mul_le_mul hIz_ge hsqrt2 (by norm_num) (le_of_lt hIz_pos)
    have hden_ge : 4 * qval Ilo ≤ 2 * Is z s * Real.sqrt (Is z s) := by
      linarith [hprod]
    have hden_pos : 0 < 2 * Is z s * Real.sqrt (Is z s) := by
      have h4pos : 0 < 4 * qval Ilo := by linarith
      linarith
    -- norm of the derivative
    have hnorm_deriv : ‖PhiDeriv z s‖ ≤ D := by
      rw [PhiDeriv]
      calc
        ‖Nperiod z s / (2 * Is z s * Real.sqrt (Is z s))‖
            = ‖Nperiod z s‖ / ‖2 * Is z s * Real.sqrt (Is z s)‖ := norm_div _ _
        _ = (-Nperiod z s) / (2 * Is z s * Real.sqrt (Is z s)) := by
              rw [Real.norm_eq_abs, abs_of_nonpos hNz_nonpos,
                Real.norm_eq_abs, abs_of_pos hden_pos]
        _ ≤ qval Nabs / (4 * qval Ilo) := by
              exact div_le_div₀ (le_of_lt hNabs_pos) hNz_le_abs
                (by linarith) hden_ge
        _ = D := by rw [hDdef]
    exact hnorm_deriv
  -- mean value estimate
  have hmvt : ‖PhiOf Is Js (branchStar s) s - PhiOf Is Js (ratio (-571) 10) s‖
      ≤ D * ‖branchStar s - ratio (-571) 10‖ := by
    refine (convex_Icc (branchStar s) (ratio (-571) 10)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => PhiOf Is Js z s) (f' := fun z => PhiDeriv z s) (C := D)
      ?_ ?_ ?_ ?_
    · intro z hz
      have hAz : Abar s < z := lt_of_lt_of_le hAstar hz.1
      have hz_neg1 : z < -1 := lt_of_le_of_lt hz.2 hb_neg1
      exact (hasDerivAt_PhiOf z s hAz hz_neg1 hR1).hasDerivWithinAt
    · intro z hz
      exact hbound z hz
    · exact ⟨le_of_lt hstar_lt, le_rfl⟩
    · exact ⟨le_rfl, le_of_lt hstar_lt⟩
  have hlen_eq : ‖branchStar s - ratio (-571) 10‖ =
      ratio (-571) 10 - branchStar s := by
    rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hstar_lt)]
    ring
  have hlen_lt : ratio (-571) 10 - branchStar s < (1 : ℝ) / 5 := by
    have hb : ratio (-571) 10 = (-571 : ℝ) / 10 := rfl
    rw [hb]
    linarith
  have hboundL : ‖PhiOf Is Js (branchStar s) s - PhiOf Is Js (ratio (-571) 10) s‖
      ≤ qval Nabs / (20 * qval Ilo) := by
    refine le_trans hmvt ?_
    rw [hlen_eq]
    have h1 : D * (ratio (-571) 10 - branchStar s) ≤ D * ((1 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlen_lt) hD_nonneg
    have h2 : D * ((1 : ℝ) / 5) = qval Nabs / (20 * qval Ilo) := by
      rw [hDdef]
      field_simp [hIlo_pos.ne']
      norm_num
    linarith
  have hle_abs : PhiOf Is Js (branchStar s) s - PhiOf Is Js (ratio (-571) 10) s
      ≤ ‖PhiOf Is Js (branchStar s) s - PhiOf Is Js (ratio (-571) 10) s‖ := by
    rw [Real.norm_eq_abs]
    exact le_abs_self _
  have hdiff : PhiOf Is Js (branchStar s) s - PhiOf Is Js (ratio (-571) 10) s
      ≤ qval Nabs / (20 * qval Ilo) := le_trans hle_abs hboundL
  linarith

end CD005Crossing
