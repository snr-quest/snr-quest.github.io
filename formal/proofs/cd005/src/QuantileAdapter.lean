import UpperConstruction
import CondenserCDF
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Quantile

/-- A continuous strictly increasing CDF on a closed real interval. -/
structure CdfBranch (F : ℝ → ℝ) (a b : ℝ) : Prop where
  hab : a ≤ b
  hcont : ContinuousOn F (Set.Icc a b)
  hmono : MonotoneOn F (Set.Icc a b)
  hstrict : StrictMonoOn F (Set.Icc a b)

/-- The order isomorphism between a plate and its CDF image. -/
noncomputable def CdfBranch.orderIso {F : ℝ → ℝ} {a b : ℝ} (h : CdfBranch F a b) :
    Set.Icc a b ≃o Set.Icc (F a) (F b) :=
  (h.hstrict.orderIso F (Set.Icc a b)).trans
    (Set.orderIsoOfEq _ _ (h.hcont.image_Icc_of_monotoneOn h.hab h.hmono))

lemma CdfBranch.mem_image {F : ℝ → ℝ} {a b : ℝ} (h : CdfBranch F a b)
    {u : ℝ} (hu : u ∈ Set.Icc (F a) (F b)) : u ∈ F '' Set.Icc a b := by
  rw [h.hcont.image_Icc_of_monotoneOn h.hab h.hmono]
  exact hu

/-- Inverse CDF, extended arbitrarily outside the CDF image. -/
noncomputable def CdfBranch.inverse {F : ℝ → ℝ} {a b : ℝ} (h : CdfBranch F a b) (u : ℝ) : ℝ :=
  if hu : u ∈ Set.Icc (F a) (F b) then
    ((h.hstrict.orderIso F (Set.Icc a b)).symm ⟨u, h.mem_image hu⟩ : Set.Icc a b)
  else a

lemma CdfBranch.inverse_mem {F : ℝ → ℝ} {a b : ℝ} (h : CdfBranch F a b)
    {u : ℝ} (hu : u ∈ Set.Icc (F a) (F b)) : h.inverse u ∈ Set.Icc a b := by
  unfold CdfBranch.inverse
  rw [dite_eq_left hu]
  exact (h.hstrict.orderIso F (Set.Icc a b)).symm ⟨u, h.mem_image hu⟩ |>.property

lemma CdfBranch.apply_inverse {F : ℝ → ℝ} {a b : ℝ} (h : CdfBranch F a b)
    {u : ℝ} (hu : u ∈ Set.Icc (F a) (F b)) : F (h.inverse u) = u := by
  unfold CdfBranch.inverse
  rw [dite_eq_left hu]
  exact congrArg Subtype.val
    ((h.hstrict.orderIso F (Set.Icc a b)).apply_symm_apply ⟨u, h.mem_image hu⟩)

lemma CdfBranch.apply_mem {F : ℝ → ℝ} {a b : ℝ} (h : CdfBranch F a b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : F x ∈ Set.Icc (F a) (F b) :=
  h.hmono.image_Icc_subset ⟨x, hx, rfl⟩

lemma CdfBranch.inverse_apply {F : ℝ → ℝ} {a b : ℝ} (h : CdfBranch F a b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : h.inverse (F x) = x := by
  apply h.hstrict.injOn (h.inverse_mem (h.apply_mem hx)) hx
  exact h.apply_inverse (h.apply_mem hx)

lemma integral_mul_div_const (f g : ℝ → ℝ) (M a b : ℝ) :
    (∫ x in a..b, f x * (g x / M)) = (∫ x in a..b, f x * g x) / M := by
  calc
    (∫ x in a..b, f x * (g x / M)) = ∫ x in a..b, M⁻¹ * (f x * g x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      ring
    _ = M⁻¹ * ∫ x in a..b, f x * g x := by rw [intervalIntegral.integral_const_mul]
    _ = (∫ x in a..b, f x * g x) / M := by ring

/-- CDF substitution identifies the weighted logarithmic potential with the
raw integral along the inverse-CDF quantile map.  No endpoint derivative
continuity or integrand integrability hypothesis is needed. -/
lemma CdfBranch.integral_log_distance_inverse {F f' : ℝ → ℝ} {a b α β : ℝ}
    (h : CdfBranch F a b)
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x)
    (h0 : F a = α) (h1 : F b = β) (z : ℝ) :
    (∫ x in a..b, Real.log |z - x| * f' x) =
      ∫ u in α..β, Real.log |z - h.inverse u| := by
  let g : ℝ → ℝ := fun u => Real.log |z - h.inverse u|
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := F) (f' := f') (g := g) (a := a) (b := b)
    (by rw [Set.uIcc_of_le h.hab]; exact h.hcont)
    (by
      intro x hx
      rw [min_eq_left h.hab, max_eq_right h.hab] at hx
      exact hderiv x hx)
    (by
      intro x hx
      rw [min_eq_left h.hab, max_eq_right h.hab] at hx
      exact hnonneg x hx)
  calc
    (∫ x in a..b, Real.log |z - x| * f' x) = ∫ x in a..b, (g ∘ F) x * f' x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le h.hab] at hx
      change Real.log |z - x| * f' x = g (F x) * f' x
      dsimp [g]
      rw [h.inverse_apply hx]
    _ = ∫ u in F a..F b, g u := hsub
    _ = ∫ u in α..β, Real.log |z - h.inverse u| := by rw [h0, h1]

lemma CdfBranch.monotoneOn_inverse {F : ℝ → ℝ} {a b : ℝ} (h : CdfBranch F a b) :
    MonotoneOn h.inverse (Set.Icc (F a) (F b)) := by
  intro u hu v hv huv
  unfold CdfBranch.inverse
  rw [dite_eq_left hu, dite_eq_left hv]
  exact (h.hstrict.orderIso F (Set.Icc a b)).symm.monotone
    (show (⟨u, h.mem_image hu⟩ : F '' Set.Icc a b) ≤ ⟨v, h.mem_image hv⟩ from huv)

/-- Normalize a CDF branch by its positive final value. -/
theorem CdfBranch.normalize {F : ℝ → ℝ} {a b : ℝ} (h : CdfBranch F a b)
    (hM : 0 < F b) : CdfBranch (fun x => F x / F b) a b where
  hab := h.hab
  hcont := h.hcont.div_const _
  hmono := fun _ hx _ hy hxy => div_le_div_of_nonneg_right (h.hmono hx hy hxy) hM.le
  hstrict := fun _ hx _ hy hxy => div_lt_div_of_pos_right (h.hstrict hx hy hxy) hM

lemma abs_divConst_sub_le {F : ℝ → ℝ} {a b K M : ℝ} (hM : 0 < M)
    (hholder : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |F x - F y| ≤ K * Real.sqrt |x - y|)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |F x / M - F y / M| ≤ (K / M) * Real.sqrt |x - y| := by
  rw [← sub_div, abs_div, abs_of_pos hM]
  calc
    |F x - F y| / M ≤ (K * Real.sqrt |x - y|) / M :=
      div_le_div_of_nonneg_right (hholder x hx y hy) hM.le
    _ = (K / M) * Real.sqrt |x - y| := by ring

lemma abs_normalizedCdf_sub_le {F : ℝ → ℝ} {a b K : ℝ} (hM : 0 < F b)
    (hholder : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |F x - F y| ≤ K * Real.sqrt |x - y|)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |F x / F b - F y / F b| ≤ (K / F b) * Real.sqrt |x - y| := by
  rw [← sub_div, abs_div, abs_of_pos hM]
  calc
    |F x - F y| / F b ≤ (K * Real.sqrt |x - y|) / F b :=
      div_le_div_of_nonneg_right (hholder x hx y hy) hM.le
    _ = (K / F b) * Real.sqrt |x - y| := by ring

/-- The interface required by the accepted logarithmic-discrepancy theorems. -/
structure CdfQuantileSpec (t F : ℝ → ℝ) (K : Set ℝ) (L : ℝ) : Prop where
  hL : 0 ≤ L
  hmono : MonotoneOn t (Set.Icc 0 1)
  hmaps : ∀ u ∈ Set.Icc (0 : ℝ) 1, t u ∈ K
  hinv : ∀ u ∈ Set.Icc (0 : ℝ) 1, F (t u) = u
  hholder : ∀ x ∈ K, ∀ y ∈ K, |F x - F y| ≤ L * Real.sqrt |x - y|

/-- A normalized CDF branch gives exactly the interface consumed by m5. -/
theorem CdfBranch.toCdfQuantileSpec {F : ℝ → ℝ} {a b L : ℝ}
    (h : CdfBranch F a b) (h0 : F a = 0) (h1 : F b = 1) (hL : 0 ≤ L)
    (hholder : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |F x - F y| ≤ L * Real.sqrt |x - y|) :
    CdfQuantileSpec h.inverse F (Set.Icc a b) L where
  hL := hL
  hmono := by simpa only [h0, h1] using h.monotoneOn_inverse
  hmaps := by
    intro u hu
    apply h.inverse_mem
    simpa only [h0, h1] using hu
  hinv := by
    intro u hu
    apply h.apply_inverse
    simpa only [h0, h1] using hu
  hholder := hholder

lemma CdfQuantileSpec.modulus {t F : ℝ → ℝ} {K : Set ℝ} {L : ℝ}
    (h : CdfQuantileSpec t F K L) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - c| ≤ L * Real.sqrt |t c - t u| := by
  intro u hu
  have hh := h.hholder (t c) (h.hmaps c hc) (t u) (h.hmaps u hu)
  rw [h.hinv c hc, h.hinv u hu] at hh
  simpa only [abs_sub_comm] using hh

lemma CdfQuantileSpec.integrableOn_log_distance {t F : ℝ → ℝ} {K : Set ℝ} {L : ℝ}
    (h : CdfQuantileSpec t F K L) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun u => Real.log |t c - t u|) (Set.Icc 0 1) := by
  have hmod := h.modulus hc
  have htrI := CD005Quantile.integrableOn_truncatedLog (t := t) (c := c) (T := 0) hc h.hmono
  have herrI := (CD005Quantile.integrableOn_logTruncationError_and_integral_le
    (t := t) (c := c) (T := 0) h.hL h.hmono hmod).1
  have hd := htrI.sub herrI
  apply hd.congr
  filter_upwards [CD005Quantile.ae_truncatedLog_eq_log_add_error
    (t := t) (c := c) (T := 0) (L := L) hmod] with u hu
  change truncatedLog 0 (t c) (t u) - logTruncationError 0 (t c) (t u) = Real.log |t c - t u|
  linarith

lemma CdfQuantileSpec.intervalIntegrable_log_distance {t F : ℝ → ℝ} {K : Set ℝ} {L : ℝ}
    (h : CdfQuantileSpec t F K L) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun u => Real.log |t c - t u|) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
    (h.integrableOn_log_distance hc)

/-- Immediate specialization of m5's raw-potential nodal upper bound. -/
lemma CdfQuantileSpec.abs_eval_nodal_le_log {t F : ℝ → ℝ} {K : Set ℝ} {L : ℝ}
    (h : CdfQuantileSpec t F K L) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval (t c)) ≤
      Real.exp ((n + 1 : ℕ) *
        ((∫ x in (0 : ℝ)..1, Real.log |t c - t x|) +
          (4 * L + 2 * Real.log (n + 1 : ℕ)) / (n + 1 : ℕ))) :=
  CD005Quantile.abs_eval_nodal_le_log_quantile_of_modulus hc h.hmono h.hL
    (h.modulus hc) n

#print axioms CD005Quantile.CdfBranch.apply_inverse
#print axioms CD005Quantile.CdfQuantileSpec.abs_eval_nodal_le_log

end CD005Quantile
