import DsgAbsBounds
import ParamDeriv
import Phi
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval

namespace CD005Scalar

def IsS (c s : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(π / 2), dsgIth c s θ

def JsS (c s : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(π / 2), dsgJth c s θ

def dPhiS (c s : ℝ) : ℝ :=
  (JsS c s - Js c s * IsS c s / (2 * Is c s)) / Real.sqrt (Is c s)

lemma hasDerivAt_Is_in_s (c s0 : ℝ) (hs0 : s0 ∈ Set.Ioo sLo sHi)
    (hc_lo : -(573 : ℝ) / 10 ≤ c) (hc_hi : c ≤ -5) :
    HasDerivAt (fun s => Is c s) (IsS c s0) s0 := by
  have hcneg : c < -1 := by linarith
  have hdom : ∀ z ∈ Set.Icc sLo sHi, Abar z < c := by
    intro z hz
    have hA := Abar_window_coarse hz
    linarith [hA.2, hc_lo]
  set δ : ℝ := min (s0 - sLo) (sHi - s0) / 2 with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    have hmin : 0 < min (s0 - sLo) (sHi - s0) := lt_min (sub_pos.mpr hs0.1) (sub_pos.mpr hs0.2)
    linarith
  have hneigh : ∀ z ∈ Set.Icc (s0 - δ) (s0 + δ), z ∈ Set.Icc sLo sHi := by
    intro z hz
    have hmin := min_le_left (s0 - sLo) (sHi - s0)
    have hmin2 := min_le_right (s0 - sLo) (sHi - s0)
    have h1 : δ ≤ s0 - sLo := by rw [hδdef]; linarith
    have h2 : δ ≤ sHi - s0 := by rw [hδdef]; linarith
    constructor <;> linarith [hz.1, hz.2]
  have hInt : HasDerivAt (fun z => ∫ θ in (0 : ℝ)..(π / 2), gIth c z θ)
      (∫ θ in (0 : ℝ)..(π / 2), dsgIth c s0 θ) s0 :=
    hasDerivAt_intervalIntegral (a := 0) (b := π / 2) (c := s0) (δ := δ) (M := 100000)
      (by positivity) hδpos
      (fun z hz => gIth_continuousOn (hdom z (hneigh z hz)) hcneg)
      (fun z hz θ hθ =>
        hasDerivAt_gIth_s c z θ (hneigh z hz) (hdom z (hneigh z hz)) hcneg)
      (fun z hz θ hθ => abs_dsgIth_le (hneigh z hz) hc_lo hc_hi)
  have heq : (fun z => Is c z) =ᶠ[𝓝 s0]
      (fun z => ∫ θ in (0 : ℝ)..(π / 2), gIth c z θ) := by
    filter_upwards [Ioo_mem_nhds hs0.1 hs0.2] with z hz
    exact Is_eq_theta c z hcneg (hdom z ⟨hz.1.le, hz.2.le⟩)
  exact hInt.congr_of_eventuallyEq heq

lemma hasDerivAt_Js_in_s (c s0 : ℝ) (hs0 : s0 ∈ Set.Ioo sLo sHi)
    (hc_lo : -(573 : ℝ) / 10 ≤ c) (hc_hi : c ≤ -5) :
    HasDerivAt (fun s => Js c s) (JsS c s0) s0 := by
  have hcneg : c < -1 := by linarith
  have hdom : ∀ z ∈ Set.Icc sLo sHi, Abar z < c := by
    intro z hz
    have hA := Abar_window_coarse hz
    linarith [hA.2, hc_lo]
  have hR1 : ∀ z ∈ Set.Icc sLo sHi, 1 < Rbar z := by
    intro z hz
    linarith [Rbar_window_lower hz]
  set δ : ℝ := min (s0 - sLo) (sHi - s0) / 2 with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    have hmin : 0 < min (s0 - sLo) (sHi - s0) := lt_min (sub_pos.mpr hs0.1) (sub_pos.mpr hs0.2)
    linarith
  have hneigh : ∀ z ∈ Set.Icc (s0 - δ) (s0 + δ), z ∈ Set.Icc sLo sHi := by
    intro z hz
    have hmin := min_le_left (s0 - sLo) (sHi - s0)
    have hmin2 := min_le_right (s0 - sLo) (sHi - s0)
    have h1 : δ ≤ s0 - sLo := by rw [hδdef]; linarith
    have h2 : δ ≤ sHi - s0 := by rw [hδdef]; linarith
    constructor <;> linarith [hz.1, hz.2]
  have hInt : HasDerivAt (fun z => ∫ θ in (0 : ℝ)..(π / 2), gJth c z θ)
      (∫ θ in (0 : ℝ)..(π / 2), dsgJth c s0 θ) s0 :=
    hasDerivAt_intervalIntegral (a := 0) (b := π / 2) (c := s0) (δ := δ) (M := 100000)
      (by positivity) hδpos
      (fun z hz => gJth_continuousOn (hdom z (hneigh z hz)) hcneg (hR1 z (hneigh z hz)))
      (fun z hz θ hθ =>
        hasDerivAt_gJth_s c z θ (hneigh z hz) (hdom z (hneigh z hz)) hcneg (hR1 z (hneigh z hz)))
      (fun z hz θ hθ => abs_dsgJth_le (hneigh z hz) hc_lo hc_hi)
  have heq : (fun z => Js c z) =ᶠ[𝓝 s0]
      (fun z => ∫ θ in (0 : ℝ)..(π / 2), gJth c z θ) := by
    filter_upwards [Ioo_mem_nhds hs0.1 hs0.2] with z hz
    exact Js_eq_theta c z (hdom z ⟨hz.1.le, hz.2.le⟩) hcneg
      (hR1 z ⟨hz.1.le, hz.2.le⟩)
  exact hInt.congr_of_eventuallyEq heq

lemma hasDerivAt_Pval_fixed (c s0 : ℝ) (hs0 : s0 ∈ Set.Ioo sLo sHi)
    (hc_lo : -(573 : ℝ) / 10 ≤ c) (hc_hi : c ≤ -5) :
    HasDerivAt (fun s => Pval c s) (IsS c s0 - JsS c s0) s0 := by
  have h1 := hasDerivAt_Is_in_s c s0 hs0 hc_lo hc_hi
  have h2 := hasDerivAt_Js_in_s c s0 hs0 hc_lo hc_hi
  exact h1.sub h2

lemma hasDerivAt_Phi_fixed (c s0 : ℝ) (hs0 : s0 ∈ Set.Ioo sLo sHi)
    (hc_lo : -(573 : ℝ) / 10 ≤ c) (hc_hi : c ≤ -5) :
    HasDerivAt (fun z => PhiOf Is Js c z) (dPhiS c s0) s0 := by
  have hcneg : c < -1 := by linarith
  have hA : Abar s0 < c := by
    have h := Abar_window_coarse ⟨hs0.1.le, hs0.2.le⟩
    linarith [h.2, hc_lo]
  have hIpos : 0 < Is c s0 := Is_pos hA hcneg
  have hIs := hasDerivAt_Is_in_s c s0 hs0 hc_lo hc_hi
  have hJs := hasDerivAt_Js_in_s c s0 hs0 hc_lo hc_hi
  have hsqrt := hIs.sqrt hIpos.ne'
  have hdiv := hJs.div hsqrt (Real.sqrt_pos.mpr hIpos).ne'
  unfold dPhiS PhiOf
  convert hdiv using 1
  have hsq : (Real.sqrt (Is c s0)) ^ 2 = Is c s0 := Real.sq_sqrt hIpos.le
  rw [hsq]
  field_simp [hIpos.ne', (Real.sqrt_pos.mpr hIpos).ne']
  rw [hsq]

end CD005Scalar
