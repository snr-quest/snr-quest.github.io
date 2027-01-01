import QuantileContinuity
import CondenserFinal
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

lemma normalizedLeft_inverse_zero {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    (normalizedLeftCdfBranch hAc hc1).inverse 0 = A := by
  have h := (normalizedLeftCdfBranch hAc hc1).inverse_apply
    (show A ∈ Set.Icc A c from ⟨le_rfl, hAc.le⟩)
  rwa [normalizedLeftCdf_apply_left] at h

lemma normalizedLeft_inverse_one {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    (normalizedLeftCdfBranch hAc hc1).inverse 1 = c := by
  have h := (normalizedLeftCdfBranch hAc hc1).inverse_apply
    (show c ∈ Set.Icc A c from ⟨hAc.le, le_rfl⟩)
  rwa [normalizedLeftCdf_apply_right hAc hc1] at h

lemma normalizedLeft_inverse_one' {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    (normalizedRightCdfBranch hAc hc1).inverse 1 = 1 := by
  have h := (normalizedRightCdfBranch hAc hc1).inverse_apply
    (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
  rwa [normalizedRightCdf_apply_right hAc hc1] at h

lemma normalizedRight_inverse_zero {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    (normalizedRightCdfBranch hAc hc1).inverse 0 = -1 := by
  have h := (normalizedRightCdfBranch hAc hc1).inverse_apply
    (show (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
  rwa [normalizedRightCdf_apply_left] at h

lemma normalizedLeft_onto {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    ∀ x ∈ Set.Icc A c, ∃ u ∈ Set.Icc (0 : ℝ) 1,
      (normalizedLeftCdfBranch hAc hc1).inverse u = x := by
  intro x hx
  refine ⟨normalizedLeftCdf A c x, ?_, (normalizedLeftCdfBranch hAc hc1).inverse_apply hx⟩
  have hm := (normalizedLeftCdfBranch hAc hc1).apply_mem hx
  rwa [normalizedLeftCdf_apply_left, normalizedLeftCdf_apply_right hAc hc1] at hm

lemma normalizedRight_onto {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ u ∈ Set.Icc (0 : ℝ) 1,
      (normalizedRightCdfBranch hAc hc1).inverse u = x := by
  intro x hx
  refine ⟨normalizedRightCdf A c x, ?_, (normalizedRightCdfBranch hAc hc1).inverse_apply hx⟩
  have hm := (normalizedRightCdfBranch hAc hc1).apply_mem hx
  rwa [normalizedRightCdf_apply_left, normalizedRightCdf_apply_right hAc hc1] at hm

lemma continuous_normalizedLeft_potential {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Continuous (fun z => ∫ u in (0 : ℝ)..1,
      Real.log |z - (normalizedLeftCdfBranch hAc hc1).inverse u|) :=
  CD005Quantile.continuous_raw_potential_plate
    (normalizedLeftQuantileSpec hAc hc1) hAc.le
    (normalizedLeft_inverse_zero hAc hc1) (normalizedLeft_inverse_one hAc hc1)
    (normalizedLeft_onto hAc hc1)

lemma continuous_normalizedRight_potential {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Continuous (fun z => ∫ u in (0 : ℝ)..1,
      Real.log |z - (normalizedRightCdfBranch hAc hc1).inverse u|) :=
  CD005Quantile.continuous_raw_potential_plate
    (normalizedRightQuantileSpec hAc hc1) (by norm_num)
    (normalizedRight_inverse_zero hAc hc1) (normalizedLeft_inverse_one' hAc hc1)
    (normalizedRight_onto hAc hc1)

lemma continuous_leftLogPotential {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Continuous (leftLogPotential A c) := by
  have hraw := continuous_normalizedLeft_potential hAc hc1
  have hid : (fun z => leftLogPotential A c z / leftPlateMass A c) = fun z =>
      ∫ u in (0 : ℝ)..1, Real.log |z - (normalizedLeftCdfBranch hAc hc1).inverse u| := by
    funext z
    exact (normalizedLeft_quantile_log_integral hAc hc1).symm
  rw [← hid] at hraw
  have hmul := hraw.mul_const (leftPlateMass A c)
  have hcancel : (fun z => leftLogPotential A c z / leftPlateMass A c * leftPlateMass A c) =
      leftLogPotential A c := by
    funext z
    exact div_mul_cancel₀ _ (leftPlateMass_pos hAc hc1).ne'
  rw [hcancel] at hmul
  exact hmul

lemma continuous_rightLogPotential {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Continuous (rightLogPotential A c) := by
  have hraw := continuous_normalizedRight_potential hAc hc1
  have hid : (fun z => rightLogPotential A c z / rightPlateMass A c) = fun z =>
      ∫ u in (0 : ℝ)..1, Real.log |z - (normalizedRightCdfBranch hAc hc1).inverse u| := by
    funext z
    exact (normalizedRight_quantile_log_integral hAc hc1).symm
  rw [← hid] at hraw
  have hmul := hraw.mul_const (rightPlateMass A c)
  have hcancel : (fun z => rightLogPotential A c z / rightPlateMass A c * rightPlateMass A c) =
      rightLogPotential A c := by
    funext z
    exact div_mul_cancel₀ _ (rightPlateMass_pos hAc hc1).ne'
  rw [hcancel] at hmul
  exact hmul

lemma logPotential_eq_globalLogPotential {A c z : ℝ} :
    logPotential A c z = globalLogPotential A c z := by
  dsimp [logPotential, globalLogPotential, leftLogPotential, rightLogPotential]
  congr 1 <;> apply intervalIntegral.integral_congr <;> intro x hx <;> ring

lemma continuous_globalLogPotential {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Continuous (globalLogPotential A c) :=
  (continuous_leftLogPotential hAc hc1).add (continuous_rightLogPotential hAc hc1)

lemma continuous_logPotential {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Continuous (logPotential A c) := by
  have h := continuous_globalLogPotential hAc hc1
  apply h.congr
  intro z
  exact logPotential_eq_globalLogPotential.symm

/-- Only equilibrium plate constancy remains for the genuine PotentialSpec. -/
theorem potentialSpec_logPotential_of_plateConstants {A c R : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R)
    (hplate_right : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      logPotential A c t = logPotential A c 1)
    (hplate_left : ∀ t ∈ Set.Icc A c,
      logPotential A c t = logPotential A c c) :
    PotentialSpec A c R (logPotential A c) :=
  potentialSpec_logPotential (cauchyTransformIdentity hAc hc1) hR1
    (continuous_logPotential hAc hc1).continuousOn
    (continuous_logPotential hAc hc1).continuousOn hplate_right hplate_left

end CD005Condenser

#print axioms CD005Condenser.continuous_leftLogPotential
#print axioms CD005Condenser.continuous_rightLogPotential
#print axioms CD005Condenser.continuous_logPotential
#print axioms CD005Condenser.potentialSpec_logPotential_of_plateConstants
