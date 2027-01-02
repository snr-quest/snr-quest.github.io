import IntervalRoot
import TightBoxes
import ConcreteJBoxes
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval

namespace CD005Scalar

def cbStarL : QBox := ratBox (-574) 10
def cbStarR : QBox := ratBox (-566) 10
def cbStar : QBox := ((ratBox (-574) 10).1, (ratBox (-566) 10).2)
def cbMinL : QBox := ratBox (-132) 10
def cbMinR : QBox := ratBox (-127) 10
def cbMin : QBox := ((ratBox (-132) 10).1, (ratBox (-127) 10).2)

lemma sound_ratBox_Icc {p q r t : Int} {c : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hc : c ∈ Set.Icc ((p : ℝ) / q) ((r : ℝ) / t)) :
    Sound ((ratBox p q).1, (ratBox r t).2) c := by
  constructor
  · exact (ratBox_sound hq).1.trans hc.1
  · exact hc.2.trans (ratBox_sound ht).2

lemma cbStarL_sound : Sound cbStarL (-57.4) := by
  have h := ratBox_sound (p := -574) (q := 10) (by norm_num)
  have hv : ((-574 : Int) : ℝ) / (10 : Int) = (-57.4 : ℝ) := by norm_num
  change Sound (ratBox (-574) 10) (-57.4)
  rw [← hv]
  exact h

lemma cbStarR_sound : Sound cbStarR (-56.6) := by
  have h := ratBox_sound (p := -566) (q := 10) (by norm_num)
  have hv : ((-566 : Int) : ℝ) / (10 : Int) = (-56.6 : ℝ) := by norm_num
  change Sound (ratBox (-566) 10) (-56.6)
  rw [← hv]
  exact h

lemma cbMinL_sound : Sound cbMinL (-13.2) := by
  have h := ratBox_sound (p := -132) (q := 10) (by norm_num)
  have hv : ((-132 : Int) : ℝ) / (10 : Int) = (-13.2 : ℝ) := by norm_num
  change Sound (ratBox (-132) 10) (-13.2)
  rw [← hv]
  exact h

lemma cbMinR_sound : Sound cbMinR (-12.7) := by
  have h := ratBox_sound (p := -127) (q := 10) (by norm_num)
  have hv : ((-127 : Int) : ℝ) / (10 : Int) = (-12.7 : ℝ) := by norm_num
  change Sound (ratBox (-127) 10) (-12.7)
  rw [← hv]
  exact h

lemma cbStar_sound {c : ℝ} (hc : c ∈ Set.Icc (-57.4) (-56.6)) : Sound cbStar c := by
  apply sound_ratBox_Icc (p := -574) (q := 10) (r := -566) (t := 10) (by norm_num) (by norm_num)
  norm_num at hc ⊢
  exact hc

lemma cbMin_sound {c : ℝ} (hc : c ∈ Set.Icc (-13.2) (-12.7)) : Sound cbMin c := by
  apply sound_ratBox_Icc (p := -132) (q := 10) (r := -127) (t := 10) (by norm_num) (by norm_num)
  norm_num at hc ⊢
  exact hc

lemma certNAffine {cb : QBox} {l u c : ℝ} (hbox : Sound cb c)
    (hc : c ∈ Set.Icc l u) (hl : -60 < l) (hu : u < -1)
    (hca : SCALE ≤ cb.1 - ATightBox.2) :
    Sound (NAffineBox 64 cb ATightBox RTightBox) (Nperiod c sLo) := by
  apply NAffineBox_sound_of_box (by norm_num) hbox ATightBox_sound RTightBox_sound
  · obtain ⟨_, hA, _, _⟩ := Abar_Rbar_sLo_bounds
    linarith [hc.1]
  · linarith [hc.2]
  · obtain ⟨_, _, hR, _⟩ := Abar_Rbar_sLo_bounds
    linarith
  · rw [← qval_sub, ← qval_scale]
    exact qval_mono hca

lemma certNdAffine {cb : QBox} {l u c : ℝ} (hbox : Sound cb c)
    (hc : c ∈ Set.Icc l u) (hl : -60 < l) (hu : u < -1)
    (hca : SCALE ≤ cb.1 - ATightBox.2) :
    Sound (NdAffineBox 64 cb ATightBox RTightBox) (Nderiv c sLo) := by
  apply NdAffineBox_sound_of_box (by norm_num) hbox ATightBox_sound RTightBox_sound
  · obtain ⟨_, hA, _, _⟩ := Abar_Rbar_sLo_bounds
    linarith [hc.1]
  · linarith [hc.2]
  · obtain ⟨_, _, hR, _⟩ := Abar_Rbar_sLo_bounds
    linarith
  · rw [← qval_sub, ← qval_scale]
    exact qval_mono hca

lemma starLeft_pos : 0 < Nperiod (-57.4) sLo := by
  apply Nperiod_pos_of_affine (certNAffine (cb := cbStarL) (l := -57.4) (u := -57.4)
    cbStarL_sound (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
  decide +kernel

lemma starRight_neg : Nperiod (-56.6) sLo < 0 := by
  apply Nperiod_neg_of_affine (certNAffine (cb := cbStarR) (l := -56.6) (u := -56.6)
    cbStarR_sound (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
  decide +kernel

lemma starBracket_deriv_neg : ∀ c ∈ Set.Icc (-57.4) (-56.6), Nderiv c sLo < 0 := by
  intro c hc
  apply Nderiv_neg_of_affine (certNdAffine (cb := cbStar) (l := -57.4) (u := -56.6)
    (cbStar_sound hc) hc (by norm_num) (by norm_num) (by decide +kernel))
  decide +kernel

lemma minLeft_neg : Nperiod (-13.2) sLo < 0 := by
  apply Nperiod_neg_of_affine (certNAffine (cb := cbMinL) (l := -13.2) (u := -13.2)
    cbMinL_sound (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
  decide +kernel

lemma minRight_pos : 0 < Nperiod (-12.7) sLo := by
  apply Nperiod_pos_of_affine (certNAffine (cb := cbMinR) (l := -12.7) (u := -12.7)
    cbMinR_sound (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
  decide +kernel

lemma minBracket_deriv_pos : ∀ c ∈ Set.Icc (-13.2) (-12.7), 0 < Nderiv c sLo := by
  intro c hc
  apply Nderiv_pos_of_affine (certNdAffine (cb := cbMin) (l := -13.2) (u := -12.7)
    (cbMin_sound hc) hc (by norm_num) (by norm_num) (by decide +kernel))
  decide +kernel

end CD005Scalar
