import WindowBoxes
import IntervalRoot
import RootAnalysis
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

abbrev ratio (p q : Int) : ℝ := (p : ℝ) / q

def cbStarWL : QBox := ratBox (-575) 10
def cbStarWR : QBox := ratBox (-566) 10
def cbStarW : QBox := ((ratBox (-575) 10).1, (ratBox (-566) 10).2)
def cbMinWL : QBox := ratBox (-133) 10
def cbMinWR : QBox := ratBox (-126) 10
def cbMinW : QBox := ((ratBox (-133) 10).1, (ratBox (-126) 10).2)
def cbI (p q r t : Int) : QBox := ((ratBox p q).1, (ratBox r t).2)

lemma cbStarWL_sound : Sound cbStarWL (ratio (-575) 10) := by
  simpa [cbStarWL, ratio] using (ratBox_sound (p := -575) (q := 10) (by norm_num [ratio]))

lemma cbStarWR_sound : Sound cbStarWR (ratio (-566) 10) := by
  simpa [cbStarWR, ratio] using (ratBox_sound (p := -566) (q := 10) (by norm_num [ratio]))

lemma cbMinWL_sound : Sound cbMinWL (ratio (-133) 10) := by
  simpa [cbMinWL, ratio] using (ratBox_sound (p := -133) (q := 10) (by norm_num [ratio]))

lemma cbMinWR_sound : Sound cbMinWR (ratio (-126) 10) := by
  simpa [cbMinWR, ratio] using (ratBox_sound (p := -126) (q := 10) (by norm_num [ratio]))

lemma cbI_sound {p q r t : Int} {c : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hc : c ∈ Set.Icc (ratio p q) (ratio r t)) : Sound (cbI p q r t) c := by
  exact sound_ratBox_Icc hq ht hc

lemma certNAffineWindow {cb : QBox} {s l u c : ℝ} (hbox : Sound cb c)
    (hc : c ∈ Set.Icc l u) (hs : s ∈ Set.Icc sLo sHi) (hl : -60 < l) (hu : u < -1)
    (hca : SCALE ≤ cb.1 - AWindowBox.2) :
    Sound (NAffineBox 64 cb AWindowBox RWindowBox) (Nperiod c s) := by
  apply NAffineBox_sound_of_box (by norm_num [ratio]) hbox (AWindowBox_sound hs) (RWindowBox_sound hs)
  · obtain ⟨_, hA⟩ := Abar_window_coarse hs
    linarith [hc.1]
  · linarith [hc.2]
  · have hR := Rbar_window_lower hs
    linarith
  · rw [← qval_sub, ← qval_scale]
    exact qval_mono hca

lemma certNdWindow {cb : QBox} {s l u c : ℝ} (hbox : Sound cb c)
    (hc : c ∈ Set.Icc l u) (hs : s ∈ Set.Icc sLo sHi) (hl : -60 < l) (hu : u < -1)
    (hca : SCALE ≤ cb.1 - AWindowBox.2) :
    Sound (NdAffineBox 64 cb AWindowBox RWindowBox) (Nderiv c s) := by
  apply NdAffineBox_sound_of_box (by norm_num [ratio]) hbox (AWindowBox_sound hs) (RWindowBox_sound hs)
  · obtain ⟨_, hA⟩ := Abar_window_coarse hs
    linarith [hc.1]
  · linarith [hc.2]
  · have hR := Rbar_window_lower hs
    linarith
  · rw [← qval_sub, ← qval_scale]
    exact qval_mono hca

lemma certNdWindow32 {cb : QBox} {s l u c : ℝ} (hbox : Sound cb c)
    (hc : c ∈ Set.Icc l u) (hs : s ∈ Set.Icc sLo sHi) (hl : -60 < l) (hu : u < -1)
    (hca : SCALE ≤ cb.1 - AWindowBox.2) :
    Sound (NdAffineBox 32 cb AWindowBox RWindowBox) (Nderiv c s) := by
  apply NdAffineBox_sound_of_box (by norm_num [ratio]) hbox (AWindowBox_sound hs) (RWindowBox_sound hs)
  · obtain ⟨_, hA⟩ := Abar_window_coarse hs
    linarith [hc.1]
  · linarith [hc.2]
  · have hR := Rbar_window_lower hs
    linarith
  · rw [← qval_sub, ← qval_scale]
    exact qval_mono hca

lemma windowStarLeft_pos {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    0 < Nperiod (ratio (-575) 10) s := by
  have hbox : Sound cbStarWL (ratio (-575) 10) := cbStarWL_sound
  have hca : SCALE ≤ cbStarWL.1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NAffineBox 64 cbStarWL AWindowBox RWindowBox) (Nperiod (ratio (-575) 10) s) :=
    certNAffineWindow (cb := cbStarWL) (s := s) (l := ratio (-575) 10) (u := ratio (-575) 10) (c := ratio (-575) 10)
      hbox (by norm_num [ratio]) hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : 0 < (NAffineBox 64 cbStarWL AWindowBox RWindowBox).1 := by
    decide +kernel
  exact Nperiod_pos_of_affine hcert hsign

lemma windowStarRight_neg {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    Nperiod (ratio (-566) 10) s < 0 := by
  have hbox : Sound cbStarWR (ratio (-566) 10) := cbStarWR_sound
  have hca : SCALE ≤ cbStarWR.1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NAffineBox 64 cbStarWR AWindowBox RWindowBox) (Nperiod (ratio (-566) 10) s) :=
    certNAffineWindow (cb := cbStarWR) (s := s) (l := ratio (-566) 10) (u := ratio (-566) 10) (c := ratio (-566) 10)
      hbox (by norm_num [ratio]) hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign :  (NAffineBox 64 cbStarWR AWindowBox RWindowBox).2 < 0 := by
    decide +kernel
  exact Nperiod_neg_of_affine hcert hsign

lemma windowMinLeft_neg {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    Nperiod (ratio (-133) 10) s < 0 := by
  have hbox : Sound cbMinWL (ratio (-133) 10) := cbMinWL_sound
  have hca : SCALE ≤ cbMinWL.1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NAffineBox 64 cbMinWL AWindowBox RWindowBox) (Nperiod (ratio (-133) 10) s) :=
    certNAffineWindow (cb := cbMinWL) (s := s) (l := ratio (-133) 10) (u := ratio (-133) 10) (c := ratio (-133) 10)
      hbox (by norm_num [ratio]) hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign :  (NAffineBox 64 cbMinWL AWindowBox RWindowBox).2 < 0 := by
    decide +kernel
  exact Nperiod_neg_of_affine hcert hsign

lemma windowMinRight_pos {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    0 < Nperiod (ratio (-126) 10) s := by
  have hbox : Sound cbMinWR (ratio (-126) 10) := cbMinWR_sound
  have hca : SCALE ≤ cbMinWR.1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NAffineBox 64 cbMinWR AWindowBox RWindowBox) (Nperiod (ratio (-126) 10) s) :=
    certNAffineWindow (cb := cbMinWR) (s := s) (l := ratio (-126) 10) (u := ratio (-126) 10) (c := ratio (-126) 10)
      hbox (by norm_num [ratio]) hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : 0 < (NAffineBox 64 cbMinWR AWindowBox RWindowBox).1 := by
    decide +kernel
  exact Nperiod_pos_of_affine hcert hsign

lemma windowCell0_deriv_neg {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-575) 10) (ratio (-574) 10)) : Nderiv c s < 0 := by
  have hbox : Sound (cbI (-575) 10 (-574) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-575) 10 (-574) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-575) 10 (-574) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-575) 10 (-574) 10)) (s := s) (l := ratio (-575) 10) (u := ratio (-574) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : (NdAffineBox 32 (cbI (-575) 10 (-574) 10) AWindowBox RWindowBox).2 < 0 := by
    decide +kernel
  exact Nderiv_neg_of_affine hcert hsign

lemma windowCell1_deriv_neg {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-574) 10) (ratio (-573) 10)) : Nderiv c s < 0 := by
  have hbox : Sound (cbI (-574) 10 (-573) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-574) 10 (-573) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-574) 10 (-573) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-574) 10 (-573) 10)) (s := s) (l := ratio (-574) 10) (u := ratio (-573) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : (NdAffineBox 32 (cbI (-574) 10 (-573) 10) AWindowBox RWindowBox).2 < 0 := by
    decide +kernel
  exact Nderiv_neg_of_affine hcert hsign

lemma windowCell2_deriv_neg {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-573) 10) (ratio (-572) 10)) : Nderiv c s < 0 := by
  have hbox : Sound (cbI (-573) 10 (-572) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-573) 10 (-572) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-573) 10 (-572) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-573) 10 (-572) 10)) (s := s) (l := ratio (-573) 10) (u := ratio (-572) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : (NdAffineBox 32 (cbI (-573) 10 (-572) 10) AWindowBox RWindowBox).2 < 0 := by
    decide +kernel
  exact Nderiv_neg_of_affine hcert hsign

lemma windowCell3_deriv_neg {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-572) 10) (ratio (-571) 10)) : Nderiv c s < 0 := by
  have hbox : Sound (cbI (-572) 10 (-571) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-572) 10 (-571) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-572) 10 (-571) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-572) 10 (-571) 10)) (s := s) (l := ratio (-572) 10) (u := ratio (-571) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : (NdAffineBox 32 (cbI (-572) 10 (-571) 10) AWindowBox RWindowBox).2 < 0 := by
    decide +kernel
  exact Nderiv_neg_of_affine hcert hsign

lemma windowCell4_deriv_neg {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-571) 10) (ratio (-570) 10)) : Nderiv c s < 0 := by
  have hbox : Sound (cbI (-571) 10 (-570) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-571) 10 (-570) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-571) 10 (-570) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-571) 10 (-570) 10)) (s := s) (l := ratio (-571) 10) (u := ratio (-570) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : (NdAffineBox 32 (cbI (-571) 10 (-570) 10) AWindowBox RWindowBox).2 < 0 := by
    decide +kernel
  exact Nderiv_neg_of_affine hcert hsign

lemma windowCell5_deriv_neg {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-570) 10) (ratio (-569) 10)) : Nderiv c s < 0 := by
  have hbox : Sound (cbI (-570) 10 (-569) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-570) 10 (-569) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-570) 10 (-569) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-570) 10 (-569) 10)) (s := s) (l := ratio (-570) 10) (u := ratio (-569) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : (NdAffineBox 32 (cbI (-570) 10 (-569) 10) AWindowBox RWindowBox).2 < 0 := by
    decide +kernel
  exact Nderiv_neg_of_affine hcert hsign

lemma windowCell6_deriv_neg {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-569) 10) (ratio (-568) 10)) : Nderiv c s < 0 := by
  have hbox : Sound (cbI (-569) 10 (-568) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-569) 10 (-568) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-569) 10 (-568) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-569) 10 (-568) 10)) (s := s) (l := ratio (-569) 10) (u := ratio (-568) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : (NdAffineBox 32 (cbI (-569) 10 (-568) 10) AWindowBox RWindowBox).2 < 0 := by
    decide +kernel
  exact Nderiv_neg_of_affine hcert hsign

lemma windowCell7_deriv_neg {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-568) 10) (ratio (-567) 10)) : Nderiv c s < 0 := by
  have hbox : Sound (cbI (-568) 10 (-567) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-568) 10 (-567) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-568) 10 (-567) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-568) 10 (-567) 10)) (s := s) (l := ratio (-568) 10) (u := ratio (-567) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : (NdAffineBox 32 (cbI (-568) 10 (-567) 10) AWindowBox RWindowBox).2 < 0 := by
    decide +kernel
  exact Nderiv_neg_of_affine hcert hsign

lemma windowCell8_deriv_neg {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-567) 10) (ratio (-566) 10)) : Nderiv c s < 0 := by
  have hbox : Sound (cbI (-567) 10 (-566) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-567) 10 (-566) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-567) 10 (-566) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-567) 10 (-566) 10)) (s := s) (l := ratio (-567) 10) (u := ratio (-566) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : (NdAffineBox 32 (cbI (-567) 10 (-566) 10) AWindowBox RWindowBox).2 < 0 := by
    decide +kernel
  exact Nderiv_neg_of_affine hcert hsign

lemma windowCell9_deriv_pos {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-133) 10) (ratio (-132) 10)) : 0 < Nderiv c s := by
  have hbox : Sound (cbI (-133) 10 (-132) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-133) 10 (-132) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-133) 10 (-132) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-133) 10 (-132) 10)) (s := s) (l := ratio (-133) 10) (u := ratio (-132) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : 0 < (NdAffineBox 32 (cbI (-133) 10 (-132) 10) AWindowBox RWindowBox).1 := by
    decide +kernel
  exact Nderiv_pos_of_affine hcert hsign

lemma windowCell10_deriv_pos {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-132) 10) (ratio (-131) 10)) : 0 < Nderiv c s := by
  have hbox : Sound (cbI (-132) 10 (-131) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-132) 10 (-131) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-132) 10 (-131) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-132) 10 (-131) 10)) (s := s) (l := ratio (-132) 10) (u := ratio (-131) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : 0 < (NdAffineBox 32 (cbI (-132) 10 (-131) 10) AWindowBox RWindowBox).1 := by
    decide +kernel
  exact Nderiv_pos_of_affine hcert hsign

lemma windowCell11_deriv_pos {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-131) 10) (ratio (-130) 10)) : 0 < Nderiv c s := by
  have hbox : Sound (cbI (-131) 10 (-130) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-131) 10 (-130) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-131) 10 (-130) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-131) 10 (-130) 10)) (s := s) (l := ratio (-131) 10) (u := ratio (-130) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : 0 < (NdAffineBox 32 (cbI (-131) 10 (-130) 10) AWindowBox RWindowBox).1 := by
    decide +kernel
  exact Nderiv_pos_of_affine hcert hsign

lemma windowCell12_deriv_pos {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-130) 10) (ratio (-129) 10)) : 0 < Nderiv c s := by
  have hbox : Sound (cbI (-130) 10 (-129) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-130) 10 (-129) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-130) 10 (-129) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-130) 10 (-129) 10)) (s := s) (l := ratio (-130) 10) (u := ratio (-129) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : 0 < (NdAffineBox 32 (cbI (-130) 10 (-129) 10) AWindowBox RWindowBox).1 := by
    decide +kernel
  exact Nderiv_pos_of_affine hcert hsign

lemma windowCell13_deriv_pos {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-129) 10) (ratio (-128) 10)) : 0 < Nderiv c s := by
  have hbox : Sound (cbI (-129) 10 (-128) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-129) 10 (-128) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-129) 10 (-128) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-129) 10 (-128) 10)) (s := s) (l := ratio (-129) 10) (u := ratio (-128) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : 0 < (NdAffineBox 32 (cbI (-129) 10 (-128) 10) AWindowBox RWindowBox).1 := by
    decide +kernel
  exact Nderiv_pos_of_affine hcert hsign

lemma windowCell14_deriv_pos {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-128) 10) (ratio (-127) 10)) : 0 < Nderiv c s := by
  have hbox : Sound (cbI (-128) 10 (-127) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-128) 10 (-127) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-128) 10 (-127) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-128) 10 (-127) 10)) (s := s) (l := ratio (-128) 10) (u := ratio (-127) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : 0 < (NdAffineBox 32 (cbI (-128) 10 (-127) 10) AWindowBox RWindowBox).1 := by
    decide +kernel
  exact Nderiv_pos_of_affine hcert hsign

lemma windowCell15_deriv_pos {s c : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : c ∈ Set.Icc (ratio (-127) 10) (ratio (-126) 10)) : 0 < Nderiv c s := by
  have hbox : Sound (cbI (-127) 10 (-126) 10) c := cbI_sound (by norm_num [ratio]) (by norm_num [ratio]) hc
  have hca : SCALE ≤ (cbI (-127) 10 (-126) 10).1 - AWindowBox.2 := by decide +kernel
  have hcert : Sound (NdAffineBox 32 (cbI (-127) 10 (-126) 10) AWindowBox RWindowBox) (Nderiv c s) :=
    certNdWindow32 (cb := (cbI (-127) 10 (-126) 10)) (s := s) (l := ratio (-127) 10) (u := ratio (-126) 10) (c := c)
      hbox hc hs (by norm_num [ratio]) (by norm_num [ratio]) hca
  have hsign : 0 < (NdAffineBox 32 (cbI (-127) 10 (-126) 10) AWindowBox RWindowBox).1 := by
    decide +kernel
  exact Nderiv_pos_of_affine hcert hsign
lemma windowStarDeriv_neg {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    ∀ c ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10), Nderiv c s < 0 := by
  intro c hc
  have hcases : c ∈ Set.Icc (ratio (-575) 10) (ratio (-574) 10) ∨ c ∈ Set.Icc (ratio (-574) 10) (ratio (-573) 10) ∨ c ∈ Set.Icc (ratio (-573) 10) (ratio (-572) 10) ∨ c ∈ Set.Icc (ratio (-572) 10) (ratio (-571) 10) ∨ c ∈ Set.Icc (ratio (-571) 10) (ratio (-570) 10) ∨ c ∈ Set.Icc (ratio (-570) 10) (ratio (-569) 10) ∨ c ∈ Set.Icc (ratio (-569) 10) (ratio (-568) 10) ∨ c ∈ Set.Icc (ratio (-568) 10) (ratio (-567) 10) ∨ c ∈ Set.Icc (ratio (-567) 10) (ratio (-566) 10) := by
    by_cases h0 : c ≤ (ratio (-574) 10)
    · exact Or.inl ⟨hc.1, h0⟩
    by_cases h1 : c ≤ (ratio (-573) 10)
    · exact Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h1⟩)
    by_cases h2 : c ≤ (ratio (-572) 10)
    · exact Or.inr (Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h2⟩))
    by_cases h3 : c ≤ (ratio (-571) 10)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h3⟩)))
    by_cases h4 : c ≤ (ratio (-570) 10)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h4⟩))))
    by_cases h5 : c ≤ (ratio (-569) 10)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h5⟩)))))
    by_cases h6 : c ≤ (ratio (-568) 10)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h6⟩))))))
    by_cases h7 : c ≤ (ratio (-567) 10)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h7⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by norm_num [ratio] at *; linarith, hc.2⟩))))))))
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8
  · exact windowCell0_deriv_neg hs h0
  · exact windowCell1_deriv_neg hs h1
  · exact windowCell2_deriv_neg hs h2
  · exact windowCell3_deriv_neg hs h3
  · exact windowCell4_deriv_neg hs h4
  · exact windowCell5_deriv_neg hs h5
  · exact windowCell6_deriv_neg hs h6
  · exact windowCell7_deriv_neg hs h7
  · exact windowCell8_deriv_neg hs h8

lemma windowMinDeriv_pos {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    ∀ c ∈ Set.Icc (ratio (-133) 10) (ratio (-126) 10), 0 < Nderiv c s := by
  intro c hc
  have hcases : c ∈ Set.Icc (ratio (-133) 10) (ratio (-132) 10) ∨ c ∈ Set.Icc (ratio (-132) 10) (ratio (-131) 10) ∨ c ∈ Set.Icc (ratio (-131) 10) (ratio (-130) 10) ∨ c ∈ Set.Icc (ratio (-130) 10) (ratio (-129) 10) ∨ c ∈ Set.Icc (ratio (-129) 10) (ratio (-128) 10) ∨ c ∈ Set.Icc (ratio (-128) 10) (ratio (-127) 10) ∨ c ∈ Set.Icc (ratio (-127) 10) (ratio (-126) 10) := by
    by_cases h0 : c ≤ (ratio (-132) 10)
    · exact Or.inl ⟨hc.1, h0⟩
    by_cases h1 : c ≤ (ratio (-131) 10)
    · exact Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h1⟩)
    by_cases h2 : c ≤ (ratio (-130) 10)
    · exact Or.inr (Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h2⟩))
    by_cases h3 : c ≤ (ratio (-129) 10)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h3⟩)))
    by_cases h4 : c ≤ (ratio (-128) 10)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h4⟩))))
    by_cases h5 : c ≤ (ratio (-127) 10)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num [ratio] at *; linarith, h5⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by norm_num [ratio] at *; linarith, hc.2⟩))))))
  rcases hcases with h0|h1|h2|h3|h4|h5|h6
  · exact windowCell9_deriv_pos hs h0
  · exact windowCell10_deriv_pos hs h1
  · exact windowCell11_deriv_pos hs h2
  · exact windowCell12_deriv_pos hs h3
  · exact windowCell13_deriv_pos hs h4
  · exact windowCell14_deriv_pos hs h5
  · exact windowCell15_deriv_pos hs h6

lemma windowStarRoot {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    ∃! c : ℝ, c ∈ Set.Icc (ratio (-575) 10) (ratio (-566) 10) ∧ Nperiod c s = 0 := by
  apply existsUnique_eq_zero_of_hasDerivAt_neg (f' := fun c => Nderiv c s) (by norm_num [ratio])
  · intro x hx
    norm_num [ratio] at hx
    apply hasDerivAt_Nperiod x s
    · obtain ⟨_, hA⟩ := Abar_window_coarse hs
      linarith [hx.1]
    · linarith [hx.2]
    · have hR := Rbar_window_lower hs
      linarith
  · exact windowStarDeriv_neg hs
  · exact windowStarLeft_pos hs
  · exact windowStarRight_neg hs

lemma windowMinRoot {s : ℝ} (hs : s ∈ Set.Icc sLo sHi) :
    ∃! c : ℝ, c ∈ Set.Icc (ratio (-133) 10) (ratio (-126) 10) ∧ Nperiod c s = 0 := by
  apply existsUnique_eq_zero_of_hasDerivAt_pos (f' := fun c => Nderiv c s) (by norm_num [ratio])
  · intro x hx
    norm_num [ratio] at hx
    apply hasDerivAt_Nperiod x s
    · obtain ⟨_, hA⟩ := Abar_window_coarse hs
      linarith [hx.1]
    · linarith [hx.2]
    · have hR := Rbar_window_lower hs
      linarith
  · exact windowMinDeriv_pos hs
  · exact windowMinLeft_neg hs
  · exact windowMinRight_pos hs

end CD005Scalar