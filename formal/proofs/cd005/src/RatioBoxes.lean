import GridBoxes
import C0Certificate
import UniformNSignsFinish
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 400000
set_option maxHeartbeats 2000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar
open CD005Interval

def cbLo575 : QBox := ratBox (-575) 10
def cbHi568 : QBox := ratBox (-568) 10
def cbRatioL : QBox := ratBox (-1043) 200
def cbRatioU : QBox := ratBox (-1033) 200

def AG0 : QBox := (ACell0Box.1, ACell3Box.2)
def AG1 : QBox := (ACell4Box.1, ACell7Box.2)
def AG2 : QBox := (ACell8Box.1, ACell11Box.2)
def AG3 : QBox := (ACell12Box.1, ACell15Box.2)

/-! ### Rational comparison helpers for fixed-point boxes -/

lemma qval_le_rat {a p q : Int} (hq : 0 < q) (h : a * q ≤ p * SCALE) :
    qval a ≤ (p : ℝ) / (q : ℝ) := by
  unfold qval RSCALE
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hS : (0 : ℝ) < (SCALE : ℝ) := by exact_mod_cast SCALE_pos
  rw [div_le_div_iff₀ hS hqR]
  have h' : (a : ℝ) * (q : ℝ) ≤ (p : ℝ) * (SCALE : ℝ) := by exact_mod_cast h
  simpa using h'

lemma rat_le_qval {a p q : Int} (hq : 0 < q) (h : p * SCALE ≤ a * q) :
    (p : ℝ) / (q : ℝ) ≤ qval a := by
  unfold qval RSCALE
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hS : (0 : ℝ) < (SCALE : ℝ) := by exact_mod_cast SCALE_pos
  rw [div_le_div_iff₀ hqR hS]
  have h' : (p : ℝ) * (SCALE : ℝ) ≤ (a : ℝ) * (q : ℝ) := by exact_mod_cast h
  simpa [mul_comm] using h'

lemma Sound.widen {a b : QBox} {x : ℝ} (h : Sound b x)
    (hl : a.1 ≤ b.1) (hu : b.2 ≤ a.2) : Sound a x :=
  ⟨(qval_mono_int hl).trans h.1, h.2.trans (qval_mono_int hu)⟩

/-! ### Group soundness of the four Abar boxes -/


lemma AG0_sound {s : ℝ}
    (hs : s ∈ Icc ((42400 : ℝ) / 1600000) ((42404 : ℝ) / 1600000)) :
    Sound AG0 (Abar s) := by
  by_cases h1 : s ≤ ((42401 : ℝ) / 1600000)
  · exact Sound.widen (ACell0Box_sound ⟨hs.1, h1⟩) (by decide +kernel) (by decide +kernel)
  · have h1' : ((42401 : ℝ) / 1600000) ≤ s := le_of_not_ge h1
    by_cases h2 : s ≤ ((42402 : ℝ) / 1600000)
    · exact Sound.widen (ACell1Box_sound ⟨h1', h2⟩) (by decide +kernel) (by decide +kernel)
    · have h2' : ((42402 : ℝ) / 1600000) ≤ s := le_of_not_ge h2
      by_cases h3 : s ≤ ((42403 : ℝ) / 1600000)
      · exact Sound.widen (ACell2Box_sound ⟨h2', h3⟩) (by decide +kernel) (by decide +kernel)
      · have h3' : ((42403 : ℝ) / 1600000) ≤ s := le_of_not_ge h3
        exact Sound.widen (ACell3Box_sound ⟨h3', hs.2⟩) (by decide +kernel) (by decide +kernel)


lemma AG1_sound {s : ℝ}
    (hs : s ∈ Icc ((42404 : ℝ) / 1600000) ((42408 : ℝ) / 1600000)) :
    Sound AG1 (Abar s) := by
  by_cases h1 : s ≤ ((42405 : ℝ) / 1600000)
  · exact Sound.widen (ACell4Box_sound ⟨hs.1, h1⟩) (by decide +kernel) (by decide +kernel)
  · have h1' : ((42405 : ℝ) / 1600000) ≤ s := le_of_not_ge h1
    by_cases h2 : s ≤ ((42406 : ℝ) / 1600000)
    · exact Sound.widen (ACell5Box_sound ⟨h1', h2⟩) (by decide +kernel) (by decide +kernel)
    · have h2' : ((42406 : ℝ) / 1600000) ≤ s := le_of_not_ge h2
      by_cases h3 : s ≤ ((42407 : ℝ) / 1600000)
      · exact Sound.widen (ACell6Box_sound ⟨h2', h3⟩) (by decide +kernel) (by decide +kernel)
      · have h3' : ((42407 : ℝ) / 1600000) ≤ s := le_of_not_ge h3
        exact Sound.widen (ACell7Box_sound ⟨h3', hs.2⟩) (by decide +kernel) (by decide +kernel)


lemma AG2_sound {s : ℝ}
    (hs : s ∈ Icc ((42408 : ℝ) / 1600000) ((42412 : ℝ) / 1600000)) :
    Sound AG2 (Abar s) := by
  by_cases h1 : s ≤ ((42409 : ℝ) / 1600000)
  · exact Sound.widen (ACell8Box_sound ⟨hs.1, h1⟩) (by decide +kernel) (by decide +kernel)
  · have h1' : ((42409 : ℝ) / 1600000) ≤ s := le_of_not_ge h1
    by_cases h2 : s ≤ ((42410 : ℝ) / 1600000)
    · exact Sound.widen (ACell9Box_sound ⟨h1', h2⟩) (by decide +kernel) (by decide +kernel)
    · have h2' : ((42410 : ℝ) / 1600000) ≤ s := le_of_not_ge h2
      by_cases h3 : s ≤ ((42411 : ℝ) / 1600000)
      · exact Sound.widen (ACell10Box_sound ⟨h2', h3⟩) (by decide +kernel) (by decide +kernel)
      · have h3' : ((42411 : ℝ) / 1600000) ≤ s := le_of_not_ge h3
        exact Sound.widen (ACell11Box_sound ⟨h3', hs.2⟩) (by decide +kernel) (by decide +kernel)


lemma AG3_sound {s : ℝ}
    (hs : s ∈ Icc ((42412 : ℝ) / 1600000) ((42416 : ℝ) / 1600000)) :
    Sound AG3 (Abar s) := by
  by_cases h1 : s ≤ ((42413 : ℝ) / 1600000)
  · exact Sound.widen (ACell12Box_sound ⟨hs.1, h1⟩) (by decide +kernel) (by decide +kernel)
  · have h1' : ((42413 : ℝ) / 1600000) ≤ s := le_of_not_ge h1
    by_cases h2 : s ≤ ((42414 : ℝ) / 1600000)
    · exact Sound.widen (ACell13Box_sound ⟨h1', h2⟩) (by decide +kernel) (by decide +kernel)
    · have h2' : ((42414 : ℝ) / 1600000) ≤ s := le_of_not_ge h2
      by_cases h3 : s ≤ ((42415 : ℝ) / 1600000)
      · exact Sound.widen (ACell14Box_sound ⟨h2', h3⟩) (by decide +kernel) (by decide +kernel)
      · have h3' : ((42415 : ℝ) / 1600000) ≤ s := le_of_not_ge h3
        exact Sound.widen (ACell15Box_sound ⟨h3', hs.2⟩) (by decide +kernel) (by decide +kernel)


/-! ### Transfer lemmas: box soundness to sign and scalar bounds -/

lemma nperiod_neg_568_of_sound {Ab : QBox} {s : ℝ}
    (hs : s ∈ Icc sLo sHi) (hA : Sound Ab (Abar s))
    (hca : SCALE ≤ cbHi568.1 - Ab.2)
    (hsign : (NAffineBox 64 cbHi568 Ab RWindowBox).2 < 0) :
    Nperiod (ratio (-568) 10) s < 0 := by
  have hc : Sound cbHi568 (ratio (-568) 10) := by
    simpa [cbHi568, ratio] using (ratBox_sound (p := -568) (q := 10) (by norm_num))
  have hAcoarse := Abar_window_coarse hs
  have hAlt : Abar s < ratio (-568) 10 := by
    norm_num [ratio]
    linarith [hAcoarse.2]
  have hcneg : ratio (-568) 10 < -1 := by norm_num [ratio]
  have hRtwo : (2 : ℝ) ≤ Rbar s := (Rbar_window_lower hs).le
  have hQ : 1 ≤ qval cbHi568.1 - qval Ab.2 := by
    rw [← qval_sub, ← qval_scale]
    exact qval_mono hca
  have hsnd : Sound (NAffineBox 64 cbHi568 Ab RWindowBox) (Nperiod (ratio (-568) 10) s) :=
    NAffineBox_sound_of_box (N := 64) (by norm_num) hc hA (RWindowBox_sound hs)
      hAlt hcneg hRtwo hQ
  exact Nperiod_neg_of_affine hsnd hsign

lemma is_ge_568_of_sound {Ab : QBox} {s : ℝ}
    (hs : s ∈ Icc sLo sHi) (hA : Sound Ab (Abar s))
    (hca : SCALE ≤ cbHi568.1 - Ab.2)
    (hbound : (44827056174 : Int) * SCALE ≤ (ITotalBox 64 cbHi568 Ab).1 * 10000000000) :
    (44827056174 : ℝ) / 10000000000 ≤ Is (ratio (-568) 10) s := by
  have hc : Sound cbHi568 (ratio (-568) 10) := by
    simpa [cbHi568, ratio] using (ratBox_sound (p := -568) (q := 10) (by norm_num))
  have hAcoarse := Abar_window_coarse hs
  have hAlt : Abar s < ratio (-568) 10 := by
    norm_num [ratio]
    linarith [hAcoarse.2]
  have hcneg : ratio (-568) 10 < -1 := by norm_num [ratio]
  have hQ : 1 ≤ qval cbHi568.1 - qval Ab.2 := by
    rw [← qval_sub, ← qval_scale]
    exact qval_mono hca
  have hIs := Is_bounds (N := 64) (by norm_num) hc hA hAlt hcneg
    (fun j hj θ hθ => Qreal_ge_one hc hA hcneg hQ θ)
  have hIs1 : qval (ITotalBox 64 cbHi568 Ab).1 ≤ Is (ratio (-568) 10) s := by
    simpa [ITotalBox] using hIs.1
  have hnum : (44827056174 : ℝ) / 10000000000 ≤ qval (ITotalBox 64 cbHi568 Ab).1 :=
    rat_le_qval (by norm_num) hbound
  exact le_trans hnum hIs1

lemma is_le_575_of_sound {Ab : QBox} {s : ℝ}
    (hs : s ∈ Icc sLo sHi) (hA : Sound Ab (Abar s))
    (hca : SCALE ≤ cbLo575.1 - Ab.2)
    (hbound : (ITotalBox 64 cbLo575 Ab).2 * 10000000000 ≤ (45613667381 : Int) * SCALE) :
    Is (ratio (-575) 10) s ≤ (45613667381 : ℝ) / 10000000000 := by
  have hc : Sound cbLo575 (ratio (-575) 10) := by
    simpa [cbLo575, ratio] using (ratBox_sound (p := -575) (q := 10) (by norm_num))
  have hAcoarse := Abar_window_coarse hs
  have hAlt : Abar s < ratio (-575) 10 := by
    norm_num [ratio]
    linarith [hAcoarse.2]
  have hcneg : ratio (-575) 10 < -1 := by norm_num [ratio]
  have hQ : 1 ≤ qval cbLo575.1 - qval Ab.2 := by
    rw [← qval_sub, ← qval_scale]
    exact qval_mono hca
  have hIs := Is_bounds (N := 64) (by norm_num) hc hA hAlt hcneg
    (fun j hj θ hθ => Qreal_ge_one hc hA hcneg hQ θ)
  have hIs2 : Is (ratio (-575) 10) s ≤ qval (ITotalBox 64 cbLo575 Ab).2 := by
    simpa [ITotalBox] using hIs.2
  have hnum : qval (ITotalBox 64 cbLo575 Ab).2 ≤ (45613667381 : ℝ) / 10000000000 :=
    qval_le_rat (by norm_num) hbound
  exact le_trans hIs2 hnum


lemma Nperiod_neg_G0 {s : ℝ}
    (hs : s ∈ Icc ((42400 : ℝ) / 1600000) ((42404 : ℝ) / 1600000)) :
    Nperiod (ratio (-568) 10) s < 0 := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have := hs.1; have hlo : (42400 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42400 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42404 : ℝ) / 1600000 := hs.2
      have hcmp : (42404 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG0 (Abar s) := AG0_sound hs
  have hca : SCALE ≤ cbHi568.1 - AG0.2 := by decide +kernel
  have hsign : (NAffineBox 64 cbHi568 AG0 RWindowBox).2 < 0 := by decide +kernel
  exact nperiod_neg_568_of_sound hwin hA hca hsign

lemma Is_ge_G0 {s : ℝ}
    (hs : s ∈ Icc ((42400 : ℝ) / 1600000) ((42404 : ℝ) / 1600000)) :
    (44827056174 : ℝ) / 10000000000 ≤ Is (ratio (-568) 10) s := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have hlo : (42400 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42400 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42404 : ℝ) / 1600000 := hs.2
      have hcmp : (42404 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG0 (Abar s) := AG0_sound hs
  have hca : SCALE ≤ cbHi568.1 - AG0.2 := by decide +kernel
  have hbound : (44827056174 : Int) * SCALE ≤ (ITotalBox 64 cbHi568 AG0).1 * 10000000000 := by decide +kernel
  exact is_ge_568_of_sound hwin hA hca hbound

lemma Is_le_G0 {s : ℝ}
    (hs : s ∈ Icc ((42400 : ℝ) / 1600000) ((42404 : ℝ) / 1600000)) :
    Is (ratio (-575) 10) s ≤ (45613667381 : ℝ) / 10000000000 := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have hlo : (42400 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42400 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42404 : ℝ) / 1600000 := hs.2
      have hcmp : (42404 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG0 (Abar s) := AG0_sound hs
  have hca : SCALE ≤ cbLo575.1 - AG0.2 := by decide +kernel
  have hbound : (ITotalBox 64 cbLo575 AG0).2 * 10000000000 ≤ (45613667381 : Int) * SCALE := by decide +kernel
  exact is_le_575_of_sound hwin hA hca hbound


lemma Nperiod_neg_G1 {s : ℝ}
    (hs : s ∈ Icc ((42404 : ℝ) / 1600000) ((42408 : ℝ) / 1600000)) :
    Nperiod (ratio (-568) 10) s < 0 := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have := hs.1; have hlo : (42404 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42404 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42408 : ℝ) / 1600000 := hs.2
      have hcmp : (42408 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG1 (Abar s) := AG1_sound hs
  have hca : SCALE ≤ cbHi568.1 - AG1.2 := by decide +kernel
  have hsign : (NAffineBox 64 cbHi568 AG1 RWindowBox).2 < 0 := by decide +kernel
  exact nperiod_neg_568_of_sound hwin hA hca hsign

lemma Is_ge_G1 {s : ℝ}
    (hs : s ∈ Icc ((42404 : ℝ) / 1600000) ((42408 : ℝ) / 1600000)) :
    (44827056174 : ℝ) / 10000000000 ≤ Is (ratio (-568) 10) s := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have hlo : (42404 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42404 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42408 : ℝ) / 1600000 := hs.2
      have hcmp : (42408 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG1 (Abar s) := AG1_sound hs
  have hca : SCALE ≤ cbHi568.1 - AG1.2 := by decide +kernel
  have hbound : (44827056174 : Int) * SCALE ≤ (ITotalBox 64 cbHi568 AG1).1 * 10000000000 := by decide +kernel
  exact is_ge_568_of_sound hwin hA hca hbound

lemma Is_le_G1 {s : ℝ}
    (hs : s ∈ Icc ((42404 : ℝ) / 1600000) ((42408 : ℝ) / 1600000)) :
    Is (ratio (-575) 10) s ≤ (45613667381 : ℝ) / 10000000000 := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have hlo : (42404 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42404 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42408 : ℝ) / 1600000 := hs.2
      have hcmp : (42408 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG1 (Abar s) := AG1_sound hs
  have hca : SCALE ≤ cbLo575.1 - AG1.2 := by decide +kernel
  have hbound : (ITotalBox 64 cbLo575 AG1).2 * 10000000000 ≤ (45613667381 : Int) * SCALE := by decide +kernel
  exact is_le_575_of_sound hwin hA hca hbound


lemma Nperiod_neg_G2 {s : ℝ}
    (hs : s ∈ Icc ((42408 : ℝ) / 1600000) ((42412 : ℝ) / 1600000)) :
    Nperiod (ratio (-568) 10) s < 0 := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have := hs.1; have hlo : (42408 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42408 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42412 : ℝ) / 1600000 := hs.2
      have hcmp : (42412 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG2 (Abar s) := AG2_sound hs
  have hca : SCALE ≤ cbHi568.1 - AG2.2 := by decide +kernel
  have hsign : (NAffineBox 64 cbHi568 AG2 RWindowBox).2 < 0 := by decide +kernel
  exact nperiod_neg_568_of_sound hwin hA hca hsign

lemma Is_ge_G2 {s : ℝ}
    (hs : s ∈ Icc ((42408 : ℝ) / 1600000) ((42412 : ℝ) / 1600000)) :
    (44827056174 : ℝ) / 10000000000 ≤ Is (ratio (-568) 10) s := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have hlo : (42408 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42408 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42412 : ℝ) / 1600000 := hs.2
      have hcmp : (42412 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG2 (Abar s) := AG2_sound hs
  have hca : SCALE ≤ cbHi568.1 - AG2.2 := by decide +kernel
  have hbound : (44827056174 : Int) * SCALE ≤ (ITotalBox 64 cbHi568 AG2).1 * 10000000000 := by decide +kernel
  exact is_ge_568_of_sound hwin hA hca hbound

lemma Is_le_G2 {s : ℝ}
    (hs : s ∈ Icc ((42408 : ℝ) / 1600000) ((42412 : ℝ) / 1600000)) :
    Is (ratio (-575) 10) s ≤ (45613667381 : ℝ) / 10000000000 := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have hlo : (42408 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42408 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42412 : ℝ) / 1600000 := hs.2
      have hcmp : (42412 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG2 (Abar s) := AG2_sound hs
  have hca : SCALE ≤ cbLo575.1 - AG2.2 := by decide +kernel
  have hbound : (ITotalBox 64 cbLo575 AG2).2 * 10000000000 ≤ (45613667381 : Int) * SCALE := by decide +kernel
  exact is_le_575_of_sound hwin hA hca hbound


lemma Nperiod_neg_G3 {s : ℝ}
    (hs : s ∈ Icc ((42412 : ℝ) / 1600000) ((42416 : ℝ) / 1600000)) :
    Nperiod (ratio (-568) 10) s < 0 := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have := hs.1; have hlo : (42412 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42412 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42416 : ℝ) / 1600000 := hs.2
      have hcmp : (42416 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG3 (Abar s) := AG3_sound hs
  have hca : SCALE ≤ cbHi568.1 - AG3.2 := by decide +kernel
  have hsign : (NAffineBox 64 cbHi568 AG3 RWindowBox).2 < 0 := by decide +kernel
  exact nperiod_neg_568_of_sound hwin hA hca hsign

lemma Is_ge_G3 {s : ℝ}
    (hs : s ∈ Icc ((42412 : ℝ) / 1600000) ((42416 : ℝ) / 1600000)) :
    (44827056174 : ℝ) / 10000000000 ≤ Is (ratio (-568) 10) s := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have hlo : (42412 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42412 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42416 : ℝ) / 1600000 := hs.2
      have hcmp : (42416 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG3 (Abar s) := AG3_sound hs
  have hca : SCALE ≤ cbHi568.1 - AG3.2 := by decide +kernel
  have hbound : (44827056174 : Int) * SCALE ≤ (ITotalBox 64 cbHi568 AG3).1 * 10000000000 := by decide +kernel
  exact is_ge_568_of_sound hwin hA hca hbound

lemma Is_le_G3 {s : ℝ}
    (hs : s ∈ Icc ((42412 : ℝ) / 1600000) ((42416 : ℝ) / 1600000)) :
    Is (ratio (-575) 10) s ≤ (45613667381 : ℝ) / 10000000000 := by
  have hwin : s ∈ Icc sLo sHi := by
    constructor
    · have h : sLo = (42400 : ℝ) / 1600000 := by norm_num [sLo]
      rw [h]; have hlo : (42412 : ℝ) / 1600000 ≤ s := hs.1
      have hcmp : (42400 : ℝ) / 1600000 ≤ (42412 : ℝ) / 1600000 := by norm_num
      linarith
    · have h : sHi = (42416 : ℝ) / 1600000 := by norm_num [sHi]
      rw [h]; have hhi : s ≤ (42416 : ℝ) / 1600000 := hs.2
      have hcmp : (42416 : ℝ) / 1600000 ≤ (42416 : ℝ) / 1600000 := by norm_num
      linarith
  have hA : Sound AG3 (Abar s) := AG3_sound hs
  have hca : SCALE ≤ cbLo575.1 - AG3.2 := by decide +kernel
  have hbound : (ITotalBox 64 cbLo575 AG3).2 * 10000000000 ≤ (45613667381 : Int) * SCALE := by decide +kernel
  exact is_le_575_of_sound hwin hA hca hbound


/-! ### Uniform bounds over the whole window -/

lemma Nperiod_neg_568 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    Nperiod (ratio (-568) 10) s < 0 := by
  by_cases h0 : s ≤ (42404 : ℝ) / 1600000
  · have hlo : (42400 : ℝ) / 1600000 = sLo := by norm_num [sLo]
    exact Nperiod_neg_G0 ⟨by rw [hlo]; exact hs.1, h0⟩
  · have h0' : (42404 : ℝ) / 1600000 ≤ s := le_of_not_ge h0
    by_cases h1 : s ≤ (42408 : ℝ) / 1600000
    · exact Nperiod_neg_G1 ⟨h0', h1⟩
    · have h1' : (42408 : ℝ) / 1600000 ≤ s := le_of_not_ge h1
      by_cases h2 : s ≤ (42412 : ℝ) / 1600000
      · exact Nperiod_neg_G2 ⟨h1', h2⟩
      · have h2' : (42412 : ℝ) / 1600000 ≤ s := le_of_not_ge h2
        have hhi : (42416 : ℝ) / 1600000 = sHi := by norm_num [sHi]
        exact Nperiod_neg_G3 ⟨h2', by rw [hhi]; exact hs.2⟩

lemma Is_ge_568 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    (44827056174 : ℝ) / 10000000000 ≤ Is (ratio (-568) 10) s := by
  by_cases h0 : s ≤ (42404 : ℝ) / 1600000
  · have hlo : (42400 : ℝ) / 1600000 = sLo := by norm_num [sLo]
    exact Is_ge_G0 ⟨by rw [hlo]; exact hs.1, h0⟩
  · have h0' : (42404 : ℝ) / 1600000 ≤ s := le_of_not_ge h0
    by_cases h1 : s ≤ (42408 : ℝ) / 1600000
    · exact Is_ge_G1 ⟨h0', h1⟩
    · have h1' : (42408 : ℝ) / 1600000 ≤ s := le_of_not_ge h1
      by_cases h2 : s ≤ (42412 : ℝ) / 1600000
      · exact Is_ge_G2 ⟨h1', h2⟩
      · have h2' : (42412 : ℝ) / 1600000 ≤ s := le_of_not_ge h2
        have hhi : (42416 : ℝ) / 1600000 = sHi := by norm_num [sHi]
        exact Is_ge_G3 ⟨h2', by rw [hhi]; exact hs.2⟩

lemma Is_le_575 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    Is (ratio (-575) 10) s ≤ (45613667381 : ℝ) / 10000000000 := by
  by_cases h0 : s ≤ (42404 : ℝ) / 1600000
  · have hlo : (42400 : ℝ) / 1600000 = sLo := by norm_num [sLo]
    exact Is_le_G0 ⟨by rw [hlo]; exact hs.1, h0⟩
  · have h0' : (42404 : ℝ) / 1600000 ≤ s := le_of_not_ge h0
    by_cases h1 : s ≤ (42408 : ℝ) / 1600000
    · exact Is_le_G1 ⟨h0', h1⟩
    · have h1' : (42408 : ℝ) / 1600000 ≤ s := le_of_not_ge h1
      by_cases h2 : s ≤ (42412 : ℝ) / 1600000
      · exact Is_le_G2 ⟨h1', h2⟩
      · have h2' : (42412 : ℝ) / 1600000 ≤ s := le_of_not_ge h2
        have hhi : (42416 : ℝ) / 1600000 = sHi := by norm_num [sHi]
        exact Is_le_G3 ⟨h2', by rw [hhi]; exact hs.2⟩


/-! ### BranchStar localization and scalar interval -/

lemma branchStar_gt_575 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ratio (-575) 10 < branchStar s := by
  obtain ⟨hmem, hroot⟩ := branchStar_spec hs
  have hpos : 0 < Nperiod (ratio (-575) 10) s := windowStarLeft_pos hs
  rcases lt_trichotomy (branchStar s) (ratio (-575) 10) with hlt | heq | hgt
  · linarith [hmem.1]
  · rw [heq] at hroot
    linarith
  · exact hgt

lemma branchStar_lt_568 {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    branchStar s < ratio (-568) 10 := by
  have hop := window_mem_open hs
  have hR1 : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  have hAcoarse := Abar_window_coarse hs
  have hanti := strictAntiOn_Nperiod_of_nd (s := s) hs
    (a := ratio (-575) 10) (b := ratio (-566) 10)
    (by norm_num [ratio])
    (by norm_num [ratio]; linarith [hAcoarse.2])
    (by norm_num [ratio])
    hR1
    (fun x hx => windowStarDeriv_neg hs x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  obtain ⟨hmem, hroot⟩ := branchStar_spec hs
  have hmem568 : ratio (-568) 10 ∈ Icc (ratio (-575) 10) (ratio (-566) 10) := by
    constructor <;> norm_num [ratio]
  have hN := Nperiod_neg_568 hs
  by_contra hnot
  have hle : ratio (-568) 10 ≤ branchStar s := le_of_not_gt hnot
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hN
    linarith
  · have hlt' := hanti hmem568 hmem hlt
    linarith

lemma Is_branchStar_interval {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    (44827056174 : ℝ) / 10000000000 ≤ Is (branchStar s) s ∧
      Is (branchStar s) s ≤ (45613667381 : ℝ) / 10000000000 := by
  have hAcoarse := Abar_window_coarse hs
  have hAb575 : Abar s < ratio (-575) 10 := by
    norm_num [ratio]
    linarith [hAcoarse.2]
  have hAb568 : Abar s < ratio (-568) 10 := by
    norm_num [ratio]
    linarith [hAcoarse.2]
  have h575star : ratio (-575) 10 < branchStar s := branchStar_gt_575 hs
  have hstar568 : branchStar s < ratio (-568) 10 := branchStar_lt_568 hs
  have hstar_c0 : branchStar s < c0Fun s := lt_trans (branch_order hs).2.1 (branch_order hs).2.2
  have hmin_c0 : branchMin s < c0Fun s := (branch_order hs).2.2
  have hc0_le : c0Fun s < -1 := (c0Fun_spec hs).2.1
  have hc0_big : ratio (-575) 10 < c0Fun s := by
    have h := (c0Fun_mem_bracket hs).1
    have hratio : ratio (-55) 10 = (-(55 : ℝ)) / 10 := rfl
    norm_num [ratio] at h ⊢
    linarith
  have h568_c0 : ratio (-568) 10 < c0Fun s := by
    have h := (c0Fun_mem_bracket hs).1
    norm_num [ratio] at h ⊢
    linarith
  have hanti := Is_strictAnti_Icc_Abar_c0 hs
  have h1 : Is (branchStar s) s < Is (ratio (-575) 10) s := by
    apply hanti
    · exact ⟨le_of_lt hAb575, le_of_lt hc0_big⟩
    · exact ⟨le_of_lt ((branch_order hs).1), le_of_lt hstar_c0⟩
    · exact h575star
  have h2 : Is (ratio (-568) 10) s < Is (branchStar s) s := by
    apply hanti
    · exact ⟨le_of_lt ((branch_order hs).1), le_of_lt hstar_c0⟩
    · exact ⟨le_of_lt hAb568, le_of_lt h568_c0⟩
    · exact hstar568
  have hge := Is_ge_568 hs
  have hle := Is_le_575 hs
  exact ⟨le_trans hge (le_of_lt h2), le_trans (le_of_lt h1) hle⟩

/-! ### c0Fun localization and scalar interval -/

lemma pval128_sound_of_box {cb : QBox} {s c : ℝ}
    (hs : s ∈ Icc sLo sHi) (hc : Sound cb c)
    (hca : SCALE ≤ cb.1 - AWindowBox.2)
    (hAlt : Abar s < c) (hcneg : c < -1) :
    Sound (PvalBox 128 cb AWindowBox RWindowBox) (Pval c s) := by
  apply PvalBox_sound (N := 128) (by norm_num) hc (AWindowBox_sound hs) (RWindowBox_sound hs)
     hAlt hcneg (by have h := Rbar_window_lower hs; linarith)
  intro j hj θ hθ
  have hQ : 1 ≤ qval cb.1 - qval AWindowBox.2 := by
    rw [← qval_sub, ← qval_scale]
    exact qval_mono hca
  exact Qreal_ge_one hc (AWindowBox_sound hs) hcneg hQ θ

lemma PvalL_pos {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    0 < Pval (ratio (-1043) 200) s := by
  have hc : Sound cbRatioL (ratio (-1043) 200) := by
    simpa [cbRatioL, ratio] using (ratBox_sound (p := -1043) (q := 200) (by norm_num))
  have hAcoarse := Abar_window_coarse hs
  have hAlt : Abar s < ratio (-1043) 200 := by
    norm_num [ratio]
    linarith [hAcoarse.2]
  have hcneg : ratio (-1043) 200 < -1 := by norm_num [ratio]
  have hca : SCALE ≤ cbRatioL.1 - AWindowBox.2 := by decide +kernel
  have hS := pval128_sound_of_box hs hc hca hAlt hcneg
  have hpos : 0 < (PvalBox 128 cbRatioL AWindowBox RWindowBox).1 := by decide +kernel
  exact (qval_gt_of_int hpos).trans_le hS.1

lemma PvalU_neg {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    Pval (ratio (-1033) 200) s < 0 := by
  have hc : Sound cbRatioU (ratio (-1033) 200) := by
    simpa [cbRatioU, ratio] using (ratBox_sound (p := -1033) (q := 200) (by norm_num))
  have hAcoarse := Abar_window_coarse hs
  have hAlt : Abar s < ratio (-1033) 200 := by
    norm_num [ratio]
    linarith [hAcoarse.2]
  have hcneg : ratio (-1033) 200 < -1 := by norm_num [ratio]
  have hca : SCALE ≤ cbRatioU.1 - AWindowBox.2 := by decide +kernel
  have hS := pval128_sound_of_box hs hc hca hAlt hcneg
  have hneg : (PvalBox 128 cbRatioU AWindowBox RWindowBox).2 < 0 := by decide +kernel
  exact hS.2.trans_lt (qval_lt_of_int hneg)

lemma c0Fun_mem_ratio_window {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    ratio (-1043) 200 < c0Fun s ∧ c0Fun s < ratio (-1033) 200 := by
  obtain ⟨hA0, hc0, hP0⟩ := c0Fun_spec hs
  have hAcoarse := Abar_window_coarse hs
  have hAL : Abar s < ratio (-1043) 200 := by
    norm_num [ratio]; linarith [hAcoarse.2]
  have hAU : Abar s < ratio (-1033) 200 := by
    norm_num [ratio]; linarith [hAcoarse.2]
  have hPL := PvalL_pos hs
  have hPU := PvalU_neg hs
  constructor
  · rcases lt_trichotomy (c0Fun s) (ratio (-1043) 200) with hlt | heq | hgt
    · have h := Pval_strictAnti s hs hA0 (by norm_num [ratio] : ratio (-1043) 200 < -1) hlt
      rw [hP0] at h
      linarith
    · rw [heq] at hP0
      linarith
    · exact hgt
  · rcases lt_trichotomy (c0Fun s) (ratio (-1033) 200) with hlt | heq | hgt
    · exact hlt
    · rw [heq] at hP0
      linarith
    · have h := Pval_strictAnti s hs hAU hc0 hgt
      rw [hP0] at h
      linarith

lemma Js_strictAnti_Icc {s a b : ℝ} (hs : s ∈ Icc sLo sHi)
    (hAa : Abar s < a) (hb1 : b < -1) :
    StrictAntiOn (fun c : ℝ => Js c s) (Icc a b) := by
  have hop := window_mem_open hs
  have hR : 1 < Rbar s := one_lt_Rbar hop.1 hop.2
  have hcont : ContinuousOn (fun z : ℝ => Js z s) (Icc a b) := by
    intro c hc
    have hAc : Abar s < c := lt_of_lt_of_le hAa hc.1
    have hc1 : c < -1 := lt_of_le_of_lt hc.2 hb1
    exact (hasDerivAt_Js' c s hAc hc1 hR).continuousAt.continuousWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun c => JsDeriv c s)
    (convex_Icc a b) hcont ?_ ?_
  · intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
    have hAx : Abar s < x := lt_trans hAa hx'.1
    have hx1 : x < -1 := lt_trans hx'.2 hb1
    exact (hasDerivAt_Js' x s hAx hx1 hR).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
    have hAx : Abar s < x := lt_trans hAa hx'.1
    have hx1 : x < -1 := lt_trans hx'.2 hb1
    exact JsDeriv_neg x s hAx hx1 hR

lemma Is_c0Fun_interval {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    (5094014022 : ℝ) / 10000000000 ≤ Is (c0Fun s) s ∧
      Is (c0Fun s) s ≤ (5156705660 : ℝ) / 10000000000 := by
  obtain ⟨hL, hU⟩ := c0Fun_mem_ratio_window hs
  have hAcoarse := Abar_window_coarse hs
  have hAL : Abar s < ratio (-1043) 200 := by norm_num [ratio]; linarith [hAcoarse.2]
  have hAU : Abar s < ratio (-1033) 200 := by norm_num [ratio]; linarith [hAcoarse.2]
  have hRtwo : (2 : ℝ) ≤ Rbar s := (Rbar_window_lower hs).le
  have hcL : Sound cbRatioL (ratio (-1043) 200) := by
    simpa [cbRatioL, ratio] using (ratBox_sound (p := -1043) (q := 200) (by norm_num))
  have hcU : Sound cbRatioU (ratio (-1033) 200) := by
    simpa [cbRatioU, ratio] using (ratBox_sound (p := -1033) (q := 200) (by norm_num))
  have hJL := Js_cos_bounds_of_domain (N := 64) (by norm_num) hcL
    (AWindowBox_sound hs) (RWindowBox_sound hs) hAL (by norm_num [ratio] : ratio (-1043) 200 < -1) hRtwo
  have hJU := Js_cos_bounds_of_domain (N := 64) (by norm_num) hcU
    (AWindowBox_sound hs) (RWindowBox_sound hs) hAU (by norm_num [ratio] : ratio (-1033) 200 < -1) hRtwo
  have hnumU : (5094014022 : ℝ) / 10000000000 ≤
      qval (JcosTotalBox 64 cbRatioU AWindowBox RWindowBox).1 :=
    rat_le_qval (by norm_num) (by decide +kernel)
  have hnumL : qval (JcosTotalBox 64 cbRatioL AWindowBox RWindowBox).2 ≤
      (5156705660 : ℝ) / 10000000000 :=
    qval_le_rat (by norm_num) (by decide +kernel)
  have hanti := Js_strictAnti_Icc (s := s) (a := ratio (-1043) 200) (b := ratio (-1033) 200)
    hs hAL (by norm_num [ratio] : ratio (-1033) 200 < -1)
  have hLU : ratio (-1043) 200 < ratio (-1033) 200 := by norm_num [ratio]
  have hmemc0 : c0Fun s ∈ Icc (ratio (-1043) 200) (ratio (-1033) 200) :=
    ⟨le_of_lt hL, le_of_lt hU⟩
  have hmemL : ratio (-1043) 200 ∈ Icc (ratio (-1043) 200) (ratio (-1033) 200) :=
    ⟨le_rfl, le_of_lt hLU⟩
  have hmemU : ratio (-1033) 200 ∈ Icc (ratio (-1043) 200) (ratio (-1033) 200) :=
    ⟨le_of_lt hLU, le_rfl⟩
  have hUc0 : Js (ratio (-1033) 200) s < Js (c0Fun s) s :=
    hanti hmemc0 hmemU hU
  have hc0L : Js (c0Fun s) s < Js (ratio (-1043) 200) s :=
    hanti hmemL hmemc0 hL
  have hlow : (5094014022 : ℝ) / 10000000000 ≤ Js (c0Fun s) s :=
    le_trans (le_trans hnumU hJU.1) (le_of_lt hUc0)
  have hup : Js (c0Fun s) s ≤ (5156705660 : ℝ) / 10000000000 :=
    le_trans (le_of_lt hc0L) (le_trans hJL.2 hnumL)
  rw [Is_c0Fun_eq_Js hs]
  exact ⟨hlow, hup⟩

/-! ### The ObligationRatio theorem -/

theorem obligationRatio_branchStar_c0Fun : ObligationRatio branchStar c0Fun := by
  intro s hs _hH
  exact ⟨(Is_branchStar_interval hs).1, (Is_branchStar_interval hs).2,
    (Is_c0Fun_interval hs).1, (Is_c0Fun_interval hs).2⟩

theorem concreteWindow_of_crossing
    (hcross : ObligationCrossing branchStar c0Fun) : ConcreteWindow :=
  concreteWindow_of_uniformNSigns_cross_ratio uniformNSigns hcross obligationRatio_branchStar_c0Fun

end CD005Scalar
