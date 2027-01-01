import GridNumeric
import TightBoxes
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

def sinGrid0Box : QBox := ((ratBox 83156069428 1000000000000).1, (ratBox 83156069456 1000000000000).2)
def cosGrid0Box : QBox := ((ratBox 996536536265 1000000000000).1, (ratBox 996536536269 1000000000000).2)

lemma sinGrid0Box_sound : Sound sinGrid0Box (Real.sin (π * ((42400 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_0_tight
  exact ⟨(ratBox_sound (p := 83156069428) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83156069456) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid0Box_sound : Sound cosGrid0Box (Real.cos (π * ((42400 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_0_tight
  exact ⟨(ratBox_sound (p := 996536536265) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996536536269) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid1Box : QBox := ((ratBox 83158026123 1000000000000).1, (ratBox 83158026151 1000000000000).2)
def cosGrid1Box : QBox := ((ratBox 996536372987 1000000000000).1, (ratBox 996536372990 1000000000000).2)

lemma sinGrid1Box_sound : Sound sinGrid1Box (Real.sin (π * ((42401 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_1_tight
  exact ⟨(ratBox_sound (p := 83158026123) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83158026151) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid1Box_sound : Sound cosGrid1Box (Real.cos (π * ((42401 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_1_tight
  exact ⟨(ratBox_sound (p := 996536372987) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996536372990) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid2Box : QBox := ((ratBox 83159982818 1000000000000).1, (ratBox 83159982845 1000000000000).2)
def cosGrid2Box : QBox := ((ratBox 996536209705 1000000000000).1, (ratBox 996536209708 1000000000000).2)

lemma sinGrid2Box_sound : Sound sinGrid2Box (Real.sin (π * ((42402 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_2_tight
  exact ⟨(ratBox_sound (p := 83159982818) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83159982845) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid2Box_sound : Sound cosGrid2Box (Real.cos (π * ((42402 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_2_tight
  exact ⟨(ratBox_sound (p := 996536209705) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996536209708) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid3Box : QBox := ((ratBox 83161939511 1000000000000).1, (ratBox 83161939540 1000000000000).2)
def cosGrid3Box : QBox := ((ratBox 996536046418 1000000000000).1, (ratBox 996536046422 1000000000000).2)

lemma sinGrid3Box_sound : Sound sinGrid3Box (Real.sin (π * ((42403 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_3_tight
  exact ⟨(ratBox_sound (p := 83161939511) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83161939540) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid3Box_sound : Sound cosGrid3Box (Real.cos (π * ((42403 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_3_tight
  exact ⟨(ratBox_sound (p := 996536046418) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996536046422) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid4Box : QBox := ((ratBox 83163896206 1000000000000).1, (ratBox 83163896234 1000000000000).2)
def cosGrid4Box : QBox := ((ratBox 996535883128 1000000000000).1, (ratBox 996535883132 1000000000000).2)

lemma sinGrid4Box_sound : Sound sinGrid4Box (Real.sin (π * ((42404 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_4_tight
  exact ⟨(ratBox_sound (p := 83163896206) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83163896234) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid4Box_sound : Sound cosGrid4Box (Real.cos (π * ((42404 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_4_tight
  exact ⟨(ratBox_sound (p := 996535883128) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996535883132) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid5Box : QBox := ((ratBox 83165852899 1000000000000).1, (ratBox 83165852928 1000000000000).2)
def cosGrid5Box : QBox := ((ratBox 996535719834 1000000000000).1, (ratBox 996535719838 1000000000000).2)

lemma sinGrid5Box_sound : Sound sinGrid5Box (Real.sin (π * ((42405 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_5_tight
  exact ⟨(ratBox_sound (p := 83165852899) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83165852928) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid5Box_sound : Sound cosGrid5Box (Real.cos (π * ((42405 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_5_tight
  exact ⟨(ratBox_sound (p := 996535719834) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996535719838) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid6Box : QBox := ((ratBox 83167809591 1000000000000).1, (ratBox 83167809620 1000000000000).2)
def cosGrid6Box : QBox := ((ratBox 996535556537 1000000000000).1, (ratBox 996535556540 1000000000000).2)

lemma sinGrid6Box_sound : Sound sinGrid6Box (Real.sin (π * ((42406 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_6_tight
  exact ⟨(ratBox_sound (p := 83167809591) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83167809620) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid6Box_sound : Sound cosGrid6Box (Real.cos (π * ((42406 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_6_tight
  exact ⟨(ratBox_sound (p := 996535556537) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996535556540) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid7Box : QBox := ((ratBox 83169766285 1000000000000).1, (ratBox 83169766313 1000000000000).2)
def cosGrid7Box : QBox := ((ratBox 996535393235 1000000000000).1, (ratBox 996535393239 1000000000000).2)

lemma sinGrid7Box_sound : Sound sinGrid7Box (Real.sin (π * ((42407 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_7_tight
  exact ⟨(ratBox_sound (p := 83169766285) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83169766313) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid7Box_sound : Sound cosGrid7Box (Real.cos (π * ((42407 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_7_tight
  exact ⟨(ratBox_sound (p := 996535393235) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996535393239) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid8Box : QBox := ((ratBox 83171722977 1000000000000).1, (ratBox 83171723006 1000000000000).2)
def cosGrid8Box : QBox := ((ratBox 996535229930 1000000000000).1, (ratBox 996535229933 1000000000000).2)

lemma sinGrid8Box_sound : Sound sinGrid8Box (Real.sin (π * ((42408 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_8_tight
  exact ⟨(ratBox_sound (p := 83171722977) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83171723006) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid8Box_sound : Sound cosGrid8Box (Real.cos (π * ((42408 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_8_tight
  exact ⟨(ratBox_sound (p := 996535229930) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996535229933) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid9Box : QBox := ((ratBox 83173679670 1000000000000).1, (ratBox 83173679698 1000000000000).2)
def cosGrid9Box : QBox := ((ratBox 996535066621 1000000000000).1, (ratBox 996535066624 1000000000000).2)

lemma sinGrid9Box_sound : Sound sinGrid9Box (Real.sin (π * ((42409 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_9_tight
  exact ⟨(ratBox_sound (p := 83173679670) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83173679698) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid9Box_sound : Sound cosGrid9Box (Real.cos (π * ((42409 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_9_tight
  exact ⟨(ratBox_sound (p := 996535066621) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996535066624) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid10Box : QBox := ((ratBox 83175636361 1000000000000).1, (ratBox 83175636390 1000000000000).2)
def cosGrid10Box : QBox := ((ratBox 996534903308 1000000000000).1, (ratBox 996534903311 1000000000000).2)

lemma sinGrid10Box_sound : Sound sinGrid10Box (Real.sin (π * ((42410 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_10_tight
  exact ⟨(ratBox_sound (p := 83175636361) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83175636390) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid10Box_sound : Sound cosGrid10Box (Real.cos (π * ((42410 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_10_tight
  exact ⟨(ratBox_sound (p := 996534903308) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996534903311) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid11Box : QBox := ((ratBox 83177593052 1000000000000).1, (ratBox 83177593081 1000000000000).2)
def cosGrid11Box : QBox := ((ratBox 996534739991 1000000000000).1, (ratBox 996534739994 1000000000000).2)

lemma sinGrid11Box_sound : Sound sinGrid11Box (Real.sin (π * ((42411 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_11_tight
  exact ⟨(ratBox_sound (p := 83177593052) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83177593081) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid11Box_sound : Sound cosGrid11Box (Real.cos (π * ((42411 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_11_tight
  exact ⟨(ratBox_sound (p := 996534739991) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996534739994) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid12Box : QBox := ((ratBox 83179549744 1000000000000).1, (ratBox 83179549772 1000000000000).2)
def cosGrid12Box : QBox := ((ratBox 996534576670 1000000000000).1, (ratBox 996534576673 1000000000000).2)

lemma sinGrid12Box_sound : Sound sinGrid12Box (Real.sin (π * ((42412 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_12_tight
  exact ⟨(ratBox_sound (p := 83179549744) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83179549772) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid12Box_sound : Sound cosGrid12Box (Real.cos (π * ((42412 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_12_tight
  exact ⟨(ratBox_sound (p := 996534576670) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996534576673) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid13Box : QBox := ((ratBox 83181506435 1000000000000).1, (ratBox 83181506464 1000000000000).2)
def cosGrid13Box : QBox := ((ratBox 996534413345 1000000000000).1, (ratBox 996534413349 1000000000000).2)

lemma sinGrid13Box_sound : Sound sinGrid13Box (Real.sin (π * ((42413 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_13_tight
  exact ⟨(ratBox_sound (p := 83181506435) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83181506464) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid13Box_sound : Sound cosGrid13Box (Real.cos (π * ((42413 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_13_tight
  exact ⟨(ratBox_sound (p := 996534413345) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996534413349) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid14Box : QBox := ((ratBox 83183463126 1000000000000).1, (ratBox 83183463154 1000000000000).2)
def cosGrid14Box : QBox := ((ratBox 996534250017 1000000000000).1, (ratBox 996534250020 1000000000000).2)

lemma sinGrid14Box_sound : Sound sinGrid14Box (Real.sin (π * ((42414 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_14_tight
  exact ⟨(ratBox_sound (p := 83183463126) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83183463154) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid14Box_sound : Sound cosGrid14Box (Real.cos (π * ((42414 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_14_tight
  exact ⟨(ratBox_sound (p := 996534250017) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996534250020) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid15Box : QBox := ((ratBox 83185419816 1000000000000).1, (ratBox 83185419845 1000000000000).2)
def cosGrid15Box : QBox := ((ratBox 996534086685 1000000000000).1, (ratBox 996534086688 1000000000000).2)

lemma sinGrid15Box_sound : Sound sinGrid15Box (Real.sin (π * ((42415 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_15_tight
  exact ⟨(ratBox_sound (p := 83185419816) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83185419845) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid15Box_sound : Sound cosGrid15Box (Real.cos (π * ((42415 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_15_tight
  exact ⟨(ratBox_sound (p := 996534086685) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996534086688) (q := 1000000000000) (by norm_num)).2⟩

def sinGrid16Box : QBox := ((ratBox 83187376506 1000000000000).1, (ratBox 83187376534 1000000000000).2)
def cosGrid16Box : QBox := ((ratBox 996533923349 1000000000000).1, (ratBox 996533923352 1000000000000).2)

lemma sinGrid16Box_sound : Sound sinGrid16Box (Real.sin (π * ((42416 : ℝ) / 1600000))) := by
  obtain ⟨h1, h2, _, _⟩ := sin_cos_grid_16_tight
  exact ⟨(ratBox_sound (p := 83187376506) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 83187376534) (q := 1000000000000) (by norm_num)).2⟩

lemma cosGrid16Box_sound : Sound cosGrid16Box (Real.cos (π * ((42416 : ℝ) / 1600000))) := by
  obtain ⟨_, _, h1, h2⟩ := sin_cos_grid_16_tight
  exact ⟨(ratBox_sound (p := 996533923349) (q := 1000000000000) (by norm_num)).1.trans h1,
    h2.trans (ratBox_sound (p := 996533923352) (q := 1000000000000) (by norm_num)).2⟩

lemma sin_cell_mono {a b s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hb : b ≤ 1 / 2) :
    Real.sin (π * a) ≤ Real.sin (π * s) ∧ Real.sin (π * s) ≤ Real.sin (π * b) := by
  have haπ : 0 ≤ π * a := mul_nonneg Real.pi_pos.le ha
  have hs0 : 0 ≤ s := ha.trans hs.1
  have hsπ : 0 ≤ π * s := mul_nonneg Real.pi_pos.le hs0
  have hargLo : π * a ≤ π * s := mul_le_mul_of_nonneg_left hs.1 Real.pi_pos.le
  have hargHi : π * s ≤ π * b := mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le
  have hbπ : π * b ≤ π / 2 := by
    have h := mul_le_mul_of_nonneg_left hb Real.pi_pos.le
    convert h using 1 <;> ring
  constructor
  · apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) _ hargLo
    exact hargHi.trans hbπ
  · apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hbπ hargHi

lemma cos_cell_mono {a b s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hb : b ≤ 1) :
    Real.cos (π * b) ≤ Real.cos (π * s) ∧ Real.cos (π * s) ≤ Real.cos (π * a) := by
  have haπ : 0 ≤ π * a := mul_nonneg Real.pi_pos.le ha
  have hs0 : 0 ≤ s := ha.trans hs.1
  have hsπ : 0 ≤ π * s := mul_nonneg Real.pi_pos.le hs0
  have hargLo : π * a ≤ π * s := mul_le_mul_of_nonneg_left hs.1 Real.pi_pos.le
  have hargHi : π * s ≤ π * b := mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le
  have hbπ : π * b ≤ π := by
    have h := mul_le_mul_of_nonneg_left hb Real.pi_pos.le
    simpa using h
  have hsπ' : π * s ≤ π := hargHi.trans hbπ
  constructor
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hsπ hbπ hargHi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi haπ hsπ' hargLo

lemma ABox_sound_of_trig {sinB cosB : QBox} {s : ℝ}
    (hsin : Sound sinB (Real.sin (π * s))) (hcos : Sound cosB (Real.cos (π * s)))
    (hpos : 0 < (boxMul sin8TightBox sinB).1) :
    Sound (boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosB))
      (boxInvPos (boxMul sin8TightBox sinB)))) (Abar s) := by
  have hden : Sound (boxMul sin8TightBox sinB) (Real.sin (π / 8) * Real.sin (π * s)) :=
    boxMul_sound sin8TightBox_sound hsin
  have hinv := boxInvPos_sound hden hpos
  have hcos' := boxMul_sound cos8TightBox_sound hcos
  have hnum := boxAdd_sound (boxConst_sound 1) hcos'
  have h := boxNeg_sound (boxMul_sound hnum hinv)
  unfold Abar
  simpa [div_eq_mul_inv, one_div] using h

lemma RBox_sound_of_trig {sinB cosB : QBox} {s : ℝ}
    (hsin : Sound sinB (Real.sin (π * s))) (hcos : Sound cosB (Real.cos (π * s)))
    (hpos : 0 < (boxMul sin8TightBox sinB).1) :
    Sound (boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosB))
      (boxInvPos (boxMul sin8TightBox sinB))) (Rbar s) := by
  have hden : Sound (boxMul sin8TightBox sinB) (Real.sin (π / 8) * Real.sin (π * s)) :=
    boxMul_sound sin8TightBox_sound hsin
  have hinv := boxInvPos_sound hden hpos
  have hcos' := boxMul_sound cos8TightBox_sound hcos
  have hnum := boxSub_sound (boxConst_sound 1) hcos'
  have h := boxMul_sound hnum hinv
  unfold Rbar
  simpa [div_eq_mul_inv, one_div] using h
def sinCell0Box : QBox := (sinGrid0Box.1, sinGrid1Box.2)
def cosCell0Box : QBox := (cosGrid1Box.1, cosGrid0Box.2)

lemma sinCell0Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42400 : ℝ) / 1600000) ((42401 : ℝ) / 1600000)) :
    Sound sinCell0Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42400 : ℝ) / 1600000) (b := (42401 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid0Box_sound.1.trans hlo, hhi.trans sinGrid1Box_sound.2⟩

lemma cosCell0Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42400 : ℝ) / 1600000) ((42401 : ℝ) / 1600000)) :
    Sound cosCell0Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42400 : ℝ) / 1600000) (b := (42401 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid1Box_sound.1.trans hlo, hhi.trans cosGrid0Box_sound.2⟩

def ACell0Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell0Box))
  (boxInvPos (boxMul sin8TightBox sinCell0Box)))
def RCell0Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell0Box))
  (boxInvPos (boxMul sin8TightBox sinCell0Box))

lemma ACell0Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42400 : ℝ) / 1600000) ((42401 : ℝ) / 1600000)) :
    Sound ACell0Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell0Box_sound hs) (cosCell0Box_sound hs) (by decide +kernel)

lemma RCell0Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42400 : ℝ) / 1600000) ((42401 : ℝ) / 1600000)) :
    Sound RCell0Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell0Box_sound hs) (cosCell0Box_sound hs) (by decide +kernel)

def sinCell1Box : QBox := (sinGrid1Box.1, sinGrid2Box.2)
def cosCell1Box : QBox := (cosGrid2Box.1, cosGrid1Box.2)

lemma sinCell1Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42401 : ℝ) / 1600000) ((42402 : ℝ) / 1600000)) :
    Sound sinCell1Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42401 : ℝ) / 1600000) (b := (42402 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid1Box_sound.1.trans hlo, hhi.trans sinGrid2Box_sound.2⟩

lemma cosCell1Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42401 : ℝ) / 1600000) ((42402 : ℝ) / 1600000)) :
    Sound cosCell1Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42401 : ℝ) / 1600000) (b := (42402 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid2Box_sound.1.trans hlo, hhi.trans cosGrid1Box_sound.2⟩

def ACell1Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell1Box))
  (boxInvPos (boxMul sin8TightBox sinCell1Box)))
def RCell1Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell1Box))
  (boxInvPos (boxMul sin8TightBox sinCell1Box))

lemma ACell1Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42401 : ℝ) / 1600000) ((42402 : ℝ) / 1600000)) :
    Sound ACell1Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell1Box_sound hs) (cosCell1Box_sound hs) (by decide +kernel)

lemma RCell1Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42401 : ℝ) / 1600000) ((42402 : ℝ) / 1600000)) :
    Sound RCell1Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell1Box_sound hs) (cosCell1Box_sound hs) (by decide +kernel)

def sinCell2Box : QBox := (sinGrid2Box.1, sinGrid3Box.2)
def cosCell2Box : QBox := (cosGrid3Box.1, cosGrid2Box.2)

lemma sinCell2Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42402 : ℝ) / 1600000) ((42403 : ℝ) / 1600000)) :
    Sound sinCell2Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42402 : ℝ) / 1600000) (b := (42403 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid2Box_sound.1.trans hlo, hhi.trans sinGrid3Box_sound.2⟩

lemma cosCell2Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42402 : ℝ) / 1600000) ((42403 : ℝ) / 1600000)) :
    Sound cosCell2Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42402 : ℝ) / 1600000) (b := (42403 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid3Box_sound.1.trans hlo, hhi.trans cosGrid2Box_sound.2⟩

def ACell2Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell2Box))
  (boxInvPos (boxMul sin8TightBox sinCell2Box)))
def RCell2Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell2Box))
  (boxInvPos (boxMul sin8TightBox sinCell2Box))

lemma ACell2Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42402 : ℝ) / 1600000) ((42403 : ℝ) / 1600000)) :
    Sound ACell2Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell2Box_sound hs) (cosCell2Box_sound hs) (by decide +kernel)

lemma RCell2Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42402 : ℝ) / 1600000) ((42403 : ℝ) / 1600000)) :
    Sound RCell2Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell2Box_sound hs) (cosCell2Box_sound hs) (by decide +kernel)

def sinCell3Box : QBox := (sinGrid3Box.1, sinGrid4Box.2)
def cosCell3Box : QBox := (cosGrid4Box.1, cosGrid3Box.2)

lemma sinCell3Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42403 : ℝ) / 1600000) ((42404 : ℝ) / 1600000)) :
    Sound sinCell3Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42403 : ℝ) / 1600000) (b := (42404 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid3Box_sound.1.trans hlo, hhi.trans sinGrid4Box_sound.2⟩

lemma cosCell3Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42403 : ℝ) / 1600000) ((42404 : ℝ) / 1600000)) :
    Sound cosCell3Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42403 : ℝ) / 1600000) (b := (42404 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid4Box_sound.1.trans hlo, hhi.trans cosGrid3Box_sound.2⟩

def ACell3Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell3Box))
  (boxInvPos (boxMul sin8TightBox sinCell3Box)))
def RCell3Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell3Box))
  (boxInvPos (boxMul sin8TightBox sinCell3Box))

lemma ACell3Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42403 : ℝ) / 1600000) ((42404 : ℝ) / 1600000)) :
    Sound ACell3Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell3Box_sound hs) (cosCell3Box_sound hs) (by decide +kernel)

lemma RCell3Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42403 : ℝ) / 1600000) ((42404 : ℝ) / 1600000)) :
    Sound RCell3Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell3Box_sound hs) (cosCell3Box_sound hs) (by decide +kernel)

def sinCell4Box : QBox := (sinGrid4Box.1, sinGrid5Box.2)
def cosCell4Box : QBox := (cosGrid5Box.1, cosGrid4Box.2)

lemma sinCell4Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42404 : ℝ) / 1600000) ((42405 : ℝ) / 1600000)) :
    Sound sinCell4Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42404 : ℝ) / 1600000) (b := (42405 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid4Box_sound.1.trans hlo, hhi.trans sinGrid5Box_sound.2⟩

lemma cosCell4Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42404 : ℝ) / 1600000) ((42405 : ℝ) / 1600000)) :
    Sound cosCell4Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42404 : ℝ) / 1600000) (b := (42405 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid5Box_sound.1.trans hlo, hhi.trans cosGrid4Box_sound.2⟩

def ACell4Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell4Box))
  (boxInvPos (boxMul sin8TightBox sinCell4Box)))
def RCell4Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell4Box))
  (boxInvPos (boxMul sin8TightBox sinCell4Box))

lemma ACell4Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42404 : ℝ) / 1600000) ((42405 : ℝ) / 1600000)) :
    Sound ACell4Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell4Box_sound hs) (cosCell4Box_sound hs) (by decide +kernel)

lemma RCell4Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42404 : ℝ) / 1600000) ((42405 : ℝ) / 1600000)) :
    Sound RCell4Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell4Box_sound hs) (cosCell4Box_sound hs) (by decide +kernel)

def sinCell5Box : QBox := (sinGrid5Box.1, sinGrid6Box.2)
def cosCell5Box : QBox := (cosGrid6Box.1, cosGrid5Box.2)

lemma sinCell5Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42405 : ℝ) / 1600000) ((42406 : ℝ) / 1600000)) :
    Sound sinCell5Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42405 : ℝ) / 1600000) (b := (42406 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid5Box_sound.1.trans hlo, hhi.trans sinGrid6Box_sound.2⟩

lemma cosCell5Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42405 : ℝ) / 1600000) ((42406 : ℝ) / 1600000)) :
    Sound cosCell5Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42405 : ℝ) / 1600000) (b := (42406 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid6Box_sound.1.trans hlo, hhi.trans cosGrid5Box_sound.2⟩

def ACell5Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell5Box))
  (boxInvPos (boxMul sin8TightBox sinCell5Box)))
def RCell5Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell5Box))
  (boxInvPos (boxMul sin8TightBox sinCell5Box))

lemma ACell5Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42405 : ℝ) / 1600000) ((42406 : ℝ) / 1600000)) :
    Sound ACell5Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell5Box_sound hs) (cosCell5Box_sound hs) (by decide +kernel)

lemma RCell5Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42405 : ℝ) / 1600000) ((42406 : ℝ) / 1600000)) :
    Sound RCell5Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell5Box_sound hs) (cosCell5Box_sound hs) (by decide +kernel)

def sinCell6Box : QBox := (sinGrid6Box.1, sinGrid7Box.2)
def cosCell6Box : QBox := (cosGrid7Box.1, cosGrid6Box.2)

lemma sinCell6Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42406 : ℝ) / 1600000) ((42407 : ℝ) / 1600000)) :
    Sound sinCell6Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42406 : ℝ) / 1600000) (b := (42407 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid6Box_sound.1.trans hlo, hhi.trans sinGrid7Box_sound.2⟩

lemma cosCell6Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42406 : ℝ) / 1600000) ((42407 : ℝ) / 1600000)) :
    Sound cosCell6Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42406 : ℝ) / 1600000) (b := (42407 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid7Box_sound.1.trans hlo, hhi.trans cosGrid6Box_sound.2⟩

def ACell6Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell6Box))
  (boxInvPos (boxMul sin8TightBox sinCell6Box)))
def RCell6Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell6Box))
  (boxInvPos (boxMul sin8TightBox sinCell6Box))

lemma ACell6Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42406 : ℝ) / 1600000) ((42407 : ℝ) / 1600000)) :
    Sound ACell6Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell6Box_sound hs) (cosCell6Box_sound hs) (by decide +kernel)

lemma RCell6Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42406 : ℝ) / 1600000) ((42407 : ℝ) / 1600000)) :
    Sound RCell6Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell6Box_sound hs) (cosCell6Box_sound hs) (by decide +kernel)

def sinCell7Box : QBox := (sinGrid7Box.1, sinGrid8Box.2)
def cosCell7Box : QBox := (cosGrid8Box.1, cosGrid7Box.2)

lemma sinCell7Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42407 : ℝ) / 1600000) ((42408 : ℝ) / 1600000)) :
    Sound sinCell7Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42407 : ℝ) / 1600000) (b := (42408 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid7Box_sound.1.trans hlo, hhi.trans sinGrid8Box_sound.2⟩

lemma cosCell7Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42407 : ℝ) / 1600000) ((42408 : ℝ) / 1600000)) :
    Sound cosCell7Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42407 : ℝ) / 1600000) (b := (42408 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid8Box_sound.1.trans hlo, hhi.trans cosGrid7Box_sound.2⟩

def ACell7Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell7Box))
  (boxInvPos (boxMul sin8TightBox sinCell7Box)))
def RCell7Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell7Box))
  (boxInvPos (boxMul sin8TightBox sinCell7Box))

lemma ACell7Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42407 : ℝ) / 1600000) ((42408 : ℝ) / 1600000)) :
    Sound ACell7Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell7Box_sound hs) (cosCell7Box_sound hs) (by decide +kernel)

lemma RCell7Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42407 : ℝ) / 1600000) ((42408 : ℝ) / 1600000)) :
    Sound RCell7Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell7Box_sound hs) (cosCell7Box_sound hs) (by decide +kernel)

def sinCell8Box : QBox := (sinGrid8Box.1, sinGrid9Box.2)
def cosCell8Box : QBox := (cosGrid9Box.1, cosGrid8Box.2)

lemma sinCell8Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42408 : ℝ) / 1600000) ((42409 : ℝ) / 1600000)) :
    Sound sinCell8Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42408 : ℝ) / 1600000) (b := (42409 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid8Box_sound.1.trans hlo, hhi.trans sinGrid9Box_sound.2⟩

lemma cosCell8Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42408 : ℝ) / 1600000) ((42409 : ℝ) / 1600000)) :
    Sound cosCell8Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42408 : ℝ) / 1600000) (b := (42409 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid9Box_sound.1.trans hlo, hhi.trans cosGrid8Box_sound.2⟩

def ACell8Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell8Box))
  (boxInvPos (boxMul sin8TightBox sinCell8Box)))
def RCell8Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell8Box))
  (boxInvPos (boxMul sin8TightBox sinCell8Box))

lemma ACell8Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42408 : ℝ) / 1600000) ((42409 : ℝ) / 1600000)) :
    Sound ACell8Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell8Box_sound hs) (cosCell8Box_sound hs) (by decide +kernel)

lemma RCell8Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42408 : ℝ) / 1600000) ((42409 : ℝ) / 1600000)) :
    Sound RCell8Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell8Box_sound hs) (cosCell8Box_sound hs) (by decide +kernel)

def sinCell9Box : QBox := (sinGrid9Box.1, sinGrid10Box.2)
def cosCell9Box : QBox := (cosGrid10Box.1, cosGrid9Box.2)

lemma sinCell9Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42409 : ℝ) / 1600000) ((42410 : ℝ) / 1600000)) :
    Sound sinCell9Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42409 : ℝ) / 1600000) (b := (42410 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid9Box_sound.1.trans hlo, hhi.trans sinGrid10Box_sound.2⟩

lemma cosCell9Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42409 : ℝ) / 1600000) ((42410 : ℝ) / 1600000)) :
    Sound cosCell9Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42409 : ℝ) / 1600000) (b := (42410 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid10Box_sound.1.trans hlo, hhi.trans cosGrid9Box_sound.2⟩

def ACell9Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell9Box))
  (boxInvPos (boxMul sin8TightBox sinCell9Box)))
def RCell9Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell9Box))
  (boxInvPos (boxMul sin8TightBox sinCell9Box))

lemma ACell9Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42409 : ℝ) / 1600000) ((42410 : ℝ) / 1600000)) :
    Sound ACell9Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell9Box_sound hs) (cosCell9Box_sound hs) (by decide +kernel)

lemma RCell9Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42409 : ℝ) / 1600000) ((42410 : ℝ) / 1600000)) :
    Sound RCell9Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell9Box_sound hs) (cosCell9Box_sound hs) (by decide +kernel)

def sinCell10Box : QBox := (sinGrid10Box.1, sinGrid11Box.2)
def cosCell10Box : QBox := (cosGrid11Box.1, cosGrid10Box.2)

lemma sinCell10Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42410 : ℝ) / 1600000) ((42411 : ℝ) / 1600000)) :
    Sound sinCell10Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42410 : ℝ) / 1600000) (b := (42411 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid10Box_sound.1.trans hlo, hhi.trans sinGrid11Box_sound.2⟩

lemma cosCell10Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42410 : ℝ) / 1600000) ((42411 : ℝ) / 1600000)) :
    Sound cosCell10Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42410 : ℝ) / 1600000) (b := (42411 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid11Box_sound.1.trans hlo, hhi.trans cosGrid10Box_sound.2⟩

def ACell10Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell10Box))
  (boxInvPos (boxMul sin8TightBox sinCell10Box)))
def RCell10Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell10Box))
  (boxInvPos (boxMul sin8TightBox sinCell10Box))

lemma ACell10Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42410 : ℝ) / 1600000) ((42411 : ℝ) / 1600000)) :
    Sound ACell10Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell10Box_sound hs) (cosCell10Box_sound hs) (by decide +kernel)

lemma RCell10Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42410 : ℝ) / 1600000) ((42411 : ℝ) / 1600000)) :
    Sound RCell10Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell10Box_sound hs) (cosCell10Box_sound hs) (by decide +kernel)

def sinCell11Box : QBox := (sinGrid11Box.1, sinGrid12Box.2)
def cosCell11Box : QBox := (cosGrid12Box.1, cosGrid11Box.2)

lemma sinCell11Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42411 : ℝ) / 1600000) ((42412 : ℝ) / 1600000)) :
    Sound sinCell11Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42411 : ℝ) / 1600000) (b := (42412 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid11Box_sound.1.trans hlo, hhi.trans sinGrid12Box_sound.2⟩

lemma cosCell11Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42411 : ℝ) / 1600000) ((42412 : ℝ) / 1600000)) :
    Sound cosCell11Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42411 : ℝ) / 1600000) (b := (42412 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid12Box_sound.1.trans hlo, hhi.trans cosGrid11Box_sound.2⟩

def ACell11Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell11Box))
  (boxInvPos (boxMul sin8TightBox sinCell11Box)))
def RCell11Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell11Box))
  (boxInvPos (boxMul sin8TightBox sinCell11Box))

lemma ACell11Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42411 : ℝ) / 1600000) ((42412 : ℝ) / 1600000)) :
    Sound ACell11Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell11Box_sound hs) (cosCell11Box_sound hs) (by decide +kernel)

lemma RCell11Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42411 : ℝ) / 1600000) ((42412 : ℝ) / 1600000)) :
    Sound RCell11Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell11Box_sound hs) (cosCell11Box_sound hs) (by decide +kernel)

def sinCell12Box : QBox := (sinGrid12Box.1, sinGrid13Box.2)
def cosCell12Box : QBox := (cosGrid13Box.1, cosGrid12Box.2)

lemma sinCell12Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42412 : ℝ) / 1600000) ((42413 : ℝ) / 1600000)) :
    Sound sinCell12Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42412 : ℝ) / 1600000) (b := (42413 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid12Box_sound.1.trans hlo, hhi.trans sinGrid13Box_sound.2⟩

lemma cosCell12Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42412 : ℝ) / 1600000) ((42413 : ℝ) / 1600000)) :
    Sound cosCell12Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42412 : ℝ) / 1600000) (b := (42413 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid13Box_sound.1.trans hlo, hhi.trans cosGrid12Box_sound.2⟩

def ACell12Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell12Box))
  (boxInvPos (boxMul sin8TightBox sinCell12Box)))
def RCell12Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell12Box))
  (boxInvPos (boxMul sin8TightBox sinCell12Box))

lemma ACell12Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42412 : ℝ) / 1600000) ((42413 : ℝ) / 1600000)) :
    Sound ACell12Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell12Box_sound hs) (cosCell12Box_sound hs) (by decide +kernel)

lemma RCell12Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42412 : ℝ) / 1600000) ((42413 : ℝ) / 1600000)) :
    Sound RCell12Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell12Box_sound hs) (cosCell12Box_sound hs) (by decide +kernel)

def sinCell13Box : QBox := (sinGrid13Box.1, sinGrid14Box.2)
def cosCell13Box : QBox := (cosGrid14Box.1, cosGrid13Box.2)

lemma sinCell13Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42413 : ℝ) / 1600000) ((42414 : ℝ) / 1600000)) :
    Sound sinCell13Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42413 : ℝ) / 1600000) (b := (42414 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid13Box_sound.1.trans hlo, hhi.trans sinGrid14Box_sound.2⟩

lemma cosCell13Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42413 : ℝ) / 1600000) ((42414 : ℝ) / 1600000)) :
    Sound cosCell13Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42413 : ℝ) / 1600000) (b := (42414 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid14Box_sound.1.trans hlo, hhi.trans cosGrid13Box_sound.2⟩

def ACell13Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell13Box))
  (boxInvPos (boxMul sin8TightBox sinCell13Box)))
def RCell13Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell13Box))
  (boxInvPos (boxMul sin8TightBox sinCell13Box))

lemma ACell13Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42413 : ℝ) / 1600000) ((42414 : ℝ) / 1600000)) :
    Sound ACell13Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell13Box_sound hs) (cosCell13Box_sound hs) (by decide +kernel)

lemma RCell13Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42413 : ℝ) / 1600000) ((42414 : ℝ) / 1600000)) :
    Sound RCell13Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell13Box_sound hs) (cosCell13Box_sound hs) (by decide +kernel)

def sinCell14Box : QBox := (sinGrid14Box.1, sinGrid15Box.2)
def cosCell14Box : QBox := (cosGrid15Box.1, cosGrid14Box.2)

lemma sinCell14Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42414 : ℝ) / 1600000) ((42415 : ℝ) / 1600000)) :
    Sound sinCell14Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42414 : ℝ) / 1600000) (b := (42415 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid14Box_sound.1.trans hlo, hhi.trans sinGrid15Box_sound.2⟩

lemma cosCell14Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42414 : ℝ) / 1600000) ((42415 : ℝ) / 1600000)) :
    Sound cosCell14Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42414 : ℝ) / 1600000) (b := (42415 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid15Box_sound.1.trans hlo, hhi.trans cosGrid14Box_sound.2⟩

def ACell14Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell14Box))
  (boxInvPos (boxMul sin8TightBox sinCell14Box)))
def RCell14Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell14Box))
  (boxInvPos (boxMul sin8TightBox sinCell14Box))

lemma ACell14Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42414 : ℝ) / 1600000) ((42415 : ℝ) / 1600000)) :
    Sound ACell14Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell14Box_sound hs) (cosCell14Box_sound hs) (by decide +kernel)

lemma RCell14Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42414 : ℝ) / 1600000) ((42415 : ℝ) / 1600000)) :
    Sound RCell14Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell14Box_sound hs) (cosCell14Box_sound hs) (by decide +kernel)

def sinCell15Box : QBox := (sinGrid15Box.1, sinGrid16Box.2)
def cosCell15Box : QBox := (cosGrid16Box.1, cosGrid15Box.2)

lemma sinCell15Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42415 : ℝ) / 1600000) ((42416 : ℝ) / 1600000)) :
    Sound sinCell15Box (Real.sin (π * s)) := by
  obtain ⟨hlo, hhi⟩ := sin_cell_mono (a := (42415 : ℝ) / 1600000) (b := (42416 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨sinGrid15Box_sound.1.trans hlo, hhi.trans sinGrid16Box_sound.2⟩

lemma cosCell15Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42415 : ℝ) / 1600000) ((42416 : ℝ) / 1600000)) :
    Sound cosCell15Box (Real.cos (π * s)) := by
  obtain ⟨hlo, hhi⟩ := cos_cell_mono (a := (42415 : ℝ) / 1600000) (b := (42416 : ℝ) / 1600000)
    (by norm_num) hs (by norm_num)
  exact ⟨cosGrid16Box_sound.1.trans hlo, hhi.trans cosGrid15Box_sound.2⟩

def ACell15Box : QBox := boxNeg (boxMul (boxAdd (boxConst 1) (boxMul cos8TightBox cosCell15Box))
  (boxInvPos (boxMul sin8TightBox sinCell15Box)))
def RCell15Box : QBox := boxMul (boxSub (boxConst 1) (boxMul cos8TightBox cosCell15Box))
  (boxInvPos (boxMul sin8TightBox sinCell15Box))

lemma ACell15Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42415 : ℝ) / 1600000) ((42416 : ℝ) / 1600000)) :
    Sound ACell15Box (Abar s) := by
  apply ABox_sound_of_trig (sinCell15Box_sound hs) (cosCell15Box_sound hs) (by decide +kernel)

lemma RCell15Box_sound {s : ℝ} (hs : s ∈ Set.Icc ((42415 : ℝ) / 1600000) ((42416 : ℝ) / 1600000)) :
    Sound RCell15Box (Rbar s) := by
  apply RBox_sound_of_trig (sinCell15Box_sound hs) (cosCell15Box_sound hs) (by decide +kernel)

end CD005Interval
