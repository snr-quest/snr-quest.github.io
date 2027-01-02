import QuantileAdapter
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- Total unnormalised mass of the left plate. -/
def leftPlateMass (A c : ℝ) : ℝ := leftCdf A c c

/-- Total unnormalised mass of the right plate. -/
def rightPlateMass (A c : ℝ) : ℝ := rightCdf A c 1

/-- Left CDF normalized to total mass one. -/
def normalizedLeftCdf (A c x : ℝ) : ℝ := leftCdf A c x / leftPlateMass A c

/-- Right CDF normalized to total mass one. -/
def normalizedRightCdf (A c x : ℝ) : ℝ := rightCdf A c x / rightPlateMass A c

theorem leftPlateMass_pos {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    0 < leftPlateMass A c := by
  have h := strictMonoOn_leftCdf hAc hc1
    (show A ∈ Set.Icc A c from ⟨le_rfl, hAc.le⟩)
    (show c ∈ Set.Icc A c from ⟨hAc.le, le_rfl⟩) hAc
  simpa [leftPlateMass, leftCdf] using h

theorem rightPlateMass_pos {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    0 < rightPlateMass A c := by
  have h := strictMonoOn_rightCdf hAc hc1
    (show (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num) (by norm_num)
  simpa [rightPlateMass, rightCdf] using h

/-- The unnormalised left CDF as a continuous strictly monotone branch. -/
theorem leftCdfBranch {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    CD005Quantile.CdfBranch (leftCdf A c) A c where
  hab := hAc.le
  hcont := continuousOn_leftCdf hAc hc1
  hmono := (strictMonoOn_leftCdf hAc hc1).monotoneOn
  hstrict := strictMonoOn_leftCdf hAc hc1

/-- The unnormalised right CDF as a continuous strictly monotone branch. -/
theorem rightCdfBranch {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    CD005Quantile.CdfBranch (rightCdf A c) (-1) 1 where
  hab := by norm_num
  hcont := continuousOn_rightCdf hAc hc1
  hmono := (strictMonoOn_rightCdf hAc hc1).monotoneOn
  hstrict := strictMonoOn_rightCdf hAc hc1

/-- The normalized left CDF branch. -/
theorem normalizedLeftCdfBranch {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    CD005Quantile.CdfBranch (normalizedLeftCdf A c) A c := by
  unfold normalizedLeftCdf leftPlateMass
  exact (leftCdfBranch hAc hc1).normalize (leftPlateMass_pos hAc hc1)

/-- The normalized right CDF branch. -/
theorem normalizedRightCdfBranch {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    CD005Quantile.CdfBranch (normalizedRightCdf A c) (-1) 1 := by
  unfold normalizedRightCdf rightPlateMass
  exact (rightCdfBranch hAc hc1).normalize (rightPlateMass_pos hAc hc1)

theorem normalizedLeftCdf_apply_left {A c : ℝ} :
    normalizedLeftCdf A c A = 0 := by
  simp [normalizedLeftCdf, leftCdf]

theorem normalizedRightCdf_apply_left {A c : ℝ} :
    normalizedRightCdf A c (-1) = 0 := by
  simp [normalizedRightCdf, rightCdf]

theorem normalizedLeftCdf_apply_right {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    normalizedLeftCdf A c c = 1 := by
  exact div_self (leftPlateMass_pos hAc hc1).ne'

theorem normalizedRightCdf_apply_right {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    normalizedRightCdf A c 1 = 1 := by
  exact div_self (rightPlateMass_pos hAc hc1).ne'

/-- Hölder-1/2 estimate for the normalized left CDF. -/
theorem normalizedLeftCdf_holder {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x y : ℝ} (hx : x ∈ Set.Icc A c) (hy : y ∈ Set.Icc A c) :
    |normalizedLeftCdf A c x - normalizedLeftCdf A c y| ≤
      ((2 * leftDensityScale A c) / leftPlateMass A c) * Real.sqrt |x - y| := by
  simpa only [normalizedLeftCdf, leftPlateMass] using
    (CD005Quantile.abs_normalizedCdf_sub_le (F := leftCdf A c) (a := A) (b := c)
      (K := 2 * leftDensityScale A c) (leftPlateMass_pos hAc hc1)
      (fun _ hx _ hy => abs_leftCdf_sub_le hAc hc1 hx hy) hx hy)

/-- Hölder-1/2 estimate for the normalized right CDF. -/
theorem normalizedRightCdf_holder {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |normalizedRightCdf A c x - normalizedRightCdf A c y| ≤
      ((4 * rightDensityScale A c) / rightPlateMass A c) * Real.sqrt |x - y| := by
  simpa only [normalizedRightCdf, rightPlateMass] using
    (CD005Quantile.abs_normalizedCdf_sub_le (F := rightCdf A c) (a := -1) (b := 1)
      (K := 4 * rightDensityScale A c) (rightPlateMass_pos hAc hc1)
      (fun _ hx _ hy => abs_rightCdf_sub_le hAc hc1 hx hy) hx hy)

/-- Complete quantile/CDF interface on the left plate, including m5's modulus. -/
theorem normalizedLeftQuantileSpec {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    CD005Quantile.CdfQuantileSpec
      (normalizedLeftCdfBranch hAc hc1).inverse (normalizedLeftCdf A c) (Set.Icc A c)
      ((2 * leftDensityScale A c) / leftPlateMass A c) :=
  (normalizedLeftCdfBranch hAc hc1).toCdfQuantileSpec
    normalizedLeftCdf_apply_left (normalizedLeftCdf_apply_right hAc hc1)
    (div_nonneg (mul_nonneg (by norm_num) (leftDensityScale_nonneg A c))
      (leftPlateMass_pos hAc hc1).le)
    (fun _ hx _ hy => normalizedLeftCdf_holder hAc hc1 hx hy)

/-- Complete quantile/CDF interface on the right plate, including m5's modulus. -/
theorem normalizedRightQuantileSpec {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    CD005Quantile.CdfQuantileSpec
      (normalizedRightCdfBranch hAc hc1).inverse (normalizedRightCdf A c) (Set.Icc (-1 : ℝ) 1)
      ((4 * rightDensityScale A c) / rightPlateMass A c) :=
  (normalizedRightCdfBranch hAc hc1).toCdfQuantileSpec
    normalizedRightCdf_apply_left (normalizedRightCdf_apply_right hAc hc1)
    (div_nonneg (mul_nonneg (by norm_num) (rightDensityScale_nonneg A c))
      (rightPlateMass_pos hAc hc1).le)
    (fun _ hx _ hy => normalizedRightCdf_holder hAc hc1 hx hy)

/-- Total mass of the two plates; no special normalization is assumed. -/
def condenserMass (A c : ℝ) : ℝ := leftPlateMass A c + rightPlateMass A c

/-- Fraction of the total mass allocated to the left plate. -/
def leftFraction (A c : ℝ) : ℝ := leftPlateMass A c / condenserMass A c

/-- Global CDF on the left plate. -/
def globalLeftCdf (A c x : ℝ) : ℝ := leftCdf A c x / condenserMass A c

/-- Global CDF on the right plate, including the left-plate mass. -/
def globalRightCdf (A c x : ℝ) : ℝ :=
  (leftPlateMass A c + rightCdf A c x) / condenserMass A c

/-- CDF on the full two-plate support. -/
def globalCdf (A c x : ℝ) : ℝ :=
  if x ≤ c then globalLeftCdf A c x else globalRightCdf A c x

/-- Full two-plate support. -/
def globalSupport (A c : ℝ) : Set ℝ := Set.Icc A c ∪ Set.Icc (-1 : ℝ) 1

/-- Explicit modulus constant, including the cross-plate gap term. -/
def globalHolderConstant (A c : ℝ) : ℝ :=
  2 * leftDensityScale A c / condenserMass A c +
    4 * rightDensityScale A c / condenserMass A c + 1 / Real.sqrt (-1 - c)

theorem condenserMass_pos {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    0 < condenserMass A c :=
  add_pos (leftPlateMass_pos hAc hc1) (rightPlateMass_pos hAc hc1)

theorem leftFraction_pos {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    0 < leftFraction A c :=
  div_pos (leftPlateMass_pos hAc hc1) (condenserMass_pos hAc hc1)

theorem leftFraction_lt_one {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    leftFraction A c < 1 := by
  apply (div_lt_one (condenserMass_pos hAc hc1)).mpr
  dsimp [condenserMass]
  linarith [rightPlateMass_pos hAc hc1]

theorem leftFraction_nonneg {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    0 ≤ leftFraction A c := (leftFraction_pos hAc hc1).le

theorem leftFraction_le_one {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    leftFraction A c ≤ 1 := (leftFraction_lt_one hAc hc1).le

/-- Global left CDF branch, with image `[0, leftFraction]`. -/
theorem globalLeftCdfBranch {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    CD005Quantile.CdfBranch (globalLeftCdf A c) A c where
  hab := hAc.le
  hcont := by
    unfold globalLeftCdf
    exact (continuousOn_leftCdf hAc hc1).div_const _
  hmono := by
    intro x hx y hy hxy
    exact div_le_div_of_nonneg_right
      ((strictMonoOn_leftCdf hAc hc1).monotoneOn hx hy hxy)
      (condenserMass_pos hAc hc1).le
  hstrict := by
    intro x hx y hy hxy
    exact div_lt_div_of_pos_right (strictMonoOn_leftCdf hAc hc1 hx hy hxy)
      (condenserMass_pos hAc hc1)

/-- Global right CDF branch, with image `[leftFraction, 1]`. -/
theorem globalRightCdfBranch {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    CD005Quantile.CdfBranch (globalRightCdf A c) (-1) 1 where
  hab := by norm_num
  hcont := by
    unfold globalRightCdf
    exact (continuousOn_const.add (continuousOn_rightCdf hAc hc1)).div_const _
  hmono := by
    intro x hx y hy hxy
    apply div_le_div_of_nonneg_right _ (condenserMass_pos hAc hc1).le
    have h := (strictMonoOn_rightCdf hAc hc1).monotoneOn hx hy hxy
    linarith
  hstrict := by
    intro x hx y hy hxy
    apply div_lt_div_of_pos_right _ (condenserMass_pos hAc hc1)
    have h := strictMonoOn_rightCdf hAc hc1 hx hy hxy
    linarith

theorem globalLeftCdf_apply_left {A c : ℝ} : globalLeftCdf A c A = 0 := by
  simp [globalLeftCdf, leftCdf]

theorem globalLeftCdf_apply_right {A c : ℝ} :
    globalLeftCdf A c c = leftFraction A c := by
  rfl

theorem globalRightCdf_apply_left {A c : ℝ} :
    globalRightCdf A c (-1) = leftFraction A c := by
  simp [globalRightCdf, rightCdf, leftFraction, leftPlateMass]

theorem globalRightCdf_apply_right {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    globalRightCdf A c 1 = 1 := by
  unfold globalRightCdf condenserMass rightPlateMass
  exact div_self (condenserMass_pos hAc hc1).ne'

/-- Equal-mass quantile map on the full two-plate support. -/
noncomputable def globalQuantile {A c : ℝ} (hAc : A < c) (hc1 : c < -1) (u : ℝ) : ℝ :=
  if u ≤ leftFraction A c then (globalLeftCdfBranch hAc hc1).inverse u
  else (globalRightCdfBranch hAc hc1).inverse u

lemma globalQuantile_of_le {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu : u ≤ leftFraction A c) :
    globalQuantile hAc hc1 u = (globalLeftCdfBranch hAc hc1).inverse u := by
  unfold globalQuantile; rw [ite_eq_left hu]

lemma globalQuantile_of_not_le {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu : ¬u ≤ leftFraction A c) :
    globalQuantile hAc hc1 u = (globalRightCdfBranch hAc hc1).inverse u := by
  unfold globalQuantile; rw [ite_eq_right hu]

lemma globalQuantile_mem_support {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : globalQuantile hAc hc1 u ∈ globalSupport A c := by
  by_cases hup : u ≤ leftFraction A c
  · rw [globalQuantile_of_le hAc hc1 hup, globalSupport]
    apply Or.inl
    apply (globalLeftCdfBranch hAc hc1).inverse_mem
    rw [globalLeftCdf_apply_left, globalLeftCdf_apply_right]
    exact ⟨hu.1, hup⟩
  · rw [globalQuantile_of_not_le hAc hc1 hup, globalSupport]
    apply Or.inr
    apply (globalRightCdfBranch hAc hc1).inverse_mem
    rw [globalRightCdf_apply_left, globalRightCdf_apply_right hAc hc1]
    have hpu : leftFraction A c < u := by simpa only [not_le] using hup
    exact ⟨hpu.le, hu.2⟩

lemma globalCdf_globalQuantile {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : globalCdf A c (globalQuantile hAc hc1 u) = u := by
  by_cases hup : u ≤ leftFraction A c
  · rw [globalQuantile_of_le hAc hc1 hup]
    have huL : u ∈ Set.Icc (globalLeftCdf A c A) (globalLeftCdf A c c) := by
      rw [globalLeftCdf_apply_left, globalLeftCdf_apply_right]
      exact ⟨hu.1, hup⟩
    have hm := (globalLeftCdfBranch hAc hc1).inverse_mem huL
    rw [globalCdf, ite_eq_left hm.2]
    exact (globalLeftCdfBranch hAc hc1).apply_inverse huL
  · rw [globalQuantile_of_not_le hAc hc1 hup]
    have hpu : leftFraction A c < u := by simpa only [not_le] using hup
    have huR : u ∈ Set.Icc (globalRightCdf A c (-1)) (globalRightCdf A c 1) := by
      rw [globalRightCdf_apply_left, globalRightCdf_apply_right hAc hc1]
      exact ⟨hpu.le, hu.2⟩
    have hm := (globalRightCdfBranch hAc hc1).inverse_mem huR
    have hnc : ¬(globalRightCdfBranch hAc hc1).inverse u ≤ c := by
      linarith [hm.1]
    rw [globalCdf, ite_eq_right hnc]
    exact (globalRightCdfBranch hAc hc1).apply_inverse huR

lemma monotoneOn_globalQuantile {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    MonotoneOn (globalQuantile hAc hc1) (Set.Icc 0 1) := by
  intro u hu v hv huv
  by_cases hup : u ≤ leftFraction A c
  · by_cases hvp : v ≤ leftFraction A c
    · rw [globalQuantile_of_le hAc hc1 hup, globalQuantile_of_le hAc hc1 hvp]
      apply (globalLeftCdfBranch hAc hc1).monotoneOn_inverse
      · rw [globalLeftCdf_apply_left, globalLeftCdf_apply_right]
        exact ⟨hu.1, hup⟩
      · rw [globalLeftCdf_apply_left, globalLeftCdf_apply_right]
        exact ⟨hv.1, hvp⟩
      · exact huv
    · rw [globalQuantile_of_le hAc hc1 hup, globalQuantile_of_not_le hAc hc1 hvp]
      have huL : u ∈ Set.Icc (globalLeftCdf A c A) (globalLeftCdf A c c) := by
        rw [globalLeftCdf_apply_left, globalLeftCdf_apply_right]
        exact ⟨hu.1, hup⟩
      have hpu : leftFraction A c < v := by simpa only [not_le] using hvp
      have hvR : v ∈ Set.Icc (globalRightCdf A c (-1)) (globalRightCdf A c 1) := by
        rw [globalRightCdf_apply_left, globalRightCdf_apply_right hAc hc1]
        exact ⟨hpu.le, hv.2⟩
      have hl := (globalLeftCdfBranch hAc hc1).inverse_mem huL
      have hr := (globalRightCdfBranch hAc hc1).inverse_mem hvR
      linarith [hl.2, hr.1]
  · have hvp : ¬v ≤ leftFraction A c := fun hvp => hup (huv.trans hvp)
    rw [globalQuantile_of_not_le hAc hc1 hup, globalQuantile_of_not_le hAc hc1 hvp]
    apply (globalRightCdfBranch hAc hc1).monotoneOn_inverse
    · rw [globalRightCdf_apply_left, globalRightCdf_apply_right hAc hc1]
      have hpu : leftFraction A c < u := by simpa only [not_le] using hup
      exact ⟨hpu.le, hu.2⟩
    · rw [globalRightCdf_apply_left, globalRightCdf_apply_right hAc hc1]
      have hpv : leftFraction A c < v := by simpa only [not_le] using hvp
      exact ⟨hpv.le, hv.2⟩
    · exact huv

lemma globalQuantile_zero {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    globalQuantile hAc hc1 0 = A := by
  rw [globalQuantile_of_le hAc hc1 (leftFraction_nonneg hAc hc1)]
  have h := (globalLeftCdfBranch hAc hc1).inverse_apply
    (show A ∈ Set.Icc A c from ⟨le_rfl, hAc.le⟩)
  rwa [globalLeftCdf_apply_left] at h

lemma globalQuantile_one {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    globalQuantile hAc hc1 1 = 1 := by
  have hp : ¬1 ≤ leftFraction A c := not_le.mpr (leftFraction_lt_one hAc hc1)
  rw [globalQuantile_of_not_le hAc hc1 hp]
  have h := (globalRightCdfBranch hAc hc1).inverse_apply
    (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
  rwa [globalRightCdf_apply_right hAc hc1] at h

lemma globalQuantile_lt_of_one_lt {A c z u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hz : 1 < z) : globalQuantile hAc hc1 u < z := by
  have hm := globalQuantile_mem_support hAc hc1 hu
  rw [globalSupport] at hm
  rcases hm with hm | hm <;> linarith [hm.2]

lemma globalCdf_mem_Icc {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ globalSupport A c) : globalCdf A c x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [globalSupport] at hx
  rcases hx with hx | hx
  · have hm := (globalLeftCdfBranch hAc hc1).apply_mem hx
    rw [globalLeftCdf_apply_left, globalLeftCdf_apply_right] at hm
    rw [globalCdf, ite_eq_left hx.2]
    exact ⟨hm.1, hm.2.trans (leftFraction_le_one hAc hc1)⟩
  · have hm := (globalRightCdfBranch hAc hc1).apply_mem hx
    rw [globalRightCdf_apply_left, globalRightCdf_apply_right hAc hc1] at hm
    have hnc : ¬x ≤ c := by linarith [hx.1]
    rw [globalCdf, ite_eq_right hnc]
    exact ⟨(leftFraction_nonneg hAc hc1).trans hm.1, hm.2⟩

lemma globalHolderConstant_nonneg {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    0 ≤ globalHolderConstant A c := by
  have hM := (condenserMass_pos hAc hc1).le
  have hKL := leftDensityScale_nonneg A c
  have hKR := rightDensityScale_nonneg A c
  have hg : 0 < -1 - c := by linarith
  unfold globalHolderConstant
  positivity

lemma left_scale_div_le_globalHolderConstant {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    2 * leftDensityScale A c / condenserMass A c ≤ globalHolderConstant A c := by
  have hM := (condenserMass_pos hAc hc1).le
  have hKL := leftDensityScale_nonneg A c
  have hKR := rightDensityScale_nonneg A c
  have hg : 0 < -1 - c := by linarith
  unfold globalHolderConstant
  have hR : 0 ≤ 4 * rightDensityScale A c / condenserMass A c :=
    div_nonneg (mul_nonneg (by norm_num) hKR) hM
  have hG : 0 ≤ 1 / Real.sqrt (-1 - c) := by positivity
  linarith

lemma right_scale_div_le_globalHolderConstant {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    4 * rightDensityScale A c / condenserMass A c ≤ globalHolderConstant A c := by
  have hM := (condenserMass_pos hAc hc1).le
  have hKL := leftDensityScale_nonneg A c
  have hKR := rightDensityScale_nonneg A c
  have hg : 0 < -1 - c := by linarith
  unfold globalHolderConstant
  have hL : 0 ≤ 2 * leftDensityScale A c / condenserMass A c :=
    div_nonneg (mul_nonneg (by norm_num) hKL) hM
  have hG : 0 ≤ 1 / Real.sqrt (-1 - c) := by positivity
  linarith

lemma gap_scale_div_le_globalHolderConstant {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    1 / Real.sqrt (-1 - c) ≤ globalHolderConstant A c := by
  have hM := (condenserMass_pos hAc hc1).le
  have hKL := leftDensityScale_nonneg A c
  have hKR := rightDensityScale_nonneg A c
  have hg : 0 < -1 - c := by linarith
  unfold globalHolderConstant
  have hL : 0 ≤ 2 * leftDensityScale A c / condenserMass A c :=
    div_nonneg (mul_nonneg (by norm_num) hKL) hM
  have hR : 0 ≤ 4 * rightDensityScale A c / condenserMass A c :=
    div_nonneg (mul_nonneg (by norm_num) hKR) hM
  linarith

lemma globalCdf_holder_left {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Icc A c) (hy : y ∈ Set.Icc A c) :
    |globalCdf A c x - globalCdf A c y| ≤
      globalHolderConstant A c * Real.sqrt |x - y| := by
  have h := CD005Quantile.abs_divConst_sub_le (F := leftCdf A c) (a := A) (b := c)
    (K := 2 * leftDensityScale A c) (M := condenserMass A c)
    (condenserMass_pos hAc hc1) (fun _ hx _ hy => abs_leftCdf_sub_le hAc hc1 hx hy) hx hy
  have heq : globalCdf A c x - globalCdf A c y =
      leftCdf A c x / condenserMass A c - leftCdf A c y / condenserMass A c := by
    simp only [globalCdf, globalLeftCdf, ite_eq_left hx.2, ite_eq_left hy.2]
  rw [heq]
  exact h.trans (mul_le_mul_of_nonneg_right
    (left_scale_div_le_globalHolderConstant hAc hc1) (Real.sqrt_nonneg _))

lemma globalCdf_holder_right {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |globalCdf A c x - globalCdf A c y| ≤
      globalHolderConstant A c * Real.sqrt |x - y| := by
  have h := CD005Quantile.abs_divConst_sub_le (F := rightCdf A c) (a := -1) (b := 1)
    (K := 4 * rightDensityScale A c) (M := condenserMass A c)
    (condenserMass_pos hAc hc1) (fun _ hx _ hy => abs_rightCdf_sub_le hAc hc1 hx hy) hx hy
  have hxc : ¬x ≤ c := by linarith [hx.1]
  have hyc : ¬y ≤ c := by linarith [hy.1]
  have heq : globalCdf A c x - globalCdf A c y =
      rightCdf A c x / condenserMass A c - rightCdf A c y / condenserMass A c := by
    simp only [globalCdf, globalRightCdf, ite_eq_right hxc, ite_eq_right hyc]
    ring
  rw [heq]
  exact h.trans (mul_le_mul_of_nonneg_right
    (right_scale_div_le_globalHolderConstant hAc hc1) (Real.sqrt_nonneg _))

lemma globalCdf_holder_cross {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Icc A c) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |globalCdf A c x - globalCdf A c y| ≤
      globalHolderConstant A c * Real.sqrt |x - y| := by
  have hxF := globalCdf_mem_Icc hAc hc1 (show x ∈ globalSupport A c by
    rw [globalSupport]; exact Or.inl hx)
  have hyF := globalCdf_mem_Icc hAc hc1 (show y ∈ globalSupport A c by
    rw [globalSupport]; exact Or.inr hy)
  have hFabs : |globalCdf A c x - globalCdf A c y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hxF.1, hxF.2, hyF.1, hyF.2]
  have hg : 0 < -1 - c := by linarith
  have hd : -1 - c ≤ |x - y| := by
    have hxy : x - y ≤ 0 := by linarith [hx.2, hy.1]
    rw [abs_of_nonpos hxy]
    linarith [hx.2, hy.1]
  have hs := Real.sqrt_le_sqrt hd
  have hsqrt : 0 < Real.sqrt (-1 - c) := Real.sqrt_pos.mpr hg
  have hgap : 1 ≤ (1 / Real.sqrt (-1 - c)) * Real.sqrt |x - y| := by
    calc
      1 = (1 / Real.sqrt (-1 - c)) * Real.sqrt (-1 - c) := by field_simp
      _ ≤ (1 / Real.sqrt (-1 - c)) * Real.sqrt |x - y| :=
        mul_le_mul_of_nonneg_left hs (by positivity)
  exact hFabs.trans (hgap.trans (mul_le_mul_of_nonneg_right
    (gap_scale_div_le_globalHolderConstant hAc hc1) (Real.sqrt_nonneg _)))

lemma globalCdf_holder {A c x y : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ globalSupport A c) (hy : y ∈ globalSupport A c) :
    |globalCdf A c x - globalCdf A c y| ≤
      globalHolderConstant A c * Real.sqrt |x - y| := by
  rw [globalSupport] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact globalCdf_holder_left hAc hc1 hx hy
  · exact globalCdf_holder_cross hAc hc1 hx hy
  · simpa only [abs_sub_comm] using globalCdf_holder_cross hAc hc1 hy hx
  · exact globalCdf_holder_right hAc hc1 hx hy

/-- Complete equal-mass quantile/CDF interface on the full two-plate support. -/
theorem globalQuantileSpec {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    CD005Quantile.CdfQuantileSpec (globalQuantile hAc hc1) (globalCdf A c)
      (globalSupport A c) (globalHolderConstant A c) where
  hL := globalHolderConstant_nonneg hAc hc1
  hmono := monotoneOn_globalQuantile hAc hc1
  hmaps := fun _ hu => globalQuantile_mem_support hAc hc1 hu
  hinv := fun _ hu => globalCdf_globalQuantile hAc hc1 hu
  hholder := fun _ hx _ hy => globalCdf_holder hAc hc1 hx hy

/-- Unnormalised logarithmic potential of the left-plate density. -/
def leftLogPotential (A c z : ℝ) : ℝ :=
  ∫ x in A..c, Real.log |z - x| * muDens A c x

/-- Unnormalised logarithmic potential of the right-plate density. -/
def rightLogPotential (A c z : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, Real.log |z - x| * muDens A c x

/-- Total unnormalised logarithmic potential of the two plates. -/
def globalLogPotential (A c z : ℝ) : ℝ :=
  leftLogPotential A c z + rightLogPotential A c z

/-- The raw left-quantile logarithmic integral is the normalized plate potential. -/
theorem normalizedLeft_quantile_log_integral {A c z : ℝ} (hAc : A < c) (hc1 : c < -1) :
    (∫ u in (0 : ℝ)..1,
      Real.log |z - (normalizedLeftCdfBranch hAc hc1).inverse u|) =
      leftLogPotential A c z / leftPlateMass A c := by
  have h := (normalizedLeftCdfBranch hAc hc1).integral_log_distance_inverse
    (f' := fun x => muDens A c x / leftPlateMass A c)
    (by
      intro x hx
      unfold normalizedLeftCdf leftPlateMass
      exact (hasDerivAt_leftCdf hAc hc1 hx).div_const _)
    (by
      intro x hx
      exact div_nonneg (muDens_nonneg A c x) (leftPlateMass_pos hAc hc1).le)
    normalizedLeftCdf_apply_left (normalizedLeftCdf_apply_right hAc hc1) z
  rw [CD005Quantile.integral_mul_div_const] at h
  simpa only [leftLogPotential, leftPlateMass] using h.symm

/-- The raw right-quantile logarithmic integral is the normalized plate potential. -/
theorem normalizedRight_quantile_log_integral {A c z : ℝ} (hAc : A < c) (hc1 : c < -1) :
    (∫ u in (0 : ℝ)..1,
      Real.log |z - (normalizedRightCdfBranch hAc hc1).inverse u|) =
      rightLogPotential A c z / rightPlateMass A c := by
  have h := (normalizedRightCdfBranch hAc hc1).integral_log_distance_inverse
    (f' := fun x => muDens A c x / rightPlateMass A c)
    (by
      intro x hx
      unfold normalizedRightCdf rightPlateMass
      exact (hasDerivAt_rightCdf hAc hc1 hx).div_const _)
    (by
      intro x hx
      exact div_nonneg (muDens_nonneg A c x) (rightPlateMass_pos hAc hc1).le)
    normalizedRightCdf_apply_left (normalizedRightCdf_apply_right hAc hc1) z
  rw [CD005Quantile.integral_mul_div_const] at h
  simpa only [rightLogPotential, rightPlateMass] using h.symm

/-- Full two-plate potential identification at every quantile/nodal point. -/
theorem global_quantile_log_integral {A c z u₀ : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (hz : z = globalQuantile hAc hc1 u₀) :
    (∫ u in (0 : ℝ)..1, Real.log |z - globalQuantile hAc hc1 u|) =
      globalLogPotential A c z / condenserMass A c := by
  subst z
  let p := leftFraction A c
  let t := globalQuantile hAc hc1
  have hp0 : 0 ≤ p := leftFraction_nonneg hAc hc1
  have hp1 : p ≤ 1 := leftFraction_le_one hAc hc1
  have hraw := (globalQuantileSpec hAc hc1).integrableOn_log_distance hu₀
  have hleftInt : IntervalIntegrable (fun u => Real.log |t u₀ - t u|) volume 0 p :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp0).mpr
      (hraw.mono_set (Set.Icc_subset_Icc le_rfl hp1))
  have hrightInt : IntervalIntegrable (fun u => Real.log |t u₀ - t u|) volume p 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp1).mpr
      (hraw.mono_set (Set.Icc_subset_Icc hp0 le_rfl))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hleftInt hrightInt
  have hL := (globalLeftCdfBranch hAc hc1).integral_log_distance_inverse
    (f' := fun x => muDens A c x / condenserMass A c)
    (by
      intro x hx
      unfold globalLeftCdf
      exact (hasDerivAt_leftCdf hAc hc1 hx).div_const _)
    (by
      intro x hx
      exact div_nonneg (muDens_nonneg A c x) (condenserMass_pos hAc hc1).le)
    globalLeftCdf_apply_left globalLeftCdf_apply_right (t u₀)
  have hR := (globalRightCdfBranch hAc hc1).integral_log_distance_inverse
    (f' := fun x => muDens A c x / condenserMass A c)
    (by
      intro x hx
      unfold globalRightCdf
      convert ((hasDerivAt_const x (leftPlateMass A c)).add
        (hasDerivAt_rightCdf hAc hc1 hx)).div_const (condenserMass A c) using 1
      ring)
    (by
      intro x hx
      exact div_nonneg (muDens_nonneg A c x) (condenserMass_pos hAc hc1).le)
    globalRightCdf_apply_left (globalRightCdf_apply_right hAc hc1) (t u₀)
  rw [CD005Quantile.integral_mul_div_const] at hL hR
  have hglobalL : (∫ u in (0 : ℝ)..p, Real.log |t u₀ - t u|) =
      ∫ u in (0 : ℝ)..p, Real.log |t u₀ - (globalLeftCdfBranch hAc hc1).inverse u| := by
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [Set.uIoo_of_le hp0] at hu
    change Real.log |t u₀ - t u| =
      Real.log |t u₀ - (globalLeftCdfBranch hAc hc1).inverse u|
    rw [show t u = (globalLeftCdfBranch hAc hc1).inverse u from
      globalQuantile_of_le hAc hc1 hu.2.le]
  have hglobalR : (∫ u in p..(1 : ℝ), Real.log |t u₀ - t u|) =
      ∫ u in p..(1 : ℝ), Real.log |t u₀ - (globalRightCdfBranch hAc hc1).inverse u| := by
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [Set.uIoo_of_le hp1] at hu
    have hnp : ¬u ≤ p := by linarith [hu.1]
    change Real.log |t u₀ - t u| =
      Real.log |t u₀ - (globalRightCdfBranch hAc hc1).inverse u|
    rw [show t u = (globalRightCdfBranch hAc hc1).inverse u from
      globalQuantile_of_not_le hAc hc1 hnp]
  have hpdef : leftFraction A c = p := rfl
  rw [hpdef] at hL hR
  change (∫ u in (0 : ℝ)..1, Real.log |t u₀ - t u|) = _
  rw [← hadd, hglobalL, hglobalR, ← hL, ← hR]
  dsimp [globalLogPotential, leftLogPotential, rightLogPotential]
  ring

/-- Global m5 nodal bound with the raw integral identified as the two-plate potential. -/
theorem global_nodal_bound {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    let t := globalQuantile hAc hc1
    let L := globalHolderConstant A c
    abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval (t u)) ≤
      Real.exp ((n + 1 : ℕ) *
        (globalLogPotential A c (t u) / condenserMass A c +
          (4 * L + 2 * Real.log (n + 1 : ℕ)) / (n + 1 : ℕ))) := by
  dsimp only
  have h := (globalQuantileSpec hAc hc1).abs_eval_nodal_le_log hu n
  rw [global_quantile_log_integral hAc hc1 hu rfl] at h
  exact h

/-- Exterior two-sided nodal asymptotics from m5, with endpoint errors evaluated. -/
theorem global_nodal_abs_bounds_below {A c z : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hz : 1 < z) (n : ℕ) :
    let t := globalQuantile hAc hc1
    let D : ℝ := (n + 1 : ℕ)
    let I : ℝ := ∫ x in (0 : ℝ)..1, Real.log |z - t x|
    let E : ℝ := (abs (Real.log (abs (z - A))) + abs (Real.log (abs (z - 1)))) / D
    Real.exp (D * (I - E)) ≤ abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z) ∧
      abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z) ≤ Real.exp (D * (I + E)) := by
  dsimp only
  simpa only [globalQuantile_zero hAc hc1, globalQuantile_one hAc hc1] using
    (CD005Quantile.nodal_abs_bounds_below (t := globalQuantile hAc hc1)
      (globalQuantileSpec hAc hc1).hmono
      (fun _ hx => globalQuantile_lt_of_one_lt hAc hc1 hx hz) n)

/-- Exterior potential identification; the logarithmic kernel is antitone and
therefore integrable without any truncation argument. -/
theorem global_quantile_log_integral_of_one_lt {A c z : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hz : 1 < z) :
    (∫ u in (0 : ℝ)..1, Real.log |z - globalQuantile hAc hc1 u|) =
      globalLogPotential A c z / condenserMass A c := by
  let p := leftFraction A c
  let t := globalQuantile hAc hc1
  have hp0 : 0 ≤ p := leftFraction_nonneg hAc hc1
  have hp1 : p ≤ 1 := leftFraction_le_one hAc hc1
  have htz : ∀ u ∈ Set.Icc (0 : ℝ) 1, t u < z := by
    intro u hu
    exact globalQuantile_lt_of_one_lt hAc hc1 hu hz
  have hanti := CD005Quantile.logDistance_comp_antitone
    (t := t) (globalQuantileSpec hAc hc1).hmono htz
  have hrawInt : IntervalIntegrable (fun u => Real.log |z - t u|) volume 0 1 := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hanti
  have hraw := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (by norm_num : (0 : ℝ) ≤ 1)).mp hrawInt
  have hleftInt : IntervalIntegrable (fun u => Real.log |z - t u|) volume 0 p :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp0).mpr
      (hraw.mono_set (Set.Icc_subset_Icc le_rfl hp1))
  have hrightInt : IntervalIntegrable (fun u => Real.log |z - t u|) volume p 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp1).mpr
      (hraw.mono_set (Set.Icc_subset_Icc hp0 le_rfl))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hleftInt hrightInt
  have hL := (globalLeftCdfBranch hAc hc1).integral_log_distance_inverse
    (f' := fun x => muDens A c x / condenserMass A c)
    (by
      intro x hx
      unfold globalLeftCdf
      exact (hasDerivAt_leftCdf hAc hc1 hx).div_const _)
    (by
      intro x hx
      exact div_nonneg (muDens_nonneg A c x) (condenserMass_pos hAc hc1).le)
    globalLeftCdf_apply_left globalLeftCdf_apply_right z
  have hR := (globalRightCdfBranch hAc hc1).integral_log_distance_inverse
    (f' := fun x => muDens A c x / condenserMass A c)
    (by
      intro x hx
      unfold globalRightCdf
      convert ((hasDerivAt_const x (leftPlateMass A c)).add
        (hasDerivAt_rightCdf hAc hc1 hx)).div_const (condenserMass A c) using 1
      ring)
    (by
      intro x hx
      exact div_nonneg (muDens_nonneg A c x) (condenserMass_pos hAc hc1).le)
    globalRightCdf_apply_left (globalRightCdf_apply_right hAc hc1) z
  rw [CD005Quantile.integral_mul_div_const] at hL hR
  have hglobalL : (∫ u in (0 : ℝ)..p, Real.log |z - t u|) =
      ∫ u in (0 : ℝ)..p, Real.log |z - (globalLeftCdfBranch hAc hc1).inverse u| := by
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [Set.uIoo_of_le hp0] at hu
    change Real.log |z - t u| = Real.log |z - (globalLeftCdfBranch hAc hc1).inverse u|
    rw [show t u = (globalLeftCdfBranch hAc hc1).inverse u from
      globalQuantile_of_le hAc hc1 hu.2.le]
  have hglobalR : (∫ u in p..(1 : ℝ), Real.log |z - t u|) =
      ∫ u in p..(1 : ℝ), Real.log |z - (globalRightCdfBranch hAc hc1).inverse u| := by
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [Set.uIoo_of_le hp1] at hu
    have hnp : ¬u ≤ p := by linarith [hu.1]
    change Real.log |z - t u| = Real.log |z - (globalRightCdfBranch hAc hc1).inverse u|
    rw [show t u = (globalRightCdfBranch hAc hc1).inverse u from
      globalQuantile_of_not_le hAc hc1 hnp]
  have hpdef : leftFraction A c = p := rfl
  rw [hpdef] at hL hR
  change (∫ u in (0 : ℝ)..1, Real.log |z - t u|) = _
  rw [← hadd, hglobalL, hglobalR, ← hL, ← hR]
  dsimp [globalLogPotential, leftLogPotential, rightLogPotential]
  ring

/-- Potential form of the exterior two-sided nodal estimate. -/
theorem global_nodal_abs_bounds_below_potential {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hz : 1 < z) (n : ℕ) :
    let t := globalQuantile hAc hc1
    let D : ℝ := (n + 1 : ℕ)
    let E : ℝ := (abs (Real.log (abs (z - A))) + abs (Real.log (abs (z - 1)))) / D
    Real.exp (D * (globalLogPotential A c z / condenserMass A c - E)) ≤
        abs ((Lagrange.nodal (Finset.range n)
          (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z) ∧
      abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval z) ≤
        Real.exp (D * (globalLogPotential A c z / condenserMass A c + E)) := by
  have h := global_nodal_abs_bounds_below hAc hc1 hz n
  dsimp only at h ⊢
  rw [global_quantile_log_integral_of_one_lt hAc hc1 hz] at h
  exact h

/-- Ready-to-use m5 nodal estimate for the normalized left-plate quantiles. -/
theorem normalizedLeft_nodal_bound {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    let t := (normalizedLeftCdfBranch hAc hc1).inverse
    let L := (2 * leftDensityScale A c) / leftPlateMass A c
    abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval (t u)) ≤
      Real.exp ((n + 1 : ℕ) *
        ((∫ x in (0 : ℝ)..1, Real.log |t u - t x|) +
          (4 * L + 2 * Real.log (n + 1 : ℕ)) / (n + 1 : ℕ))) := by
  dsimp only
  exact (normalizedLeftQuantileSpec hAc hc1).abs_eval_nodal_le_log hu n

/-- Ready-to-use m5 nodal estimate for the normalized right-plate quantiles. -/
theorem normalizedRight_nodal_bound {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    let t := (normalizedRightCdfBranch hAc hc1).inverse
    let L := (4 * rightDensityScale A c) / rightPlateMass A c
    abs ((Lagrange.nodal (Finset.range n)
        (fun k => t ((k + 1 : ℕ) / (n + 1 : ℕ)))).eval (t u)) ≤
      Real.exp ((n + 1 : ℕ) *
        ((∫ x in (0 : ℝ)..1, Real.log |t u - t x|) +
          (4 * L + 2 * Real.log (n + 1 : ℕ)) / (n + 1 : ℕ))) := by
  dsimp only
  exact (normalizedRightQuantileSpec hAc hc1).abs_eval_nodal_le_log hu n

#print axioms CD005Condenser.normalizedLeftCdf_holder
#print axioms CD005Condenser.normalizedRightCdf_holder
#print axioms CD005Condenser.normalizedLeftQuantileSpec
#print axioms CD005Condenser.normalizedRightQuantileSpec
#print axioms CD005Condenser.normalizedLeft_nodal_bound
#print axioms CD005Condenser.normalizedRight_nodal_bound
#print axioms CD005Condenser.normalizedLeft_quantile_log_integral
#print axioms CD005Condenser.normalizedRight_quantile_log_integral
#print axioms CD005Condenser.globalQuantileSpec
#print axioms CD005Condenser.global_quantile_log_integral
#print axioms CD005Condenser.global_nodal_bound
#print axioms CD005Condenser.globalQuantile_zero
#print axioms CD005Condenser.globalQuantile_one
#print axioms CD005Condenser.global_nodal_abs_bounds_below
#print axioms CD005Condenser.global_quantile_log_integral_of_one_lt
#print axioms CD005Condenser.global_nodal_abs_bounds_below_potential

end CD005Condenser
