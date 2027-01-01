import CondenserUniform
import ModelPoleUnconditional
import MassFinal
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology BigOperators

namespace CD005Upper

open CD005Condenser

lemma rightPlateMass_eq_one_sub_leftFraction {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) :
    rightPlateMass A c = 1 - leftFraction A c := by
  unfold leftFraction
  rw [hM, div_one]
  have h := leftPlateMass_pos hAc hc1
  unfold condenserMass at hM
  linarith

lemma leftFraction_pos' {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) : 0 < leftFraction A c := by
  unfold leftFraction
  rw [hM, div_one]
  exact leftPlateMass_pos hAc hc1

lemma leftPlateMass_eq_leftFraction {A c : ℝ}
    (hM : condenserMass A c = 1) : leftPlateMass A c = leftFraction A c := by
  unfold leftFraction
  rw [hM, div_one]

lemma normalizedLeftCdf_eq {A c x : ℝ} :
    normalizedLeftCdf A c x = leftCdf A c x / leftPlateMass A c := rfl

lemma globalQuantile_eq_normLeft {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) (hu : u ∈ Set.Icc (0 : ℝ) (leftFraction A c)) :
    globalQuantile hAc hc1 u =
      (normalizedLeftCdfBranch hAc hc1).inverse (u / leftFraction A c) := by
  have hp : 0 < leftFraction A c := leftFraction_pos' hAc hc1 hM
  set w : ℝ := (normalizedLeftCdfBranch hAc hc1).inverse (u / leftFraction A c)
  have hnorm_mem : u / leftFraction A c ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hu.1 hp.le
    · rw [div_le_one hp]; exact hu.2
  have hwmem : w ∈ Set.Icc A c := by
    apply (normalizedLeftCdfBranch hAc hc1).inverse_mem
    rwa [normalizedLeftCdf_apply_left, normalizedLeftCdf_apply_right hAc hc1]
  have happly : normalizedLeftCdf A c w = u / leftFraction A c := by
    apply (normalizedLeftCdfBranch hAc hc1).apply_inverse
    rwa [normalizedLeftCdf_apply_left, normalizedLeftCdf_apply_right hAc hc1]
  have hp' : leftPlateMass A c = leftFraction A c := leftPlateMass_eq_leftFraction hM
  have hleftcdf : leftCdf A c w = u := by
    rw [normalizedLeftCdf_eq, hp'] at happly
    exact (div_left_inj₀ hp.ne').mp happly
  have hglobal : globalLeftCdf A c w = u := by
    unfold globalLeftCdf
    rw [hM, div_one, hleftcdf]
  have hinv : (globalLeftCdfBranch hAc hc1).inverse u = w := by
    have hmemL := (globalLeftCdfBranch hAc hc1).inverse_apply hwmem
    rw [hglobal] at hmemL
    exact hmemL
  rw [globalQuantile_of_le hAc hc1 hu.2]
  exact hinv

end CD005Upper

namespace CD005Upper

open CD005Condenser

lemma normalizedRightCdf_eq {A c x : ℝ} :
    normalizedRightCdf A c x = rightCdf A c x / rightPlateMass A c := rfl

lemma globalQuantile_eq_normRight {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) (hu : u ∈ Set.Icc (leftFraction A c) (1 : ℝ))
    (hpu : leftFraction A c < u) :
    globalQuantile hAc hc1 u =
      (normalizedRightCdfBranch hAc hc1).inverse
        ((u - leftFraction A c) / (1 - leftFraction A c)) := by
  have hp : leftFraction A c < 1 := leftFraction_lt_one hAc hc1
  have hq : 0 < 1 - leftFraction A c := by linarith
  set v : ℝ := (u - leftFraction A c) / (1 - leftFraction A c) with hvdef
  have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · apply div_nonneg (by linarith [hu.1]) hq.le
    · rw [div_le_one hq]
      linarith [hu.2]
  set w : ℝ := (normalizedRightCdfBranch hAc hc1).inverse v
  have hwmem : w ∈ Set.Icc (-1 : ℝ) 1 := by
    apply (normalizedRightCdfBranch hAc hc1).inverse_mem
    rwa [normalizedRightCdf_apply_left, normalizedRightCdf_apply_right hAc hc1]
  have happly : normalizedRightCdf A c w = v := by
    apply (normalizedRightCdfBranch hAc hc1).apply_inverse
    rwa [normalizedRightCdf_apply_left, normalizedRightCdf_apply_right hAc hc1]
  have hrp : rightPlateMass A c = 1 - leftFraction A c :=
    rightPlateMass_eq_one_sub_leftFraction hAc hc1 hM
  have hrp_pos : 0 < rightPlateMass A c := by rw [hrp]; exact hq
  have hrightcdf : rightCdf A c w = u - leftFraction A c := by
    rw [normalizedRightCdf_eq, hrp] at happly
    have := (div_left_inj₀ hq.ne').mp happly
    linarith
  have hlpm : leftPlateMass A c = leftFraction A c :=
    leftPlateMass_eq_leftFraction hM
  have hglobal : globalRightCdf A c w = u := by
    unfold globalRightCdf
    rw [hM, div_one, hrightcdf, hlpm]
    ring
  have hinv : (globalRightCdfBranch hAc hc1).inverse u = w := by
    have hmemR := (globalRightCdfBranch hAc hc1).inverse_apply hwmem
    rw [hglobal] at hmemR
    exact hmemR
  rw [globalQuantile_of_not_le hAc hc1 (not_le.mpr hpu)]
  exact hinv

end CD005Upper

namespace CD005Upper

open CD005Condenser

lemma glp_eq_gap_integral {A c z : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) :
    globalLogPotential A c z =
      (∫ u in (0 : ℝ)..leftFraction A c, Real.log (z - globalQuantile hAc hc1 u)) +
      (∫ u in leftFraction A c..(1 : ℝ), Real.log (globalQuantile hAc hc1 u - z)) := by
  set t := globalQuantile hAc hc1 with ht
  set p := leftFraction A c with hpdef
  have hp0 : 0 < p := leftFraction_pos' hAc hc1 hM
  have hp1 : p < 1 := leftFraction_lt_one hAc hc1
  have hq0 : 0 < 1 - p := by linarith
  have hp_eq : leftPlateMass A c = p := leftPlateMass_eq_leftFraction hM
  have hrp : rightPlateMass A c = 1 - p := rightPlateMass_eq_one_sub_leftFraction hAc hc1 hM
  -- left integral
  have hscaleL : (∫ u in (0 : ℝ)..p, Real.log (z - t u))
      = p * (∫ v in (0 : ℝ)..1, Real.log (z - t (p * v))) := by
    have h := intervalIntegral.integral_comp_mul_left
      (f := fun u => Real.log (z - t u)) (a := (0 : ℝ)) (b := 1) hp0.ne'
    -- h : ∫ x in 0..1, f (p * x) = p⁻¹ • ∫ x in p * 0..p * 1, f x
    rw [mul_zero, mul_one, smul_eq_mul] at h
    have hmul := congrArg (fun y => p * y) h
    field_simp [hp0.ne'] at hmul
    linarith
  have hleft_congr : (∫ v in (0 : ℝ)..1, Real.log (z - t (p * v)))
      = ∫ v in (0 : ℝ)..1, Real.log |z - (normalizedLeftCdfBranch hAc hc1).inverse v| := by
    apply intervalIntegral.integral_congr_uIoo
    intro v hv
    change Real.log (z - t (p * v)) = Real.log |z - (normalizedLeftCdfBranch hAc hc1).inverse v|
    rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
    have hvI : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
    have hpv : p * v ∈ Set.Icc (0 : ℝ) p := by
      constructor <;> nlinarith [hv.1, hv.2, hp0]
    have hgt : t (p * v) = (normalizedLeftCdfBranch hAc hc1).inverse v := by
      have := globalQuantile_eq_normLeft hAc hc1 hM hpv
      rw [mul_div_cancel_left₀ _ hp0.ne'] at this
      exact this
    rw [hgt]
    exact (Real.log_abs (z - (normalizedLeftCdfBranch hAc hc1).inverse v)).symm
  have hleft_eval : (∫ v in (0 : ℝ)..1, Real.log |z - (normalizedLeftCdfBranch hAc hc1).inverse v|)
      = leftLogPotential A c z / leftPlateMass A c :=
    normalizedLeft_quantile_log_integral hAc hc1
  have hleft_final : (∫ u in (0 : ℝ)..p, Real.log (z - t u)) = leftLogPotential A c z := by
    rw [hscaleL, hleft_congr, hleft_eval, ← hp_eq]
    field_simp [leftPlateMass_pos hAc hc1 |>.ne']
  -- right integral
  have hscaleR : (∫ u in p..(1 : ℝ), Real.log (t u - z))
      = (1 - p) * (∫ v in (0 : ℝ)..1, Real.log (t (p + (1 - p) * v) - z)) := by
    have h := intervalIntegral.integral_comp_add_mul
      (f := fun u => Real.log (t u - z)) (a := (0 : ℝ)) (b := 1) hq0.ne' p
    -- h : ∫ x in 0..1, f (p + (1-p)*x) = (1-p)⁻¹ • ∫ x in p+(1-p)*0..p+(1-p)*1, f x
    have h' : (∫ x in (0 : ℝ)..1, Real.log (t (p + (1 - p) * x) - z))
        = (1 - p)⁻¹ * (∫ x in p..p + (1 - p), Real.log (t x - z)) := by
      simpa [smul_eq_mul, mul_one, add_zero, add_comm, add_left_comm, add_assoc] using h
    have hp1' : p + (1 - p) = 1 := by ring
    rw [hp1'] at h'
    have hmul := congrArg (fun y => (1 - p) * y) h'
    field_simp [hq0.ne'] at hmul
    linarith
  have hright_congr : (∫ v in (0 : ℝ)..1, Real.log (t (p + (1 - p) * v) - z))
      = ∫ v in (0 : ℝ)..1, Real.log |z - (normalizedRightCdfBranch hAc hc1).inverse v| := by
    apply intervalIntegral.integral_congr_uIoo
    intro v hv
    change Real.log (t (p + (1 - p) * v) - z) = Real.log |z - (normalizedRightCdfBranch hAc hc1).inverse v|
    rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
    have hvI : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
    have hup : p < p + (1 - p) * v := by nlinarith [hv.1, hq0]
    have hu1 : p + (1 - p) * v ≤ 1 := by nlinarith [hv.2, hq0, hp1]
    have hmem : p + (1 - p) * v ∈ Set.Icc p 1 := ⟨hup.le, hu1⟩
    have hgt : t (p + (1 - p) * v) = (normalizedRightCdfBranch hAc hc1).inverse v := by
      have := globalQuantile_eq_normRight hAc hc1 hM hmem hup
      have hcalc : (p + (1 - p) * v - p) / (1 - p) = v := by
        field_simp [hq0.ne']; ring
      rwa [hcalc] at this
    rw [hgt]
    have hmemR : (normalizedRightCdfBranch hAc hc1).inverse v ∈ Set.Icc (-1 : ℝ) 1 := by
      apply (normalizedRightCdfBranch hAc hc1).inverse_mem
      rw [normalizedRightCdf_apply_left, normalizedRightCdf_apply_right hAc hc1]
      exact hvI
    have hlog : Real.log ((normalizedRightCdfBranch hAc hc1).inverse v - z)
        = Real.log |z - (normalizedRightCdfBranch hAc hc1).inverse v| := by
      rw [abs_sub_comm, Real.log_abs]
    exact hlog
  have hright_eval : (∫ v in (0 : ℝ)..1, Real.log |z - (normalizedRightCdfBranch hAc hc1).inverse v|)
      = rightLogPotential A c z / rightPlateMass A c :=
    normalizedRight_quantile_log_integral hAc hc1
  have hright_final : (∫ u in p..(1 : ℝ), Real.log (t u - z)) = rightLogPotential A c z := by
    rw [hscaleR, hright_congr, hright_eval, ← hrp]
    field_simp [rightPlateMass_pos hAc hc1 |>.ne']
  rw [globalLogPotential, hleft_final, hright_final]

end CD005Upper

namespace CD005Upper

/-- Right-endpoint Riemann upper bound for an antitone function on `[0,m/D]`. -/
lemma sum_range_antitone_le_integral {D : ℕ} (hD : 0 < D) {m : ℕ} (hm : m ≤ D)
    {g : ℝ → ℝ} (hanti : AntitoneOn g (Set.Icc (0 : ℝ) ((m : ℝ) / D))) :
    (∑ k ∈ Finset.range m, g (((k + 1 : ℕ) : ℝ) / D)) ≤
      (D : ℝ) * (∫ u in (0 : ℝ)..((m : ℝ) / D), g u) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  have hstep : ∀ k ∈ Finset.range m,
      g (((k + 1 : ℕ) : ℝ) / D) ≤
        (D : ℝ) * (∫ u in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D), g u) := by
    intro k hk
    have hkm : k + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / D := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) / D ≤ (m : ℝ) / D := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      exact_mod_cast hkm
    have hle : ((k : ℝ) / D) ≤ (((k + 1 : ℕ) : ℝ) / D) := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      push_cast; linarith
    have hsub : Set.Icc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) ⊆
        Set.Icc (0 : ℝ) ((m : ℝ) / D) := by
      intro x hx
      exact ⟨hk0.trans hx.1, hx.2.trans hk1⟩
    have hanti_cell : AntitoneOn g (Set.Icc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D)) :=
      hanti.mono hsub
    have hint : IntervalIntegrable g volume ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) := by
      have ha : AntitoneOn g (Set.uIcc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D)) := by
        rwa [Set.uIcc_of_le hle]
      exact ha.intervalIntegrable (μ := volume)
    have hconst : IntervalIntegrable (fun _ : ℝ => g (((k + 1 : ℕ) : ℝ) / D))
        volume ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) := intervalIntegrable_const
    have hbcell : (((k + 1 : ℕ) : ℝ) / D) ∈
        Set.Icc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) := ⟨hle, le_rfl⟩
    have hmono := intervalIntegral.integral_mono_on hle hconst hint
      (fun x hx => hanti_cell hx hbcell hx.2)
    have hci : (∫ _x in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D),
        g (((k + 1 : ℕ) : ℝ) / D)) =
        ((((k + 1 : ℕ) : ℝ) / D) - (k : ℝ) / D) * g (((k + 1 : ℕ) : ℝ) / D) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : ((((k + 1 : ℕ) : ℝ) / D) - (k : ℝ) / D) = 1 / (D : ℝ) := by
      push_cast
      field_simp [hDpos.ne']
      ring
    rw [hci, hdiff] at hmono
    have hmul : (D : ℝ) * (1 / (D : ℝ) * g (((k + 1 : ℕ) : ℝ) / D)) =
        g (((k + 1 : ℕ) : ℝ) / D) := by field_simp [hDpos.ne']
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hmono hDpos.le
  have hsum := Finset.sum_le_sum (fun k hk => hstep k hk)
  have hint_all : ∀ k < m, IntervalIntegrable g volume ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) := by
    intro k hk
    have hkm : k + 1 ≤ m := Nat.succ_le_of_lt hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / D := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) / D ≤ (m : ℝ) / D := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      exact_mod_cast hkm
    have hle : ((k : ℝ) / D) ≤ (((k + 1 : ℕ) : ℝ) / D) := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      push_cast; linarith
    have hsub : Set.Icc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) ⊆
        Set.Icc (0 : ℝ) ((m : ℝ) / D) := by
      intro x hx
      exact ⟨hk0.trans hx.1, hx.2.trans hk1⟩
    have ha : AntitoneOn g (Set.uIcc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D)) := by
      rw [Set.uIcc_of_le hle]
      exact hanti.mono hsub
    exact ha.intervalIntegrable (μ := volume)
  have hsplit : (∑ k ∈ Finset.range m,
        ∫ u in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D), g u) =
      ∫ u in (0 : ℝ)..((m : ℝ) / D), g u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := g) (μ := volume) (a := fun k : ℕ => (k : ℝ) / D) (n := m) hint_all
    simpa using h
  calc (∑ k ∈ Finset.range m, g (((k + 1 : ℕ) : ℝ) / D))
      ≤ ∑ k ∈ Finset.range m,
          ((D : ℝ) * (∫ u in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D), g u)) := hsum
    _ = (D : ℝ) * (∑ k ∈ Finset.range m,
          ∫ u in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D), g u) := by
          rw [Finset.mul_sum]
    _ = (D : ℝ) * (∫ u in (0 : ℝ)..((m : ℝ) / D), g u) := by rw [hsplit]

end CD005Upper

namespace CD005Upper

lemma sum_Ico_monotone_le_integral {D : ℕ} (hD : 0 < D) {a b : ℕ} (hab : a ≤ b)
    (hbD : b ≤ D) {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Set.Icc ((a : ℝ) / D) ((b : ℝ) / D))) :
    (∑ k ∈ Finset.Ico a b, h (((k + 1 : ℕ) : ℝ) / D)) ≤
      (D : ℝ) * (∫ u in ((a : ℝ) / D)..((b : ℝ) / D), h u) +
        (h ((b : ℝ) / D) - h ((a : ℝ) / D)) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hstep : ∀ k ∈ Finset.Ico a b,
      h (((k + 1 : ℕ) : ℝ) / D) ≤
        (D : ℝ) * (∫ u in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D), h u) +
          (h (((k + 1 : ℕ) : ℝ) / D) - h ((k : ℝ) / D)) := by
    intro k hk
    have hkab := Finset.mem_Ico.mp hk
    have hkb : k + 1 ≤ b := Nat.succ_le_of_lt hkab.2
    have hk0 : (a : ℝ) / D ≤ (k : ℝ) / D := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      exact_mod_cast hkab.1
    have hk1 : ((k + 1 : ℕ) : ℝ) / D ≤ (b : ℝ) / D := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      exact_mod_cast hkb
    have hle : ((k : ℝ) / D) ≤ (((k + 1 : ℕ) : ℝ) / D) := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      push_cast; linarith
    have hsub : Set.Icc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) ⊆
        Set.Icc ((a : ℝ) / D) ((b : ℝ) / D) := by
      intro x hx
      exact ⟨hk0.trans hx.1, hx.2.trans hk1⟩
    have hmono_cell : MonotoneOn h (Set.Icc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D)) :=
      hmono.mono hsub
    have ha : MonotoneOn h (Set.uIcc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D)) := by
      rwa [Set.uIcc_of_le hle]
    have hint : IntervalIntegrable h volume ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) :=
      ha.intervalIntegrable (μ := volume)
    have hconst : IntervalIntegrable (fun _ : ℝ => h ((k : ℝ) / D))
        volume ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) := intervalIntegrable_const
    have hacell : ((k : ℝ) / D) ∈
        Set.Icc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) := ⟨le_rfl, hle⟩
    have hmono_int := intervalIntegral.integral_mono_on hle hconst hint
      (fun x hx => hmono_cell hacell hx hx.1)
    have hci : (∫ _x in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D),
        h ((k : ℝ) / D)) =
        ((((k + 1 : ℕ) : ℝ) / D) - (k : ℝ) / D) * h ((k : ℝ) / D) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : ((((k + 1 : ℕ) : ℝ) / D) - (k : ℝ) / D) = 1 / (D : ℝ) := by
      push_cast
      field_simp [hDpos.ne']
      ring
    rw [hci, hdiff] at hmono_int
    have hmul : (D : ℝ) * (1 / (D : ℝ) * h ((k : ℝ) / D)) = h ((k : ℝ) / D) := by
      field_simp [hDpos.ne']
    have hlow : h ((k : ℝ) / D) ≤ (D : ℝ) * (∫ u in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D), h u) := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hmono_int hDpos.le
    linarith
  have hsum := Finset.sum_le_sum (fun k hk => hstep k hk)
  have hint_all : ∀ k ∈ Finset.Ico a b,
      IntervalIntegrable h volume ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) := by
    intro k hk
    have hkab := Finset.mem_Ico.mp hk
    have hkb : k + 1 ≤ b := Nat.succ_le_of_lt hkab.2
    have hk0 : (a : ℝ) / D ≤ (k : ℝ) / D := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      exact_mod_cast hkab.1
    have hk1 : ((k + 1 : ℕ) : ℝ) / D ≤ (b : ℝ) / D := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      exact_mod_cast hkb
    have hle : ((k : ℝ) / D) ≤ (((k + 1 : ℕ) : ℝ) / D) := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      push_cast; linarith
    have hsub : Set.Icc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D) ⊆
        Set.Icc ((a : ℝ) / D) ((b : ℝ) / D) := by
      intro x hx
      exact ⟨hk0.trans hx.1, hx.2.trans hk1⟩
    have ha : MonotoneOn h (Set.uIcc ((k : ℝ) / D) (((k + 1 : ℕ) : ℝ) / D)) := by
      rw [Set.uIcc_of_le hle]
      exact hmono.mono hsub
    exact ha.intervalIntegrable (μ := volume)
  have hsplit : (∑ k ∈ Finset.Ico a b,
        ∫ u in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D), h u) =
      ∫ u in ((a : ℝ) / D)..((b : ℝ) / D), h u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
      (a := fun k : ℕ => (k : ℝ) / D) (m := a) (n := b) hab
      (by
        intro k hk
        exact hint_all k (Finset.mem_Ico.mpr hk))
    simpa using h
  have htele : (∑ k ∈ Finset.Ico a b,
        (h (((k + 1 : ℕ) : ℝ) / D) - h ((k : ℝ) / D))) =
      h ((b : ℝ) / D) - h ((a : ℝ) / D) := by
    exact Finset.sum_Ico_sub (fun k : ℕ => h ((k : ℝ) / D)) hab
  calc (∑ k ∈ Finset.Ico a b, h (((k + 1 : ℕ) : ℝ) / D))
      ≤ ∑ k ∈ Finset.Ico a b,
          ((D : ℝ) * (∫ u in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D), h u) +
            (h (((k + 1 : ℕ) : ℝ) / D) - h ((k : ℝ) / D))) := hsum
    _ = (D : ℝ) * (∑ k ∈ Finset.Ico a b,
          ∫ u in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D), h u) +
        (∑ k ∈ Finset.Ico a b,
          (h (((k + 1 : ℕ) : ℝ) / D) - h ((k : ℝ) / D))) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (D : ℝ) * (∫ u in ((a : ℝ) / D)..((b : ℝ) / D), h u) +
        (h ((b : ℝ) / D) - h ((a : ℝ) / D)) := by rw [hsplit, htele]

end CD005Upper

namespace CD005Upper

open CD005Condenser

lemma globalQuantile_mem_left {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu : u ∈ Set.Icc (0 : ℝ) (leftFraction A c)) :
    globalQuantile hAc hc1 u ∈ Set.Icc A c := by
  rw [globalQuantile_of_le hAc hc1 hu.2]
  apply (globalLeftCdfBranch hAc hc1).inverse_mem
  rw [globalLeftCdf_apply_left, globalLeftCdf_apply_right]
  exact hu

lemma globalQuantile_leftFraction {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    globalQuantile hAc hc1 (leftFraction A c) = c := by
  rw [globalQuantile_of_le hAc hc1 le_rfl]
  have h := (globalLeftCdfBranch hAc hc1).inverse_apply
    (show c ∈ Set.Icc A c from ⟨hAc.le, le_rfl⟩)
  rwa [globalLeftCdf_apply_right] at h

lemma globalQuantile_gt_neg_one {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu : leftFraction A c < u) (hu1 : u ≤ 1) :
    (-1 : ℝ) < globalQuantile hAc hc1 u := by
  rw [globalQuantile_of_not_le hAc hc1 (not_le.mpr hu)]
  have hmem : (globalRightCdfBranch hAc hc1).inverse u ∈ Set.Icc (-1 : ℝ) 1 := by
    apply (globalRightCdfBranch hAc hc1).inverse_mem
    rw [globalRightCdf_apply_left, globalRightCdf_apply_right hAc hc1]
    exact ⟨hu.le, hu1⟩
  have happ : globalRightCdf A c ((globalRightCdfBranch hAc hc1).inverse u) = u := by
    apply (globalRightCdfBranch hAc hc1).apply_inverse
    rw [globalRightCdf_apply_left, globalRightCdf_apply_right hAc hc1]
    exact ⟨hu.le, hu1⟩
  have hne : (globalRightCdfBranch hAc hc1).inverse u ≠ -1 := by
    intro hEq
    rw [hEq, globalRightCdf_apply_left] at happ
    have hp0 : 0 < leftFraction A c := leftFraction_pos hAc hc1
    linarith
  exact lt_of_le_of_ne hmem.1 (Ne.symm hne)

lemma globalQuantile_le_one {A c u : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    globalQuantile hAc hc1 u ≤ 1 := by
  have hmem := globalQuantile_mem_support hAc hc1 (u := u) ⟨hu0, hu1⟩
  rcases hmem with h | h
  · linarith [h.2, hc1]
  · exact h.2

lemma gap_g_antitone {A c z : ℝ} (hAc : A < c) (hc1 : c < -1) (hz : c < z) :
    AntitoneOn (fun u => Real.log (z - globalQuantile hAc hc1 u))
      (Set.Icc (0 : ℝ) (leftFraction A c)) := by
  intro u hu v hv huv
  have hmono := monotoneOn_globalQuantile hAc hc1
  have htu : globalQuantile hAc hc1 u ≤ c := (globalQuantile_mem_left hAc hc1 hu).2
  have htv : globalQuantile hAc hc1 v ≤ c := (globalQuantile_mem_left hAc hc1 hv).2
  have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (leftFraction_le_one hAc hc1)⟩
  have hv1 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans (leftFraction_le_one hAc hc1)⟩
  have huv' : globalQuantile hAc hc1 u ≤ globalQuantile hAc hc1 v :=
    hmono hu1 hv1 huv
  have hpos2 : 0 < z - globalQuantile hAc hc1 v := by linarith
  exact Real.log_le_log hpos2 (by linarith [huv'])

lemma gap_h_monotone {A c z : ℝ} (hAc : A < c) (hc1 : c < -1) (hz : z < -1) :
    MonotoneOn (fun u => if u ≤ leftFraction A c then Real.log (-1 - z)
      else Real.log (globalQuantile hAc hc1 u - z))
      (Set.Icc (leftFraction A c) (1 : ℝ)) := by
  intro u hu v hv huv
  dsimp only
  have hp1 : leftFraction A c < 1 := leftFraction_lt_one hAc hc1
  have hmono := monotoneOn_globalQuantile hAc hc1
  have hmemu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨(leftFraction_nonneg hAc hc1).trans hu.1, hu.2⟩
  have hmemv : v ∈ Set.Icc (0 : ℝ) 1 := ⟨(leftFraction_nonneg hAc hc1).trans hv.1, hv.2⟩
  by_cases hup : u ≤ leftFraction A c
  · rw [ite_eq_left hup]
    by_cases hvp : v ≤ leftFraction A c
    · rw [ite_eq_left hvp]
    · rw [ite_eq_right hvp]
      have hgt := globalQuantile_gt_neg_one hAc hc1 (not_le.mp hvp) hv.2
      exact Real.log_le_log (by linarith) (by linarith)
  · have hup' : leftFraction A c < u := not_le.mp hup
    have hvp' : leftFraction A c < v := lt_of_lt_of_le hup' huv
    rw [ite_eq_right hup, ite_eq_right (not_le.mpr hvp')]
    have hgu := globalQuantile_gt_neg_one hAc hc1 hup' hu.2
    have hgv := globalQuantile_gt_neg_one hAc hc1 hvp' hv.2
    have hle : globalQuantile hAc hc1 u ≤ globalQuantile hAc hc1 v := hmono hmemu hmemv huv
    exact Real.log_le_log (by linarith) (by linarith)

end CD005Upper

namespace CD005Upper

open CD005Condenser

lemma glp_antitoneOn_gap {A c : ℝ} (hAc : A < c) (hc1 : c < -1) {R : ℝ} (hR1 : 1 < R) :
    AntitoneOn (globalLogPotential A c) (Set.Icc c (-1)) := by
  have hU := CD005Nodal.potentialSpec_globalLogPotential_unconditional hAc hc1 hR1
  refine antitoneOn_of_deriv_nonpos (convex_Icc c (-1)) hU.hcont_gap ?_ ?_
  · rw [interior_Icc]
    intro x hx
    exact (hU.hderiv_gap x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have hder := hU.hderiv_gap x hx
    rw [hder.deriv]
    have hQ : 0 < Q A c x := by
      unfold Q
      have h1 : 0 < x - A := by linarith [hx.1, hAc]
      have h2 : 0 < x - c := by linarith [hx.1]
      have h3 : 0 < x * x - 1 := by nlinarith [hx.2]
      positivity
    have hsq : 0 < Real.sqrt (Q A c x) := Real.sqrt_pos_of_pos hQ
    have hxc : 0 < x - c := by linarith [hx.1]
    exact neg_nonpos.mpr (div_nonneg hxc.le hsq.le)

end CD005Upper

namespace CD005Upper

open CD005Condenser

lemma sum_Ico_eq_head_add {m n : ℕ} (hmn : m < n) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Ico m n, f k) = f m + ∑ k ∈ Finset.Ico (m + 1) n, f k := by
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  have hnm : n - m = (n - (m + 1)) + 1 := by omega
  rw [hnm]
  conv_rhs => rw [add_comm]
  rw [Finset.sum_range_succ']
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  omega

end CD005Upper

namespace CD005Upper

open CD005Condenser

lemma mul_ge_neg_abs {c a : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : -|a| ≤ c * a := by
  have h := neg_abs_le a
  have hc := mul_le_mul_of_nonneg_left h h0
  have hcl : c * |a| ≤ |a| := by simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg a)
  nlinarith [hc, hcl]

lemma integral_ge_length_mul_of_const {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable f volume a b) (hf : ∀ x ∈ Set.Icc a b, c ≤ f x) :
    (b - a) * c ≤ ∫ u in a..b, f u := by
  have hconst : IntervalIntegrable (fun _ : ℝ => c) volume a b := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hab hconst hint hf
  have hci : (∫ _x in a..b, c) = (b - a) * c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rwa [hci] at hmono

/-- Discrete Riemann-sum comparison in the gap: the sampled logarithmic
potential of the grid nodes is bounded by `D` times the continuous potential
plus an explicit endpoint error. -/
lemma gap_sum_le_integral {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {m : ℕ} (hm : m = Nat.floor (((n + 1 : ℕ) : ℝ) * p))
    {g h : ℝ → ℝ}
    (hganti : AntitoneOn g (Set.Icc (0 : ℝ) p))
    (hmono : MonotoneOn h (Set.Icc p (1 : ℝ)))
    (hgint : IntervalIntegrable g volume (0 : ℝ) p)
    (hhint : IntervalIntegrable h volume p (1 : ℝ))
    {gp hp h1 : ℝ}
    (hgp : g p = gp) (hhp : h p = hp) (hh1 : h (1 : ℝ) = h1) :
    ((∑ k ∈ Finset.range m, g (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) +
        (∑ k ∈ Finset.Ico m n, h (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))) ≤
      ((n + 1 : ℕ) : ℝ) *
          ((∫ u in (0 : ℝ)..p, g u) + (∫ u in p..(1 : ℝ), h u)) +
        (3 * |h1| + 3 * |hp| + |gp|) := by
  set Dr : ℝ := ((n + 1 : ℕ) : ℝ) with hDrdef
  have hDr : 0 < Dr := by rw [hDrdef]; positivity
  have hm_le_n : m ≤ n := by
    rw [hm]
    have hlt : Dr * p < ((n + 1 : ℕ) : ℝ) := by rw [hDrdef]; nlinarith
    have h := (Nat.floor_lt (by positivity : (0 : ℝ) ≤ Dr * p)).mpr hlt
    omega
  have hmD : (m : ℝ) ≤ Dr * p := by rw [hm]; exact Nat.floor_le (by positivity)
  have hmp1 : Dr * p < (m : ℝ) + 1 := by
    rw [hm]; simpa [hDrdef] using (Nat.lt_floor_add_one (Dr * p))
  have hm_le_D : m ≤ n + 1 := by omega
  have sub_g : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ p → IntervalIntegrable g volume a b := by
    intro a b ha hab hbp
    apply hgint.mono_set
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hp0]
    exact Set.Icc_subset_Icc ha hbp
  have hle_p1 : p ≤ (1 : ℝ) := hp1.le
  have sub_h : ∀ {a b : ℝ}, p ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable h volume a b := by
    intro a b ha hab hb1
    apply hhint.mono_set
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hle_p1]
    exact Set.Icc_subset_Icc ha hb1
  have hmdiv0 : (0 : ℝ) ≤ (m : ℝ) / Dr := by positivity
  have hmp : (m : ℝ) / Dr ≤ p := by rw [div_le_iff₀ hDr]; linarith [hmD]
  have hleft' : (∑ k ∈ Finset.range m,
        g (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) ≤
      Dr * (∫ u in (0 : ℝ)..((m : ℝ) / Dr), g u) := by
    have hanti_sub : AntitoneOn g (Set.Icc (0 : ℝ) ((m : ℝ) / Dr)) :=
      hganti.mono (by
        intro x hx
        exact ⟨hx.1, hx.2.trans hmp⟩)
    have hleft := sum_range_antitone_le_integral (by omega : 0 < n + 1) hm_le_D hanti_sub
    simpa [hDrdef] using hleft
  have hgap_len : Dr * (p - (m : ℝ) / Dr) ≤ 1 := by
    have h1 : p - (m : ℝ) / Dr < 1 / Dr := by
      have heq : p - (m : ℝ) / Dr = (Dr * p - (m : ℝ)) / Dr := by
        field_simp [hDr.ne']
      rw [heq, div_lt_div_iff_of_pos_right hDr]
      linarith [hmp1]
    have h0 : 0 ≤ p - (m : ℝ) / Dr := by linarith
    have := mul_le_mul_of_nonneg_left h1.le hDr.le
    rwa [mul_one_div_cancel hDr.ne'] at this
  -- the lower bound on a gap integral of g
  have hgap_lower : (Dr * (∫ u in ((m : ℝ) / Dr)..p, g u)) ≥ -|gp| := by
    have hlow := integral_ge_length_mul_of_const (c := gp) hmp
      (sub_g (a := (m : ℝ) / Dr) (b := p) hmdiv0 hmp le_rfl)
      (fun x hx => by
        have hx' : x ∈ Set.Icc ((m : ℝ) / Dr) p := hx
        rw [← hgp]
        exact hganti ⟨hmdiv0.trans hx'.1, hx'.2⟩ ⟨hp0, le_rfl⟩ hx'.2)
    have hlen0 : 0 ≤ p - (m : ℝ) / Dr := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlow hDr.le
    have hprod := mul_ge_neg_abs (a := gp) (mul_nonneg hDr.le hlen0) hgap_len
    have heq : Dr * ((p - (m : ℝ) / Dr) * gp) = Dr * (p - (m : ℝ) / Dr) * gp := by ring
    linarith [hmul, hprod, heq]
  rcases Nat.eq_or_lt_of_le hm_le_n with hmn | hmn
  · -- all nodes on the left plate
    have hsum0 : ∑ k ∈ Finset.Ico m n,
        h (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) = 0 := by
      rw [hmn]; simp
    have hp_ge : (n : ℝ) / Dr ≤ p := by
      rw [div_le_iff₀ hDr]; rw [hmn] at hmD; linarith
    have hg_split : (∫ u in (0 : ℝ)..p, g u) =
        (∫ u in (0 : ℝ)..((n : ℝ) / Dr), g u) + ∫ u in ((n : ℝ) / Dr)..p, g u := by
      have hi0 := sub_g (a := 0) (b := (n : ℝ) / Dr) le_rfl (by positivity) hp_ge
      exact (intervalIntegral.integral_add_adjacent_intervals hi0
        (sub_g (a := (n : ℝ) / Dr) (b := p) (by positivity) hp_ge le_rfl)).symm
    have hgp_gap : Dr * (∫ u in ((n : ℝ) / Dr)..p, g u) ≥ -|gp| := by
      have hlow := integral_ge_length_mul_of_const (c := gp) hp_ge
        (sub_g (a := (n : ℝ) / Dr) (b := p) (by positivity) hp_ge le_rfl)
        (fun x hx => by
          have hx' : x ∈ Set.Icc ((n : ℝ) / Dr) p := hx
          rw [← hgp]
          exact hganti ⟨(div_nonneg (Nat.cast_nonneg n) hDr.le).trans hx'.1, hx'.2⟩ ⟨hp0, le_rfl⟩ hx'.2)
      have hlen : Dr * (p - (n : ℝ) / Dr) ≤ 1 := by
        have h1 : p - (n : ℝ) / Dr ≤ 1 / Dr := by
          have hDn : ((n : ℝ) + 1) = Dr := by rw [hDrdef]; push_cast; ring
          have hfrac : (n : ℝ) / Dr = 1 - 1 / Dr := by
            rw [← hDn]; field_simp [hDr.ne']; ring
          linarith [hp1]
        have := mul_le_mul_of_nonneg_left h1 hDr.le
        rwa [mul_one_div_cancel hDr.ne'] at this
      have h0 : 0 ≤ p - (n : ℝ) / Dr := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlow hDr.le
      have hprod := mul_ge_neg_abs (a := gp) (mul_nonneg hDr.le h0) hlen
      have heq : Dr * ((p - (n : ℝ) / Dr) * gp) = Dr * (p - (n : ℝ) / Dr) * gp := by ring
      linarith [hmul, hprod, heq]
    have hh_lower : Dr * (∫ u in p..(1 : ℝ), h u) ≥ -|hp| := by
      have hlow := integral_ge_length_mul_of_const (c := hp) hle_p1 hhint
        (fun x hx => by rw [← hhp]; exact hmono ⟨le_rfl, hle_p1⟩ hx hx.1)
      have hlen : Dr * (1 - p) ≤ 1 := by
        have h1 : 1 - p ≤ 1 / Dr := by
          have hDn : ((n : ℝ) + 1) = Dr := by rw [hDrdef]; push_cast; ring
          have hfrac : (n : ℝ) / Dr = 1 - 1 / Dr := by
            rw [← hDn]; field_simp [hDr.ne']; ring
          linarith [hp_ge]
        have := mul_le_mul_of_nonneg_left h1 hDr.le
        rwa [mul_one_div_cancel hDr.ne'] at this
      have h0 : 0 ≤ 1 - p := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlow hDr.le
      have hprod := mul_ge_neg_abs (a := hp) (mul_nonneg hDr.le h0) hlen
      have heq : Dr * ((1 - p) * hp) = Dr * (1 - p) * hp := by ring
      linarith [hmul, hprod, heq]
    have hglp : Dr * ((∫ u in (0 : ℝ)..p, g u) + ∫ u in p..(1 : ℝ), h u) =
        Dr * (∫ u in (0 : ℝ)..((n : ℝ) / Dr), g u) +
          (Dr * (∫ u in ((n : ℝ) / Dr)..p, g u) +
            Dr * (∫ u in p..(1 : ℝ), h u)) := by
      rw [hg_split]; ring
    have hleft_ineq : (∑ k ∈ Finset.range m,
        g (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) ≤
        Dr * ((∫ u in (0 : ℝ)..p, g u) + ∫ u in p..(1 : ℝ), h u) +
          (3 * |h1| + 3 * |hp| + |gp|) := by
      rw [hglp]
      have hmnR : (m : ℝ) = (n : ℝ) := by exact_mod_cast hmn
      rw [hmnR] at hleft'
      linarith [hleft', hgp_gap, hh_lower, abs_nonneg h1, abs_nonneg hp]
    rw [hsum0, add_zero]
    exact hleft_ineq
  · -- mixed: both plates have nodes
    have hmn_le : m + 1 ≤ n := hmn
    have hsplit_sum := sum_Ico_eq_head_add hmn
      (fun k => h (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
    have htimes : p < ((m + 1 : ℕ) : ℝ) / Dr := by
      rw [lt_div_iff₀ hDr]; simpa [mul_comm] using hmp1
    have hpn : ((m + 1 : ℕ) : ℝ) / Dr ≤ (n : ℝ) / Dr := by
      apply div_le_div_of_nonneg_right _ hDr.le
      exact_mod_cast (show m + 1 ≤ n by omega)
    have hn1 : (n : ℝ) / Dr ≤ 1 := by
      rw [div_le_one hDr, hDrdef]; push_cast; linarith
    -- monotonicity of h on the tail interval
    have hmono_tail : MonotoneOn h
        (Set.Icc (((m + 1 : ℕ) : ℝ) / Dr) ((n : ℝ) / Dr)) := by
      apply hmono.mono
      intro x hx
      exact ⟨htimes.le.trans hx.1, hx.2.trans hn1⟩
    have htail := sum_Ico_monotone_le_integral (by omega : 0 < n + 1) hmn_le (by omega) hmono_tail
    have htail' : (∑ k ∈ Finset.Ico (m + 1) n,
          h (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) ≤
        Dr * (∫ u in (((m + 1 : ℕ) : ℝ) / Dr)..((n : ℝ) / Dr), h u) +
          (h ((n : ℝ) / Dr) - h (((m + 1 : ℕ) : ℝ) / Dr)) := by
      simpa [hDrdef] using htail
    -- integral splitting
    have hg_split : (∫ u in (0 : ℝ)..p, g u) =
        (∫ u in (0 : ℝ)..((m : ℝ) / Dr), g u) +
          ∫ u in ((m : ℝ) / Dr)..p, g u := by
      exact (intervalIntegral.integral_add_adjacent_intervals
        (sub_g (a := 0) (b := (m : ℝ) / Dr) le_rfl hmdiv0 hmp)
        (sub_g (a := (m : ℝ) / Dr) (b := p) hmdiv0 hmp le_rfl)).symm
    have hh_split : (∫ u in p..(1 : ℝ), h u) =
        (∫ u in p..(((m + 1 : ℕ) : ℝ) / Dr), h u) +
          ((∫ u in (((m + 1 : ℕ) : ℝ) / Dr)..((n : ℝ) / Dr), h u) +
            ∫ u in ((n : ℝ) / Dr)..(1 : ℝ), h u) := by
      have hi1 := sub_h (a := p) (b := ((m + 1 : ℕ) : ℝ) / Dr) le_rfl htimes.le (hpn.trans hn1)
      have hi2 := sub_h (a := ((m + 1 : ℕ) : ℝ) / Dr) (b := (n : ℝ) / Dr) htimes.le hpn hn1
      have hi3 := sub_h (a := (n : ℝ) / Dr) (b := 1) (htimes.le.trans hpn) hn1 le_rfl
      have hA := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hB := (intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3).symm
      rw [hB, hA]; ring
    -- lower bounds
    have hlow_p1 : Dr * (∫ u in p..(((m + 1 : ℕ) : ℝ) / Dr), h u) ≥ -|hp| := by
      have hlow := integral_ge_length_mul_of_const (c := hp) htimes.le
        (sub_h (a := p) (b := ((m + 1 : ℕ) : ℝ) / Dr) le_rfl htimes.le (hpn.trans hn1))
        (fun x hx => by rw [← hhp]; exact hmono ⟨le_rfl, hle_p1⟩ ⟨hx.1, hx.2.trans (hpn.trans hn1)⟩ hx.1)
      have hlen : Dr * (((m + 1 : ℕ) : ℝ) / Dr - p) ≤ 1 := by
        have h1 : ((m + 1 : ℕ) : ℝ) / Dr - p ≤ 1 / Dr := by
          have heq : ((m + 1 : ℕ) : ℝ) / Dr - p = (((m + 1 : ℕ) : ℝ) - Dr * p) / Dr := by
            field_simp [hDr.ne']
          rw [heq, div_le_div_iff_of_pos_right hDr]
          push_cast; linarith [hmD]
        have h0 : 0 ≤ ((m + 1 : ℕ) : ℝ) / Dr - p := by linarith
        have := mul_le_mul_of_nonneg_left h1 hDr.le
        rwa [mul_one_div_cancel hDr.ne'] at this
      have h0 : 0 ≤ ((m + 1 : ℕ) : ℝ) / Dr - p := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlow hDr.le
      have hprod := mul_ge_neg_abs (a := hp) (mul_nonneg hDr.le h0) hlen
      have heq : Dr * ((((m + 1 : ℕ) : ℝ) / Dr - p) * hp) =
          Dr * (((m + 1 : ℕ) : ℝ) / Dr - p) * hp := by ring
      linarith [hmul, hprod, heq]
    have hlow_tail : Dr * (∫ u in ((n : ℝ) / Dr)..(1 : ℝ), h u) ≥ -|hp| := by
      have hnp : p ≤ (n : ℝ) / Dr := by
        rw [le_div_iff₀ hDr]
        have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
        linarith [hmp1]
      have hlow := integral_ge_length_mul_of_const (c := hp) hn1
        (sub_h (a := (n : ℝ) / Dr) (b := 1) hnp hn1 le_rfl)
        (fun x hx => by rw [← hhp]; exact hmono ⟨le_rfl, hle_p1⟩ ⟨hnp.trans hx.1, hx.2⟩ (by linarith [hnp, hx.1]))
      have hlen : Dr * (1 - (n : ℝ) / Dr) ≤ 1 := by
        have hEq : 1 - (n : ℝ) / Dr = 1 / Dr := by
          have : Dr = (n : ℝ) + 1 := by rw [hDrdef]; push_cast; ring
          rw [this]; field_simp [hDr.ne']; ring
        rw [hEq, mul_one_div_cancel hDr.ne']
      have h0 : 0 ≤ 1 - (n : ℝ) / Dr := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlow hDr.le
      have hprod := mul_ge_neg_abs (a := hp) (mul_nonneg hDr.le h0) hlen
      have heq : Dr * ((1 - (n : ℝ) / Dr) * hp) = Dr * (1 - (n : ℝ) / Dr) * hp := by ring
      linarith [hmul, hprod, heq]
    -- estimate the head and boundary of the right sum
    have hhead_le : h (((m + 1 : ℕ) : ℝ) / Dr) ≤ |h1| := by
      have := hmono ⟨htimes.le, hpn.trans hn1⟩ ⟨hle_p1, le_rfl⟩ (hpn.trans hn1)
      rw [hh1] at this
      exact this.trans (le_abs_self h1)
    have hboundary_le : h ((n : ℝ) / Dr) - h (((m + 1 : ℕ) : ℝ) / Dr) ≤ |h1| + |hp| := by
      have hupper : h ((n : ℝ) / Dr) ≤ |h1| := by
        have hnp : p ≤ (n : ℝ) / Dr := by
          rw [le_div_iff₀ hDr]
          have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
          linarith [hmp1]
        have := hmono ⟨hnp, hn1⟩ ⟨hle_p1, le_rfl⟩ hn1
        rw [hh1] at this
        exact this.trans (le_abs_self h1)
      have hlower : -|hp| ≤ h (((m + 1 : ℕ) : ℝ) / Dr) := by
        have := hmono ⟨le_rfl, hle_p1⟩ ⟨htimes.le, hpn.trans hn1⟩ htimes.le
        rw [hhp] at this
        linarith [neg_abs_le hp]
      linarith
    -- assemble
    have hright_sum : (∑ k ∈ Finset.Ico m n,
        h (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) ≤
        Dr * (∫ u in (((m + 1 : ℕ) : ℝ) / Dr)..((n : ℝ) / Dr), h u) +
          (2 * |h1| + |hp|) := by
      rw [hsplit_sum]
      linarith [hhead_le, htail', hboundary_le]
    have hglp_eq : Dr * ((∫ u in (0 : ℝ)..p, g u) + ∫ u in p..(1 : ℝ), h u) =
        Dr * (∫ u in (0 : ℝ)..((m : ℝ) / Dr), g u) +
          Dr * (∫ u in ((m : ℝ) / Dr)..p, g u) +
          (Dr * (∫ u in p..(((m + 1 : ℕ) : ℝ) / Dr), h u) +
            Dr * (∫ u in (((m + 1 : ℕ) : ℝ) / Dr)..((n : ℝ) / Dr), h u) +
            Dr * (∫ u in ((n : ℝ) / Dr)..(1 : ℝ), h u)) := by
      rw [hg_split, hh_split]; ring
    have hcomb : ((∑ k ∈ Finset.range m,
          g (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) +
        (∑ k ∈ Finset.Ico m n, h (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))) ≤
        Dr * (∫ u in (0 : ℝ)..((m : ℝ) / Dr), g u) +
          (Dr * (∫ u in (((m + 1 : ℕ) : ℝ) / Dr)..((n : ℝ) / Dr), h u) +
            (2 * |h1| + |hp|)) := by
      linarith [hleft', hright_sum]
    have hfinal : Dr * (∫ u in (0 : ℝ)..((m : ℝ) / Dr), g u) +
          (Dr * (∫ u in (((m + 1 : ℕ) : ℝ) / Dr)..((n : ℝ) / Dr), h u) +
            (2 * |h1| + |hp|)) ≤
        Dr * ((∫ u in (0 : ℝ)..p, g u) + ∫ u in p..(1 : ℝ), h u) +
          (3 * |h1| + 3 * |hp| + |gp|) := by
      rw [hglp_eq]
      linarith [hgap_lower, hlow_p1, hlow_tail, abs_nonneg hp, abs_nonneg h1, abs_nonneg gp]
    exact hcomb.trans hfinal

/-- Central-gap nodal bound: away from the endpoints of the gap the nodal
product is bounded by the continuous logarithmic potential plus a logarithmic
discretization error. -/
lemma gap_nodal_central {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hzc : c + 1 / (((n + 1 : ℕ) : ℝ) ^ 3) ≤ z)
    (hz1 : z ≤ -1 - 1 / (((n + 1 : ℕ) : ℝ) ^ 3)) :
    let Dr : ℝ := ((n + 1 : ℕ) : ℝ)
    Real.log |(Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
      ≤ Dr * globalLogPotential A c z +
          20 * (1 + |Real.log (-1 - c)| + Real.log (1 - c)) * (1 + Real.log Dr) := by
  intro Dr
  set p : ℝ := leftFraction A c with hpdef
  set m : ℕ := Nat.floor (Dr * p) with hmdef
  have hDr_ge2 : (2 : ℝ) ≤ Dr := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 1 by omega)
    simpa [Dr] using this
  have hDr : 0 < Dr := by linarith
  have hδpos : 0 < 1 / Dr ^ 3 := by positivity
  have hδle1 : 1 / Dr ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity : 0 < Dr ^ 3)]
    have hcube : (2 : ℝ) ^ 3 ≤ Dr ^ 3 := pow_le_pow_left₀ (by norm_num) hDr_ge2 3
    norm_num at hcube ⊢
    linarith [hcube]
  have hcz : c < z := by linarith [hzc, hδpos]
  have hz_neg1 : z < -1 := by linarith [hz1, hδpos]
  have hp0 : 0 ≤ p := leftFraction_nonneg hAc hc1
  have hp1 : p < 1 := leftFraction_lt_one hAc hc1
  have hle_p1 : p ≤ (1 : ℝ) := hp1.le
  -- definitions of the two branch functions
  set g : ℝ → ℝ := fun u => Real.log (z - globalQuantile hAc hc1 u) with hgdef
  set h : ℝ → ℝ := fun u => if u ≤ p then Real.log (-1 - z)
    else Real.log (globalQuantile hAc hc1 u - z) with hhdef
  have hganti : AntitoneOn g (Set.Icc (0 : ℝ) p) := gap_g_antitone hAc hc1 hcz
  have hmono : MonotoneOn h (Set.Icc p (1 : ℝ)) := gap_h_monotone hAc hc1 hz_neg1
  have hgint : IntervalIntegrable g volume (0 : ℝ) p := by
    have ha : AntitoneOn g (Set.uIcc (0 : ℝ) p) := by rwa [Set.uIcc_of_le hp0]
    exact ha.intervalIntegrable (μ := volume)
  have hhint : IntervalIntegrable h volume p (1 : ℝ) := by
    have ha : MonotoneOn h (Set.uIcc p (1 : ℝ)) := by rwa [Set.uIcc_of_le hle_p1]
    exact ha.intervalIntegrable (μ := volume)
  have hgp : g p = Real.log (z - c) := by
    simp only [hgdef]
    rw [globalQuantile_leftFraction hAc hc1]
  have hhp : h p = Real.log (-1 - z) := by
    simp only [hhdef]
    rw [ite_eq_left le_rfl]
  have hh1 : h 1 = Real.log (1 - z) := by
    simp only [hhdef]
    rw [ite_eq_right (not_le.mpr hp1), globalQuantile_one hAc hc1]
  -- apply the abstract Riemann comparison
  have hsum := gap_sum_le_integral hn hp0 hp1 (m := m) (by rw [hmdef])
    hganti hmono hgint hhint hgp hhp hh1
  -- rewrite the right-hand integrals as the continuous potential
  have hIg : (∫ u in (0 : ℝ)..p, g u) = ∫ u in (0 : ℝ)..p, Real.log (z - globalQuantile hAc hc1 u) := rfl
  have hIh : (∫ u in p..(1 : ℝ), h u) = ∫ u in p..(1 : ℝ), Real.log (globalQuantile hAc hc1 u - z) := by
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [Set.uIoo_of_le hle_p1] at hu
    have hup : ¬ u ≤ p := not_le.mpr hu.1
    simp only [hhdef]
    rw [ite_eq_right hup]
  have hglp_eq : Dr * ((∫ u in (0 : ℝ)..p, g u) + ∫ u in p..(1 : ℝ), h u) =
      Dr * globalLogPotential A c z := by
    rw [hIg, hIh, ← glp_eq_gap_integral hAc hc1 hM]
  -- identify the finite sum with the logarithm of the nodal product
  have hnozero : ∀ k ∈ Finset.range n, z - globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≠ 0 := by
    intro k hk
    have hu0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    have hu1 : ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))]
      exact_mod_cast (show k + 1 ≤ n + 1 by have := Finset.mem_range.mp hk; omega)
    have hmem := globalQuantile_mem_support hAc hc1 (u := ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ⟨hu0, hu1⟩
    intro hzero
    have hEq : z = globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by linarith
    rcases hmem with h | h
    · linarith [h.2, hcz]
    · linarith [h.1, hz_neg1]
  have hlogN := CD005Quantile.log_abs_eval_nodal (n := n)
    (v := fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) hnozero
  -- split the sum at m
  have hmsum : (∑ k ∈ Finset.range n,
        Real.log |z - globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))|) =
      (∑ k ∈ Finset.range m, g (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) +
        ∑ k ∈ Finset.Ico m n, h (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    have hm_le_n : m ≤ n := by
      rw [hmdef]
      have hlt : Dr * p < ((n + 1 : ℕ) : ℝ) := by
        have : Dr * p < Dr * 1 := mul_lt_mul_of_pos_left hp1 hDr
        simpa [Dr] using this
      have := (Nat.floor_lt (by positivity : (0 : ℝ) ≤ Dr * p)).mpr hlt
      omega
    have hsplit : (∑ k ∈ Finset.range n, Real.log |z - globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))|) =
        (∑ k ∈ Finset.range m, Real.log |z - globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))|) +
          ∑ k ∈ Finset.Ico m n, Real.log |z - globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))| := by
      rw [Finset.range_eq_Ico]
      have hcon := Finset.sum_Ico_consecutive
        (fun k => Real.log |z - globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))|)
        (Nat.zero_le m) hm_le_n
      simpa [add_comm] using hcon.symm
    rw [hsplit]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have hkm : k + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hu : ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ p := by
        have h1 : ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) / Dr := by
          apply div_le_div_of_nonneg_right _ hDr.le
          exact_mod_cast hkm
        have h2 : (m : ℝ) ≤ Dr * p := by
          rw [hmdef]; exact Nat.floor_le (by positivity)
        have h3 : (m : ℝ) / Dr ≤ p := by rw [div_le_iff₀ hDr]; linarith
        exact h1.trans h3
      have hmem := globalQuantile_mem_left hAc hc1 ⟨by positivity, hu⟩
      have hpos : 0 < z - globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
        linarith [hmem.2, hcz]
      simp only [hgdef]
      rw [abs_of_pos hpos]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have hkm : m ≤ k := hk'.1
      have hu : p < ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        have hmD : (m : ℝ) ≤ Dr * p := by rw [hmdef]; exact Nat.floor_le (by positivity)
        have hmp1 : Dr * p < (m : ℝ) + 1 := by
          rw [hmdef]; simpa [Dr] using (Nat.lt_floor_add_one (Dr * p))
        have hgt : Dr * p < ((k + 1 : ℕ) : ℝ) := by
          have h1 : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by
            have : m + 1 ≤ k + 1 := by omega
            exact_mod_cast this
          have h2 : Dr * p < (k : ℝ) + 1 := by linarith
          push_cast; exact h2
        rw [lt_div_iff₀ hDr]; linarith
      have hneg1 : (-1 : ℝ) < globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
        apply globalQuantile_gt_neg_one hAc hc1 (by simpa [hpdef] using hu)
        apply (div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))).mpr
        exact_mod_cast (show k + 1 ≤ n + 1 by omega)
      have hpos : 0 < globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) - z := by
        linarith
      simp only [hhdef]
      rw [ite_eq_right (not_le.mpr hu), abs_sub_comm, abs_of_pos hpos]
  -- rewrite using hglp_eq and finish with the elementary endpoint bound
  rw [hlogN, hmsum]
  -- error estimate
  set h1v : ℝ := Real.log (1 - z)
  set hpv : ℝ := Real.log (-1 - z)
  set gpv : ℝ := Real.log (z - c)
  have hh1' : h 1 = h1v := hh1
  have hhp' : h p = hpv := hhp
  have hgp' : g p = gpv := hgp
  have hsum' : (∑ k ∈ Finset.range m,
        g (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) +
      (∑ k ∈ Finset.Ico m n, h (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) ≤
      Dr * ((∫ u in (0 : ℝ)..p, g u) + ∫ u in p..(1 : ℝ), h u) +
        (3 * |h1v| + 3 * |hpv| + |gpv|) := by
    simpa [Dr, hh1', hhp', hgp'] using hsum
  have hE : 3 * |h1v| + 3 * |hpv| + |gpv| ≤
      20 * (1 + |Real.log (-1 - c)| + Real.log (1 - c)) * (1 + Real.log Dr) := by
    have hlogDr : 0 ≤ Real.log Dr := Real.log_nonneg (by linarith)
    have hlog1c : 0 ≤ Real.log (1 - c) := by
      apply Real.log_nonneg
      linarith
    have hlogL : Real.log (-1 - c) = Real.log (-1 - c) := rfl
    have hLpos : 0 < -1 - c := by linarith
    have hzc_low : 1 / Dr ^ 3 ≤ z - c := by linarith [hzc]
    have hz1_low : 1 / Dr ^ 3 ≤ -1 - z := by linarith [hz1]
    have hzc_hi : z - c ≤ -1 - c := by linarith
    have hz1_hi : -1 - z ≤ -1 - c := by linarith
    -- absolute log bounds
    have hlog_low1 : -3 * Real.log Dr ≤ Real.log (z - c) := by
      have h := Real.log_le_log (by positivity : 0 < 1 / Dr ^ 3) hzc_low
      have he : Real.log (1 / Dr ^ 3) = -3 * Real.log Dr := by
        rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
        ring
      linarith
    have hlog_up1 : Real.log (z - c) ≤ |Real.log (-1 - c)| := by
      have h := Real.log_le_log (by linarith : 0 < z - c) hzc_hi
      exact h.trans (le_abs_self _)
    have hlog_low2 : -3 * Real.log Dr ≤ Real.log (-1 - z) := by
      have h := Real.log_le_log (by positivity : 0 < 1 / Dr ^ 3) hz1_low
      have he : Real.log (1 / Dr ^ 3) = -3 * Real.log Dr := by
        rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
        ring
      linarith
    have hlog_up2 : Real.log (-1 - z) ≤ |Real.log (-1 - c)| := by
      have h := Real.log_le_log (by linarith : 0 < -1 - z) hz1_hi
      exact h.trans (le_abs_self _)
    have hlog1v : 0 ≤ Real.log (1 - z) ∧ Real.log (1 - z) ≤ Real.log (1 - c) := by
      constructor
      · apply Real.log_nonneg; linarith
      · apply Real.log_le_log (by linarith : 0 < 1 - z) (by linarith)
    have hants : ∀ x : ℝ, -3 * Real.log Dr ≤ x → x ≤ |Real.log (-1 - c)| → |x| ≤ 3 * Real.log Dr + |Real.log (-1 - c)| := by
      intro x hx1 hx2
      rw [abs_le]
      constructor <;> linarith [hx1, hx2, abs_nonneg (Real.log (-1 - c)), hlogDr]
    have hA1 := hants _ hlog_low1 hlog_up1
    have hA2 := hants _ hlog_low2 hlog_up2
    have hA3 : |Real.log (1 - z)| ≤ Real.log (1 - c) := by
      rw [abs_of_nonneg hlog1v.1]; exact hlog1v.2
    have hK : 3 * Real.log (1 - c) + 12 * Real.log Dr + 4 * |Real.log (-1 - c)| ≤
        20 * (1 + |Real.log (-1 - c)| + Real.log (1 - c)) * (1 + Real.log Dr) := by
      have hA0 : 0 ≤ |Real.log (-1 - c)| := abs_nonneg _
      have hC0 : 0 ≤ Real.log Dr := hlogDr
      have hExpand : 20 * (1 + |Real.log (-1 - c)| + Real.log (1 - c)) * (1 + Real.log Dr) =
          20 + 20 * (|Real.log (-1 - c)| + Real.log (1 - c) + Real.log Dr) +
            20 * (|Real.log (-1 - c)| + Real.log (1 - c)) * Real.log Dr := by ring
      rw [hExpand]
      have hmul0 : 0 ≤ 20 * (|Real.log (-1 - c)| + Real.log (1 - c)) * Real.log Dr := by positivity
      linarith [hlog1c, hA0, hC0, hmul0]
    linarith [hA1, hA2, hA3, hK]
  refine hsum'.trans ?_
  rw [hglp_eq]
  linarith [hE]

end CD005Upper

namespace CD005Upper

open CD005Condenser

lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_cons_self a s)
      have hfga : f a ≤ g a := hfg a (Finset.mem_cons_self a s)
      have hga0 : 0 ≤ g a := hfa0.trans hfga
      have hfs0 : 0 ≤ ∏ x ∈ s, f x :=
        Finset.prod_nonneg (fun x hx => hf0 x (Finset.mem_cons_of_mem hx))
      have ih' := ih (fun x hx => hf0 x (Finset.mem_cons_of_mem hx))
        (fun x hx => hfg x (Finset.mem_cons_of_mem hx))
      exact mul_le_mul hfga ih' hfs0 hga0

lemma nodal_eval_eq_prod {n : ℕ} (v : ℕ → ℝ) (z : ℝ) :
    (Lagrange.nodal (Finset.range n) v).eval z = ∏ k ∈ Finset.range n, (z - v k) :=
  Lagrange.eval_nodal

lemma nodal_le_near_right {n : ℕ} {v : ℕ → ℝ} {c z z0 : ℝ}
    (hc : c < -1)
    (hnodes : ∀ k ∈ Finset.range n, v k ≤ c ∨ (-1 : ℝ) < v k)
    (hz : c ≤ z) (hzz : z ≤ z0) (_hz0 : z0 ≤ -1)
    (hden : (-1 - c) / 2 ≤ -1 - z0) :
    |(Lagrange.nodal (Finset.range n) v).eval z| ≤
      |(Lagrange.nodal (Finset.range n) v).eval z0| *
        Real.exp (n * ((z0 - z) / ((-1 - c) / 2))) := by
  rw [nodal_eval_eq_prod, nodal_eval_eq_prod]
  have hLpos : 0 < (-1 - c) / 2 := by linarith
  -- bound the product factor by factor
  rw [Finset.abs_prod, Finset.abs_prod]
  have hfactor : ∀ k ∈ Finset.range n, |z - v k| ≤ |z0 - v k| * Real.exp ((z0 - z) / ((-1 - c) / 2)) := by
    intro k hk
    rcases hnodes k hk with hleft | hright
    · -- left node
      have h1 : 0 ≤ z - v k := by linarith
      have h2 : z - v k ≤ z0 - v k := by linarith
      rw [abs_of_nonneg h1, abs_of_nonneg (by linarith : 0 ≤ z0 - v k)]
      have hexp : 1 ≤ Real.exp ((z0 - z) / ((-1 - c) / 2)) := Real.one_le_exp (by
        apply div_nonneg (by linarith) hLpos.le)
      nlinarith
    · -- right node
      have hpos : 0 < v k - z0 := by linarith
      have hz_le : z - v k ≤ 0 := by linarith
      have hz0_le : z0 - v k ≤ 0 := by linarith
      rw [abs_of_nonpos hz_le, abs_of_nonpos hz0_le]
      have hsplit : v k - z = (v k - z0) + (z0 - z) := by ring
      have hratio : (z0 - z) / (v k - z0) ≤ (z0 - z) / ((-1 - c) / 2) := by
        have hden' : (-1 - c) / 2 ≤ v k - z0 := by linarith
        exact div_le_div_of_nonneg_left (by linarith : 0 ≤ z0 - z) hLpos hden'
      have hstep : v k - z ≤ (v k - z0) * Real.exp ((z0 - z) / ((-1 - c) / 2)) := by
        have h1 : 1 + (z0 - z) / (v k - z0) ≤ Real.exp ((z0 - z) / (v k - z0)) := by
          have := Real.add_one_le_exp ((z0 - z) / (v k - z0))
          linarith
        have h2 : (v k - z0) * (1 + (z0 - z) / (v k - z0)) = v k - z := by
          field_simp [hpos.ne']; ring
        have h3 : (v k - z0) * Real.exp ((z0 - z) / (v k - z0)) ≤
            (v k - z0) * Real.exp ((z0 - z) / ((-1 - c) / 2)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hratio) hpos.le
        nlinarith [h1, h2, h3]
      have h1' : -(z - v k) = v k - z := by ring
      have h2' : -(z0 - v k) = v k - z0 := by ring
      rw [h1', h2']
      exact hstep
  calc ∏ k ∈ Finset.range n, |z - v k|
      ≤ ∏ k ∈ Finset.range n, (|z0 - v k| * Real.exp ((z0 - z) / ((-1 - c) / 2))) :=
        prod_le_prod_nonneg (fun k hk => abs_nonneg _) (fun k hk => hfactor k hk)
    _ = (∏ k ∈ Finset.range n, |z0 - v k|) *
          Real.exp ((n : ℝ) * ((z0 - z) / ((-1 - c) / 2))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        rw [← Real.exp_nat_mul]

lemma nodal_le_near_left {n : ℕ} {v : ℕ → ℝ} {c z z0 : ℝ}
    (hc : c < -1)
    (hnodes : ∀ k ∈ Finset.range n, v k ≤ c ∨ (-1 : ℝ) < v k)
    (hz0c : c < z0) (hz0 : c ≤ z0) (hz0z : z0 ≤ z) (hz : z ≤ -1)
    (hden : (-1 - c) / 2 ≤ z0 - c) :
    |(Lagrange.nodal (Finset.range n) v).eval z| ≤
      |(Lagrange.nodal (Finset.range n) v).eval z0| *
        Real.exp (n * ((z - z0) / ((-1 - c) / 2))) := by
  rw [nodal_eval_eq_prod, nodal_eval_eq_prod]
  have hLpos : 0 < (-1 - c) / 2 := by linarith
  rw [Finset.abs_prod, Finset.abs_prod]
  have hfactor : ∀ k ∈ Finset.range n, |z - v k| ≤ |z0 - v k| * Real.exp ((z - z0) / ((-1 - c) / 2)) := by
    intro k hk
    rcases hnodes k hk with hleft | hright
    · -- left node: z - v grows
      have hpos0 : 0 < z0 - v k := by linarith
      have hsplit : z - v k = (z0 - v k) + (z - z0) := by ring
      have hz_ge : 0 ≤ z - v k := by linarith
      rw [abs_of_nonneg hz_ge, abs_of_pos hpos0]
      have hratio : (z - z0) / (z0 - v k) ≤ (z - z0) / ((-1 - c) / 2) := by
        have hden' : (-1 - c) / 2 ≤ z0 - v k := by linarith
        exact div_le_div_of_nonneg_left (by linarith : 0 ≤ z - z0) hLpos hden'
      have hstep : z - v k ≤ (z0 - v k) * Real.exp ((z - z0) / ((-1 - c) / 2)) := by
        have h1 : 1 + (z - z0) / (z0 - v k) ≤ Real.exp ((z - z0) / (z0 - v k)) := by
          have := Real.add_one_le_exp ((z - z0) / (z0 - v k))
          linarith
        have h2 : (z0 - v k) * (1 + (z - z0) / (z0 - v k)) = z - v k := by
          field_simp [hpos0.ne']; ring
        have h3 : (z0 - v k) * Real.exp ((z - z0) / (z0 - v k)) ≤
            (z0 - v k) * Real.exp ((z - z0) / ((-1 - c) / 2)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hratio) hpos0.le
        nlinarith [h1, h2, h3]
      exact hstep
    · -- right node: distance shrinks
      have h1 : 0 < v k - z := by linarith
      have h2 : v k - z ≤ v k - z0 := by linarith
      rw [abs_of_nonpos (by linarith : z - v k ≤ 0), abs_of_nonpos (by linarith : z0 - v k ≤ 0)]
      have hexp : 1 ≤ Real.exp ((z - z0) / ((-1 - c) / 2)) := Real.one_le_exp (by
        apply div_nonneg (by linarith) hLpos.le)
      nlinarith
  calc ∏ k ∈ Finset.range n, |z - v k|
      ≤ ∏ k ∈ Finset.range n, (|z0 - v k| * Real.exp ((z - z0) / ((-1 - c) / 2))) :=
        prod_le_prod_nonneg (fun k hk => abs_nonneg _) (fun k hk => hfactor k hk)
    _ = (∏ k ∈ Finset.range n, |z0 - v k|) *
          Real.exp ((n : ℝ) * ((z - z0) / ((-1 - c) / 2))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        rw [← Real.exp_nat_mul]

end CD005Upper

namespace CD005Upper

open CD005Condenser

/-- Every grid quantile node lies on the left plate or strictly to the right of `-1`. -/
lemma globalQuantile_nodes_dichotomy {A c : ℝ} (hAc : A < c) (hc1 : c < -1) (n : ℕ) :
    ∀ k ∈ Finset.range n,
      globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ c ∨
        (-1 : ℝ) < globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  intro k hk
  set u : ℝ := ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) with hudef
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hudef, div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))]
    exact_mod_cast (show k + 1 ≤ n + 1 by have := Finset.mem_range.mp hk; omega)
  by_cases hup : u ≤ leftFraction A c
  · left
    exact (globalQuantile_mem_left hAc hc1 ⟨hu0, hup⟩).2
  · right
    exact globalQuantile_gt_neg_one hAc hc1 (not_le.mp hup) hu1

/-- On the gap the logarithmic potential is at most its left-plate value. -/
lemma globalLogPotential_le_left_of_gap {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {w : ℝ} (hw : w ∈ Set.Icc c (-1 : ℝ)) :
    globalLogPotential A c w ≤ globalLogPotential A c c := by
  have hanti := glp_antitoneOn_gap hAc hc1 (R := 2) one_lt_two
  exact hanti ⟨le_rfl, hc1.le⟩ hw hw.1

/-- Exponential central-gap bound. -/
lemma gap_nodal_central_exp {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) {n : ℕ} (hn : 1 ≤ n) {w : ℝ}
    (hw1 : c + 1 / (((n + 1 : ℕ) : ℝ) ^ 3) ≤ w)
    (hw2 : w ≤ -1 - 1 / (((n + 1 : ℕ) : ℝ) ^ 3)) :
    |(Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval w|
      ≤ Real.exp (((n + 1 : ℕ) : ℝ) * globalLogPotential A c c +
          20 * (1 + |Real.log (-1 - c)| + Real.log (1 - c)) *
            (1 + Real.log ((n + 1 : ℕ) : ℝ))) := by
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hDdef
  have hDpos : 0 < D := by
    rw [hDdef]
    have : (0 : ℕ) < n + 1 := by omega
    exact_mod_cast this
  have hδpos : 0 < 1 / D ^ 3 := by positivity
  have hcen := gap_nodal_central hAc hc1 hM (n := n) hn hw1 hw2
  have hlog : Real.log |(Lagrange.nodal (Finset.range n)
      (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval w|
      ≤ D * globalLogPotential A c c +
          20 * (1 + |Real.log (-1 - c)| + Real.log (1 - c)) * (1 + Real.log D) := by
    have h1 : Real.log |(Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval w|
        ≤ D * globalLogPotential A c w +
            20 * (1 + |Real.log (-1 - c)| + Real.log (1 - c)) * (1 + Real.log D) := by
      simpa [D, hDdef] using hcen
    have hwmem : w ∈ Set.Icc c (-1 : ℝ) := by
      constructor
      · linarith [hw1, hδpos]
      · linarith [hw2, hδpos]
    have h2 := globalLogPotential_le_left_of_gap hAc hc1 hwmem
    have h2D : D * globalLogPotential A c w ≤ D * globalLogPotential A c c :=
      mul_le_mul_of_nonneg_left h2 hDpos.le
    linarith [h1, h2D]
  by_cases hzero : (Lagrange.nodal (Finset.range n)
      (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval w = 0
  · rw [hzero, abs_zero]; positivity
  · have hpos := abs_pos.mpr hzero
    exact (Real.log_le_iff_le_exp hpos).mp hlog

/-- Elementary threshold: for `0 ≤ x ≤ 1/D^3` the Lagrange-step exponent is at
most one. -/
lemma gap_step_le_one {D L : ℝ} (hD2 : (2 : ℝ) ≤ D) (hL : 0 < L)
    (hDsq : 4 * (1 / D ^ 2) ≤ L) {n : ℕ} (hnD : (n : ℝ) ≤ D) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / D ^ 3) :
    (n : ℝ) * (x / (L / 2)) ≤ 1 := by
  have hDpos : 0 < D := by linarith
  have hfrac : (1 / D ^ 3) / (L / 2) = 2 / (D ^ 3 * L) := by
    field_simp [hDpos.ne', hL.ne']
  have hD2L : 4 ≤ L * D ^ 2 := by
    have := hDsq
    field_simp [hDpos.ne'] at this
    linarith
  have h4D : 4 * D ≤ L * D ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hD2L hDpos.le
    have heq : L * D ^ 2 * D = L * D ^ 3 := by ring
    linarith
  have hbig : 2 * (n : ℝ) ≤ L * D ^ 3 := by nlinarith [hnD, h4D, hDpos]
  have hxD : x / (L / 2) ≤ (1 / D ^ 3) / (L / 2) :=
    div_le_div_of_nonneg_right hx1 (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hxD (Nat.cast_nonneg n)
  have hcalc : (n : ℝ) * (2 / (D ^ 3 * L)) = 2 * n / (D ^ 3 * L) := by ring
  have hcomm : L * D ^ 3 = D ^ 3 * L := by ring
  rw [hfrac] at hmul
  rw [hcalc] at hmul
  have hden : 0 < D ^ 3 * L := by positivity
  have htwo : 2 * (n : ℝ) / (D ^ 3 * L) ≤ 1 := by
    rw [div_le_one hden]
    have hcomm : L * D ^ 3 = D ^ 3 * L := by ring
    linarith
  linarith

/-- Gap nodal bound in exponential form. -/
lemma gap_nodal_bound_log {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Icc c (-1 : ℝ),
      |(Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
        ≤ Real.exp (((n + 1 : ℕ) : ℝ) * globalLogPotential A c c +
            C * (1 + Real.log ((n + 1 : ℕ) : ℝ))) := by
  set L : ℝ := -1 - c with hLdef
  have hLpos : 0 < L := by rw [hLdef]; linarith
  have hlog1c : 0 ≤ Real.log (1 - c) := by
    apply Real.log_nonneg; linarith
  set C0 : ℝ := 25 * (1 + |Real.log L| + Real.log (1 - c)) with hC0def
  have hC0nonneg : 0 ≤ C0 := by
    rw [hC0def]
    have h1 : 0 ≤ |Real.log L| := abs_nonneg _
    apply mul_nonneg (by norm_num)
    linarith [h1, hlog1c]
  refine ⟨C0, hC0nonneg, ?_⟩
  have ht : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) :=
    by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have hsmall : ∀ᶠ n : ℕ in atTop, 4 * (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) ≤ L := by
    have hmem := ht.eventually (Iio_mem_nhds (show (0 : ℝ) < L / 4 by linarith))
    filter_upwards [hmem] with n hn
    have hcube : (1 / ((n : ℝ) + 1)) ^ 2 = 1 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [div_pow, one_pow]
      push_cast
      ring
    rw [hcube] at hn
    linarith
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hδ hn1
  intro z hz
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hDdef
  have hD2 : (2 : ℝ) ≤ D := by
    rw [hDdef]
    have : (2 : ℕ) ≤ n + 1 := by omega
    exact_mod_cast this
  have hDpos : 0 < D := by linarith
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hDsq : 4 * (1 / D ^ 2) ≤ L := by simpa [hDdef] using hδ
  have hL2 : 2 * (1 / D ^ 3) ≤ L := by
    have hcmp : 2 * (1 / D ^ 3) ≤ 4 * (1 / D ^ 2) := by
      rw [show (2 : ℝ) * (1 / D ^ 3) = 2 / D ^ 3 by ring,
        show (4 : ℝ) * (1 / D ^ 2) = 4 / D ^ 2 by ring,
        div_le_div_iff₀ (by positivity : (0:ℝ) < D ^ 3) (by positivity : (0:ℝ) < D ^ 2)]
      nlinarith [hD2, hDpos]
    linarith
  have hδpos : 0 < 1 / D ^ 3 := by positivity
  have hδle : 1 / D ^ 3 ≤ L / 2 := by linarith
  have hnodes := globalQuantile_nodes_dichotomy hAc hc1 n
  have h2δle : c + 1 / D ^ 3 ≤ -1 - 1 / D ^ 3 := by
    have := hL2; rw [hLdef] at this; linarith
  have hz0L_mem : c + 1 / D ^ 3 ∈ Set.Icc c (-1 : ℝ) := by
    constructor
    · linarith [hδpos]
    · linarith [h2δle]
  have hz0R_mem : -1 - 1 / D ^ 3 ∈ Set.Icc c (-1 : ℝ) := by
    constructor
    · linarith [h2δle]
    · linarith [hδpos]
  have hnD : (n : ℝ) ≤ D := by rw [hDdef]; push_cast; linarith
  -- rewrite C0 in terms of K=20...
  have hCeq : C0 = 25 * (1 + |Real.log L| + Real.log (1 - c)) := rfl
  by_cases hmid : c + 1 / D ^ 3 ≤ z ∧ z ≤ -1 - 1 / D ^ 3
  · have h := gap_nodal_central_exp hAc hc1 hM hn1 hmid.1 hmid.2
    have h' : |(Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
        ≤ Real.exp (D * globalLogPotential A c c + C0 * (1 + Real.log D)) := by
      refine h.trans (Real.exp_le_exp.mpr ?_)
      have hA0 : 0 ≤ |Real.log L| := abs_nonneg _
      rw [hC0def]
      nlinarith [hlogD, hlog1c, hA0]
    simpa [D, hDdef] using h'
  · by_cases hleft : z ≤ c + 1 / D ^ 3
    · have hbase := gap_nodal_central_exp hAc hc1 hM hn1
        (le_refl (c + 1 / D ^ 3)) h2δle
      have hcomp := nodal_le_near_right (n := n)
        (v := fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
        (c := c) (z := z) (z0 := c + 1 / D ^ 3) hc1 hnodes hz.1 hleft hz0L_mem.2
        (by
          have : L / 2 ≤ L - 1 / D ^ 3 := by linarith [hδle]
          rw [hLdef] at this
          linarith)
      have hx0 : 0 ≤ c + 1 / D ^ 3 - z := by linarith
      have hx1 : c + 1 / D ^ 3 - z ≤ 1 / D ^ 3 := by linarith [hz.1]
      have hst := gap_step_le_one hD2 hLpos hDsq hnD hx0 hx1
      have hst' : (n : ℝ) * ((c + 1 / D ^ 3 - z) / ((-1 - c) / 2)) ≤ 1 := by
        rw [← hLdef]; exact hst
      calc |(Lagrange.nodal (Finset.range n)
            (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
          ≤ |(Lagrange.nodal (Finset.range n)
              (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval (c + 1 / D ^ 3)|
              * Real.exp ((n : ℝ) * ((c + 1 / D ^ 3 - z) / ((-1 - c) / 2))) := hcomp
        _ ≤ Real.exp (D * globalLogPotential A c c +
             20 * (1 + |Real.log (-1 - c)| + Real.log (1 - c)) * (1 + Real.log D)) *
              Real.exp 1 := by
            apply mul_le_mul hbase (Real.exp_le_exp.mpr hst') (by positivity) (by positivity)
        _ = Real.exp (D * globalLogPotential A c c +
             20 * (1 + |Real.log (-1 - c)| + Real.log (1 - c)) * (1 + Real.log D) + 1) := by
            rw [← Real.exp_add]
        _ ≤ Real.exp (D * globalLogPotential A c c + C0 * (1 + Real.log D)) := by
            apply Real.exp_le_exp.mpr
            have hA0 : 0 ≤ |Real.log L| := abs_nonneg _
            have hLeq : -1 - c = L := rfl
            rw [hC0def, ← hLeq]
            nlinarith [hlogD, hlog1c, hA0]
    · have hzw : -1 - 1 / D ^ 3 ≤ z := by
        have hgt : c + 1 / D ^ 3 < z := lt_of_not_ge hleft
        by_contra hnot
        exact hmid ⟨le_of_lt hgt, le_of_not_ge hnot⟩
      have hbase := gap_nodal_central_exp hAc hc1 hM hn1 h2δle
        (le_refl (-1 - 1 / D ^ 3))
      have hcomp := nodal_le_near_left (n := n)
        (v := fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
        (c := c) (z := z) (z0 := -1 - 1 / D ^ 3) hc1 hnodes
        (by linarith [hz0R_mem.1, hδpos]) hz0R_mem.1 hzw hz.2
        (by
          have : L / 2 ≤ L - 1 / D ^ 3 := by linarith [hδle]
          rw [hLdef] at this; linarith)
      have hx0 : 0 ≤ z - (-1 - 1 / D ^ 3) := by linarith
      have hx1 : z - (-1 - 1 / D ^ 3) ≤ 1 / D ^ 3 := by linarith [hz.2]
      have hst := gap_step_le_one hD2 hLpos hDsq hnD hx0 hx1
      have hst' : (n : ℝ) * ((z - (-1 - 1 / D ^ 3)) / ((-1 - c) / 2)) ≤ 1 := by
        rw [← hLdef]; exact hst
      calc |(Lagrange.nodal (Finset.range n)
            (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
          ≤ |(Lagrange.nodal (Finset.range n)
              (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval (-1 - 1 / D ^ 3)|
              * Real.exp ((n : ℝ) * ((z - (-1 - 1 / D ^ 3)) / ((-1 - c) / 2))) := hcomp
        _ ≤ Real.exp (D * globalLogPotential A c c +
             20 * (1 + |Real.log (-1 - c)| + Real.log (1 - c)) * (1 + Real.log D)) *
              Real.exp 1 := by
            apply mul_le_mul hbase (Real.exp_le_exp.mpr hst') (by positivity) (by positivity)
        _ = Real.exp (D * globalLogPotential A c c +
             20 * (1 + |Real.log (-1 - c)| + Real.log (1 - c)) * (1 + Real.log D) + 1) := by
            rw [← Real.exp_add]
        _ ≤ Real.exp (D * globalLogPotential A c c + C0 * (1 + Real.log D)) := by
            apply Real.exp_le_exp.mpr
            have hA0 : 0 ≤ |Real.log L| := abs_nonneg _
            have hLeq : -1 - c = L := rfl
            rw [hC0def, ← hLeq]
            nlinarith [hlogD, hlog1c, hA0]

end CD005Upper

namespace CD005Upper

open CD005Condenser

lemma tendsto_log_add_one_div :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp h1
  simpa [Function.comp_def] using h

/-- Gap nodal bound with arbitrary positive exponential slack. -/
lemma gap_nodal_bound {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Icc c (-1 : ℝ),
      |(Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
        ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c + η)) := by
  obtain ⟨C, hC0, hbound⟩ := gap_nodal_bound_log hAc hc1 hM
  intro η hη
  -- C (1 + log D) / D tends to zero
  have hDtop : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hlogdiv := tendsto_log_add_one_div.const_mul C
  have hinvdiv : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDtop
  have hsum := hlogdiv.add hinvdiv
  have hsum0 : Tendsto (fun n : ℕ => C * (1 + Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ => C * (1 + Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1)) =
        (fun n : ℕ => C * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) + C / ((n : ℝ) + 1)) := by
      funext n; field_simp; ring
    rw [heq]
    simpa using hsum
  have hev := hsum0.eventually (Iio_mem_nhds hη)
  filter_upwards [hbound, hev] with n hn hnlt
  intro z hz
  have hDpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hle : C * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ≤
      ((n + 1 : ℕ) : ℝ) * η := by
    have h1 : C * (1 + Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1) < η := hnlt
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < (n : ℝ) + 1)] at h1
    linarith
  refine (hn z hz).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [hle]

/-- Surjectivity of the global quantile onto `(-1,1]`. -/
lemma globalQuantile_right_surj {A c z : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hgt : -1 < z) :
    globalQuantile hAc hc1 (globalRightCdf A c z) = z := by
  have hinv := (globalRightCdfBranch hAc hc1).inverse_apply hz
  have hp : leftFraction A c < globalRightCdf A c z := by
    have hstrict := strictMonoOn_rightCdf hAc hc1
    have hpos : 0 < rightCdf A c z := by
      have h := hstrict ⟨le_rfl, by linarith⟩ ⟨hz.1, hz.2⟩ hgt
      simpa [rightCdf] using h
    have hden : 0 < condenserMass A c := condenserMass_pos hAc hc1
    have heq : globalRightCdf A c z - leftFraction A c = rightCdf A c z / condenserMass A c := by
      unfold globalRightCdf leftFraction
      field_simp [hden.ne']
      ring
    have : 0 < rightCdf A c z / condenserMass A c := div_pos hpos hden
    linarith
  rw [globalQuantile_of_not_le hAc hc1 (not_le.mpr hp)]
  exact hinv

/-- Interior band nodal bound (on `(-1,1]`). -/
lemma band_nodal_bound_interior_core {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) {n : ℕ} {η : ℝ}
    (hlog : (4 * globalHolderConstant A c + 2 * Real.log ((n + 1 : ℕ) : ℝ)) /
      ((n + 1 : ℕ) : ℝ) < η) :
    ∀ z ∈ Set.Icc (-1 : ℝ) 1, -1 < z →
      |(Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
        ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c 1 + η)) := by
  intro z hz hgt
  have hU := CD005Nodal.potentialSpec_globalLogPotential_unconditional hAc hc1
    (R := 2) one_lt_two
  set u : ℝ := globalRightCdf A c z with hudef
  have htu : globalQuantile hAc hc1 u = z := globalQuantile_right_surj hAc hc1 hM hz hgt
  have hden : 0 < condenserMass A c := condenserMass_pos hAc hc1
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · unfold u globalRightCdf
      have hleft := leftPlateMass_pos hAc hc1
      have hnonneg : 0 ≤ rightCdf A c z := by
        unfold rightCdf
        exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => muDens_nonneg A c t)
      exact div_nonneg (by linarith) hden.le
    · unfold u globalRightCdf
      rw [div_le_one hden]
      have hmono := (strictMonoOn_rightCdf hAc hc1).monotoneOn
      have hr : rightCdf A c z ≤ rightCdf A c 1 :=
        hmono ⟨hz.1, hz.2⟩ ⟨by norm_num, le_rfl⟩ hz.2
      have hcond : condenserMass A c = leftPlateMass A c + rightPlateMass A c := rfl
      rw [hcond] at *
      unfold rightPlateMass
      linarith
  have h := global_nodal_bound_of_mass_one hAc hc1 hM hu_mem n
  have hglp : globalLogPotential A c (globalQuantile hAc hc1 u) = globalLogPotential A c 1 := by
    rw [htu]
    exact hU.hplate_right z hz
  simp only at h
  rw [hglp, htu] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hDpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 : ((n + 1 : ℕ) : ℝ) *
      ((4 * globalHolderConstant A c + 2 * Real.log ((n + 1 : ℕ) : ℝ)) /
        ((n + 1 : ℕ) : ℝ)) < ((n + 1 : ℕ) : ℝ) * η :=
    mul_lt_mul_of_pos_left hlog hDpos
  have heq : ((n + 1 : ℕ) : ℝ) *
      ((4 * globalHolderConstant A c + 2 * Real.log ((n + 1 : ℕ) : ℝ)) /
        ((n + 1 : ℕ) : ℝ)) =
      4 * globalHolderConstant A c + 2 * Real.log ((n + 1 : ℕ) : ℝ) := by
    field_simp [hDpos.ne']
  rw [heq] at h1
  nlinarith [h1]

/-- Continuity principle: a polynomial bounded by `M` on `(-1,1]` is bounded by
`M` at `-1`. -/
lemma abs_eval_neg_one_le_of_interior_bound (P : Polynomial ℝ) {M : ℝ}
    (h : ∀ w : ℝ, -1 < w → w ≤ 1 → |P.eval w| ≤ M) :
    |P.eval (-1)| ≤ M := by
  have hcont : Continuous (fun w : ℝ => |P.eval w|) := P.continuous.abs
  have htend : Tendsto (fun m : ℕ => (-1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (hcont.tendsto (-1)).comp htend
  have hbound_all : ∀ᶠ m : ℕ in atTop,
      |P.eval ((-1 : ℝ) + 1 / ((m : ℝ) + 1))| ≤ M := by
    filter_upwards with m
    have hpos1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0:ℝ) < (m:ℝ)+1)]
      linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    exact h _ (by linarith) (by linarith)
  have := le_of_tendsto hlim hbound_all
  simpa using this

/-- Nodal bound on the band `[-1,1]` (including `-1` by continuity). -/
lemma band_nodal_bound {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |(Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
        ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c 1 + η)) := by
  intro η hη
  have hDtop : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hlogdiv := tendsto_log_add_one_div.const_mul (2 : ℝ)
  have hinvdiv : Tendsto (fun n : ℕ => (4 * globalHolderConstant A c) / ((n : ℝ) + 1))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hDtop
  have hsum := hlogdiv.add hinvdiv
  have hsum0 : Tendsto (fun n : ℕ =>
      (4 * globalHolderConstant A c + 2 * Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ =>
        (4 * globalHolderConstant A c + 2 * Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1)) =
        (fun n : ℕ => 2 * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1))
          + (4 * globalHolderConstant A c) / ((n : ℝ) + 1)) := by
      funext n; field_simp; ring
    rw [heq]
    simpa using hsum
  have hev := hsum0.eventually (Iio_mem_nhds hη)
  filter_upwards [hev] with n hn
  have hn' : (4 * globalHolderConstant A c + 2 * Real.log ((n + 1 : ℕ) : ℝ)) /
      ((n + 1 : ℕ) : ℝ) < η := by
    push_cast; exact hn
  intro z hz
  set v : ℕ → ℝ := fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) with hvdef
  set N : Polynomial ℝ := Lagrange.nodal (Finset.range n) v with hNdef
  change |N.eval z| ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c 1 + η))
  by_cases hzm : z = -1
  · subst hzm
    apply abs_eval_neg_one_le_of_interior_bound N
    intro w hw1 hw2
    have h := band_nodal_bound_interior_core (n := n) (η := η) hAc hc1 hM hn' w ⟨le_of_lt hw1, hw2⟩ hw1
    simpa only [hNdef, hvdef] using h
  · have hgt : -1 < z := lt_of_le_of_ne hz.1 (Ne.symm hzm)
    have h := band_nodal_bound_interior_core (n := n) (η := η) hAc hc1 hM hn' z hz hgt
    simpa only [hNdef, hvdef] using h

end CD005Upper
