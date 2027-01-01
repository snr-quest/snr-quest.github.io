import Probe1
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

/-! ## Complex analytic numerator series -/

def qC (j : ℕ) : ℂ := (qCoeff j : ℂ)

def qSerC : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ qC

def QserC (u : ℂ) : ℂ := qSerC.sum u

lemma abs_qCoeff_le_fact (j : ℕ) : |qCoeff j| ≤ 1 / (Nat.factorial j : ℝ) := by
  unfold qCoeff
  have hfac2 : (Nat.factorial j : ℝ) ≤ (Nat.factorial (2 * j + 3) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : j ≤ 2 * j + 3)
  have hpow : (1 : ℝ) ≤ (32 : ℝ) ^ (2 * j + 2) := one_le_pow₀ (by norm_num)
  have hden : 0 < (32 : ℝ) ^ (2 * j + 2) * (Nat.factorial (2 * j + 3) : ℝ) := by positivity
  have hnum : |((-1 : ℝ) ^ j)| = 1 := by simp
  rw [abs_div, hnum, abs_of_pos hden]
  have hbig : (Nat.factorial j : ℝ) ≤
      (32 : ℝ) ^ (2 * j + 2) * (Nat.factorial (2 * j + 3) : ℝ) := by
    calc (Nat.factorial j : ℝ) ≤ (Nat.factorial (2 * j + 3) : ℝ) := hfac2
      _ = 1 * (Nat.factorial (2 * j + 3) : ℝ) := (one_mul _).symm
      _ ≤ (32 : ℝ) ^ (2 * j + 2) * (Nat.factorial (2 * j + 3) : ℝ) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
  exact one_div_le_one_div_of_le (by positivity) hbig

lemma qSerC_radius_top : qSerC.radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  have hbound : ∀ j : ℕ, ‖qSerC j‖ * (r : ℝ) ^ j ≤
      (1 / (Nat.factorial j : ℝ)) * (r : ℝ) ^ j := by
    intro j
    change ‖(FormalMultilinearSeries.ofScalars ℂ qC) j‖ * (r : ℝ) ^ j ≤ _
    rw [FormalMultilinearSeries.ofScalars_norm]
    change ‖qC j‖ * (r : ℝ) ^ j ≤ _
    have hnorm : ‖qC j‖ = |qCoeff j| := by simp [qC, Complex.norm_real]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (abs_qCoeff_le_fact j) (pow_nonneg r.coe_nonneg j)
  have hsum : Summable (fun j : ℕ => (1 / (Nat.factorial j : ℝ)) * (r : ℝ) ^ j) := by
    have := (Real.summable_pow_div_factorial (r : ℝ))
    convert this using 1
    ext j
    rw [one_div_mul_eq_div]
  exact Summable.of_nonneg_of_le (fun j => by positivity) hbound hsum

lemma QserC_hasFPS : HasFPowerSeriesOnBall QserC qSerC 0 ⊤ := by
  have hpos : (0 : ℝ≥0∞) < qSerC.radius := by rw [qSerC_radius_top]; exact ENNReal.zero_lt_top
  have h := FormalMultilinearSeries.hasFPowerSeriesOnBall qSerC hpos
  rwa [qSerC_radius_top] at h

lemma QserC_hasSum (u : ℂ) :
    HasSum (fun j : ℕ => (qCoeff j : ℂ) * u ^ j) (QserC u) := by
  have hmem : u ∈ Metric.eball (0 : ℂ) (⊤ : ℝ≥0∞) := by simp
  have hs := QserC_hasFPS.hasSum hmem
  have hfun : (fun j : ℕ => qSerC j (fun _ : Fin j => u)) =
      (fun j : ℕ => (qCoeff j : ℂ) * u ^ j) := by
    ext j
    rw [show qSerC j = (FormalMultilinearSeries.ofScalars ℂ qC) j from rfl]
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp [qC, smul_eq_mul]
  rw [zero_add, hfun] at hs
  exact hs

lemma QserC_analyticAt (u : ℂ) : AnalyticAt ℂ QserC u :=
  QserC_hasFPS.analyticOnNhd u (by simp)

lemma QserC_abs_tail_le (N : ℕ) {u : ℂ} (hu : ‖u‖ ≤ 20) :
    ‖QserC u - ∑ j ∈ Finset.range N, (qCoeff j : ℂ) * u ^ j‖ ≤
      (1 / 1024 : ℝ) * (‖u‖ / 1024) ^ N / (1 - ‖u‖ / 1024) := by
  have hru : ‖u‖ / 1024 < 1 := by nlinarith [norm_nonneg u]
  have hsum := QserC_hasSum u
  have hsplit : HasSum (fun j : ℕ => (qCoeff (j + N) : ℂ) * u ^ (j + N))
      (QserC u - ∑ j ∈ Finset.range N, (qCoeff j : ℂ) * u ^ j) := by
    have h' := (hasSum_nat_add_iff' (f := fun j => (qCoeff j : ℂ) * u ^ j)
      (g := QserC u) N).mpr hsum
    simpa using h'
  have hgeom0 : Summable (fun j : ℕ => (‖u‖ / 1024) ^ j) :=
    summable_geometric_of_lt_one (by positivity) hru
  have hgeom : Summable (fun j : ℕ => (1 / 1024 : ℝ) * (‖u‖ / 1024) ^ (j + N)) := by
    have h2 := hgeom0.mul_left ((1 / 1024 : ℝ) * (‖u‖ / 1024) ^ N)
    convert h2 using 1
    ext j
    simpa [abs_of_nonneg (norm_nonneg u)] using geom_shift ‖u‖ j N
  have hbound : ∀ j : ℕ, ‖(qCoeff (j + N) : ℂ) * u ^ (j + N)‖ ≤
      (1 / 1024 : ℝ) * (‖u‖ / 1024) ^ (j + N) := by
    intro j
    rw [norm_mul, norm_pow]
    have hnorm : ‖(qCoeff (j + N) : ℂ)‖ = |qCoeff (j + N)| := by simp [Complex.norm_real]
    rw [hnorm]
    calc |qCoeff (j + N)| * ‖u‖ ^ (j + N)
        ≤ (1 / 1024 : ℝ) ^ (j + N + 1) * ‖u‖ ^ (j + N) :=
          mul_le_mul_of_nonneg_right (abs_qCoeff_le _) (pow_nonneg (norm_nonneg u) _)
      _ = (1 / 1024 : ℝ) * (‖u‖ / 1024) ^ (j + N) := by
          simpa [abs_of_nonneg (norm_nonneg u)] using geom_majorant_step ‖u‖ (j + N)
  have habs_sum : Summable (fun j : ℕ => ‖(qCoeff (j + N) : ℂ) * u ^ (j + N)‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hbound hgeom
  have hnorm : ‖QserC u - ∑ j ∈ Finset.range N, (qCoeff j : ℂ) * u ^ j‖ ≤
      ∑' j : ℕ, ‖(qCoeff (j + N) : ℂ) * u ^ (j + N)‖ := by
    rw [← hsplit.tsum_eq]
    exact norm_tsum_le_tsum_norm habs_sum
  have htsum_le : ∑' j : ℕ, ‖(qCoeff (j + N) : ℂ) * u ^ (j + N)‖ ≤
      ∑' j : ℕ, (1 / 1024 : ℝ) * (‖u‖ / 1024) ^ (j + N) :=
    habs_sum.tsum_le_tsum hbound hgeom
  have htsum_eq : ∑' j : ℕ, (1 / 1024 : ℝ) * (‖u‖ / 1024) ^ (j + N) =
      (1 / 1024 : ℝ) * (‖u‖ / 1024) ^ N / (1 - ‖u‖ / 1024) := by
    have hcongr : (fun j : ℕ => (1 / 1024 : ℝ) * (‖u‖ / 1024) ^ (j + N)) =
        fun j : ℕ => ((1 / 1024 : ℝ) * (‖u‖ / 1024) ^ N) * (‖u‖ / 1024) ^ j := by
      ext j
      simpa [abs_of_nonneg (norm_nonneg u)] using geom_shift ‖u‖ j N
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hru]
    rw [div_eq_mul_inv]
    ring
  exact hnorm.trans (htsum_le.trans htsum_eq.le)

lemma QserC_sub_const_le {u : ℂ} (hu : ‖u‖ ≤ 20) :
    ‖QserC u - ((1 / 6144 : ℝ) : ℂ)‖ ≤ 5 / 257024 := by
  have h := QserC_abs_tail_le 1 hu
  have hq0 : qCoeff 0 = 1 / 6144 := by norm_num [qCoeff, Nat.factorial]
  have hsum1 : ∑ j ∈ Finset.range 1, (qCoeff j : ℂ) * u ^ j = ((1 / 6144 : ℝ) : ℂ) := by
    have : (qCoeff 0 : ℂ) = ((1 / 6144 : ℝ) : ℂ) := by rw [hq0]
    simpa using this
  rw [hsum1] at h
  rw [show (1 / 1024 : ℝ) * (‖u‖ / 1024) ^ 1 / (1 - ‖u‖ / 1024) =
      (1 / 1024 : ℝ) * (‖u‖ / 1024) / (1 - ‖u‖ / 1024) by rw [pow_one]] at h
  have htail : (1 / 1024 : ℝ) * (‖u‖ / 1024) / (1 - ‖u‖ / 1024) ≤ 5 / 257024 := by
    have hu' : |(‖u‖ : ℝ)| ≤ 20 := by rwa [abs_of_nonneg (norm_nonneg u)]
    have h := Qser_tail_aux (u := ‖u‖) hu'
    simpa [abs_of_nonneg (norm_nonneg u)] using h
  exact h.trans htail

lemma QserC_ne_zero {u : ℂ} (hu : ‖u‖ ≤ 20) : QserC u ≠ 0 := by
  intro hzero
  have h := QserC_sub_const_le hu
  rw [hzero, zero_sub, norm_neg] at h
  have hc : ‖((1 / 6144 : ℝ) : ℂ)‖ = 1 / 6144 := by simp
  rw [hc] at h
  norm_num at h

def aR (k : ℕ) : ℝ := (-1 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ)
def aCoef (k : ℕ) : ℂ := (aR k : ℂ)

def aSerC : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ aCoef

def Afun (u : ℂ) : ℂ := aSerC.sum u

lemma abs_aR_le (k : ℕ) : |aR k| ≤ 1 / (Nat.factorial k : ℝ) := by
  unfold aR
  have hnum : |(-1 : ℝ) ^ k| = 1 := by simp
  have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (2 * k + 2) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : k ≤ 2 * k + 2)
  rw [abs_div, hnum, abs_of_pos (by positivity : (0:ℝ) < (Nat.factorial (2 * k + 2) : ℝ))]
  exact one_div_le_one_div_of_le (by positivity) hfac

lemma abs_aCoef_le (k : ℕ) : ‖aCoef k‖ ≤ 1 / (Nat.factorial k : ℝ) := by
  rw [show ‖aCoef k‖ = |aR k| by simp [aCoef, Complex.norm_real]]
  exact abs_aR_le k

lemma aSerC_radius_top : aSerC.radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  have hbound : ∀ k : ℕ, ‖aSerC k‖ * (r : ℝ) ^ k ≤
      (1 / (Nat.factorial k : ℝ)) * (r : ℝ) ^ k := by
    intro k
    change ‖(FormalMultilinearSeries.ofScalars ℂ aCoef) k‖ * (r : ℝ) ^ k ≤ _
    rw [FormalMultilinearSeries.ofScalars_norm]
    change ‖aCoef k‖ * (r : ℝ) ^ k ≤ _
    exact mul_le_mul_of_nonneg_right (abs_aCoef_le k) (pow_nonneg r.coe_nonneg k)
  have hsum : Summable (fun k : ℕ => (1 / (Nat.factorial k : ℝ)) * (r : ℝ) ^ k) := by
    have := (Real.summable_pow_div_factorial (r : ℝ))
    convert this using 1
    ext k
    rw [one_div_mul_eq_div]
  exact Summable.of_nonneg_of_le (fun k => by positivity) hbound hsum

lemma Afun_hasFPS : HasFPowerSeriesOnBall Afun aSerC 0 ⊤ := by
  have hpos : (0 : ℝ≥0∞) < aSerC.radius := by rw [aSerC_radius_top]; exact ENNReal.zero_lt_top
  have h := FormalMultilinearSeries.hasFPowerSeriesOnBall aSerC hpos
  rwa [aSerC_radius_top] at h

lemma Afun_hasSum (u : ℂ) :
    HasSum (fun k : ℕ => aCoef k * u ^ k) (Afun u) := by
  have hmem : u ∈ Metric.eball (0 : ℂ) (⊤ : ℝ≥0∞) := by simp
  have hs := Afun_hasFPS.hasSum hmem
  have hfun : (fun k : ℕ => aSerC k (fun _ : Fin k => u)) =
      (fun k : ℕ => aCoef k * u ^ k) := by
    ext k
    rw [show aSerC k = (FormalMultilinearSeries.ofScalars ℂ aCoef) k from rfl]
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp [smul_eq_mul]
  rw [zero_add, hfun] at hs
  exact hs

lemma Afun_analyticAt (u : ℂ) : AnalyticAt ℂ Afun u :=
  Afun_hasFPS.analyticOnNhd u (by simp)

lemma fact_ge_fact_mul_pow10 (k : ℕ) :
    (Nat.factorial k : ℝ) * 10 ^ k ≤ (Nat.factorial (2 * k + 2) : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hfac : (Nat.factorial (2 * (k + 1) + 2) : ℝ) =
        (2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ) *
          (Nat.factorial (2 * k + 2) : ℝ) := by
      have h : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
      rw [h, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have hstep : (k + 1 : ℝ) * 10 ≤
        (2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hk : (0 : ℝ) ≤ ((Nat.factorial k : ℝ) * 10 ^ k) := by positivity
    calc (Nat.factorial (k + 1) : ℝ) * 10 ^ (k + 1)
        = ((k + 1 : ℝ) * 10) * ((Nat.factorial k : ℝ) * 10 ^ k) := by
          rw [Nat.factorial_succ]; push_cast; rw [pow_succ]; ring
      _ ≤ ((2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ)) *
            ((Nat.factorial k : ℝ) * 10 ^ k) := by
          exact mul_le_mul_of_nonneg_right hstep hk
      _ ≤ ((2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ)) *
            (Nat.factorial (2 * k + 2) : ℝ) := by
          exact mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ) *
            (Nat.factorial (2 * k + 2) : ℝ) := by ring

lemma t20_le (k : ℕ) :
    (20 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) ≤ (2 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  have hf := fact_ge_fact_mul_pow10 k
  have hden : (0 : ℝ) < (Nat.factorial (2 * k + 2) : ℝ) := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  calc (20 : ℝ) ^ k * (Nat.factorial k : ℝ)
      = (2 : ℝ) ^ k * ((Nat.factorial k : ℝ) * 10 ^ k) := by
        rw [show (20 : ℝ) ^ k = (2 : ℝ) ^ k * 10 ^ k by
          rw [← mul_pow]; norm_num]
        ring
    _ ≤ (2 : ℝ) ^ k * (Nat.factorial (2 * k + 2) : ℝ) := by
        exact mul_le_mul_of_nonneg_left hf (by positivity)

lemma t20_summable : Summable (fun k : ℕ => (20 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ)) := by
  have h := Real.summable_pow_div_factorial (2 : ℝ)
  exact Summable.of_nonneg_of_le (fun k => by positivity) (fun k => t20_le k) h

lemma two_tsum_le_eleven : ∑' k : ℕ, (2 : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ 11 := by
  have hsum : Summable (fun k : ℕ => (2 : ℝ) ^ k / (Nat.factorial k : ℝ)) :=
    Real.summable_pow_div_factorial 2
  have htail : Summable (fun k : ℕ => (2 : ℝ) ^ (k + 4) / (Nat.factorial (k + 4) : ℝ)) := by
    have := ((summable_nat_add_iff 4).mpr hsum)
    simpa [Nat.add_comm] using this
  have hbound : ∀ k : ℕ, (2 : ℝ) ^ (k + 4) / (Nat.factorial (k + 4) : ℝ) ≤
      (2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num [Nat.factorial]
    | succ k ih =>
      have hfac : (Nat.factorial (k + 1 + 4) : ℝ) = (k + 5 : ℝ) * (Nat.factorial (k + 4) : ℝ) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hpos : 0 < (2 : ℝ) ^ (k + 4) / (Nat.factorial (k + 4) : ℝ) := by positivity
      calc (2 : ℝ) ^ (k + 1 + 4) / (Nat.factorial (k + 1 + 4) : ℝ)
          = ((2 : ℝ) ^ (k + 4) / (Nat.factorial (k + 4) : ℝ)) * (2 / (k + 5 : ℝ)) := by
            rw [hfac, show (2 : ℝ) ^ (k + 1 + 4) = (2 : ℝ) ^ (k + 4) * 2 by rw [pow_succ]]
            field_simp
        _ ≤ ((2 : ℝ) ^ (k + 4) / (Nat.factorial (k + 4) : ℝ)) * (1 / 2) := by
            apply mul_le_mul_of_nonneg_left _ hpos.le
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
        _ ≤ ((2 : ℝ) * (1 / 2 : ℝ) ^ k) * (1 / 2) := by
            exact mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = (2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hgeom : Summable (fun k : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_le := htail.tsum_le_tsum hbound hgeom
  have hsplit : ∑' k : ℕ, (2 : ℝ) ^ k / (Nat.factorial k : ℝ) =
      ∑ k ∈ Finset.range 4, (2 : ℝ) ^ k / (Nat.factorial k : ℝ) +
        ∑' k : ℕ, (2 : ℝ) ^ (k + 4) / (Nat.factorial (k + 4) : ℝ) := by
    have h1 : HasSum (fun k : ℕ => (2 : ℝ) ^ (k + 4) / (Nat.factorial (k + 4) : ℝ))
        (∑' k : ℕ, (2 : ℝ) ^ k / (Nat.factorial k : ℝ) -
          ∑ k ∈ Finset.range 4, (2 : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
      have h' := (hasSum_nat_add_iff' (f := fun k : ℕ => (2 : ℝ) ^ k / (Nat.factorial k : ℝ))
        (g := ∑' k : ℕ, (2 : ℝ) ^ k / (Nat.factorial k : ℝ)) 4).mpr hsum.hasSum
      simpa using h'
    have h1eq := h1.tsum_eq
    linarith
  rw [hsplit]
  have hfinite : ∑ k ∈ Finset.range 4, (2 : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ 20 / 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hgeom_eq : ∑' k : ℕ, (2 : ℝ) * (1 / 2 : ℝ) ^ k = 4 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hgeom_eq] at htail_le
  linarith

lemma Afun_norm_le {u : ℂ} (hu : ‖u‖ ≤ 20) : ‖Afun u‖ ≤ 11 := by
  have hsum := Afun_hasSum u
  have hterm : ∀ k : ℕ, ‖aCoef k * u ^ k‖ ≤ (20 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) := by
    intro k
    rw [norm_mul, norm_pow]
    rw [show ‖aCoef k‖ = |aR k| by simp [aCoef, Complex.norm_real]]
    unfold aR
    have hnum : |(-1 : ℝ) ^ k| = 1 := by simp
    rw [abs_div, hnum, abs_of_pos (by positivity : (0:ℝ) < (Nat.factorial (2 * k + 2) : ℝ))]
    calc 1 / (Nat.factorial (2 * k + 2) : ℝ) * ‖u‖ ^ k
        ≤ 1 / (Nat.factorial (2 * k + 2) : ℝ) * (20 : ℝ) ^ k := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu k) (by positivity)
      _ = (20 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) := by rw [one_div_mul_eq_div]
  have hterm_sum : Summable (fun k : ℕ => ‖aCoef k * u ^ k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm t20_summable
  have hval : ‖Afun u‖ ≤ ∑' k : ℕ, (20 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) := by
    calc ‖Afun u‖ = ‖∑' k : ℕ, aCoef k * u ^ k‖ := by rw [hsum.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖aCoef k * u ^ k‖ := norm_tsum_le_tsum_norm hterm_sum
      _ ≤ ∑' k : ℕ, (20 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) :=
            hterm_sum.tsum_le_tsum hterm t20_summable
  have htotal : ∑' k : ℕ, (20 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) ≤ 11 := by
    have hle1 : ∑' k : ℕ, (20 : ℝ) ^ k / (Nat.factorial (2 * k + 2) : ℝ) ≤
        ∑' k : ℕ, (2 : ℝ) ^ k / (Nat.factorial k : ℝ) :=
      t20_summable.tsum_le_tsum t20_le (Real.summable_pow_div_factorial 2)
    exact hle1.trans two_tsum_le_eleven
  exact hval.trans htotal

def Ffun (u : ℂ) : ℂ := Afun u / QserC u

lemma Ffun_analyticAt {u : ℂ} (hu : ‖u‖ ≤ 20) : AnalyticAt ℂ Ffun u :=
  (Afun_analyticAt u).div (QserC_analyticAt u) (QserC_ne_zero hu)

lemma QserC_norm_ge {u : ℂ} (hu : ‖u‖ ≤ 20) : (1 / 7000 : ℝ) ≤ ‖QserC u‖ := by
  have h := QserC_sub_const_le hu
  have htri : |‖QserC u‖ - 1 / 6144| ≤ 5 / 257024 := by
    have h2 : |‖QserC u‖ - ‖((1 / 6144 : ℝ) : ℂ)‖| ≤
        ‖QserC u - ((1 / 6144 : ℝ) : ℂ)‖ := abs_norm_sub_norm_le _ _
    have hc : ‖((1 / 6144 : ℝ) : ℂ)‖ = 1 / 6144 := by simp
    rw [hc] at h2
    exact h2.trans h
  rw [abs_le] at htri
  norm_num at htri ⊢
  linarith

lemma Ffun_norm_le {u : ℂ} (hu : ‖u‖ ≤ 20) : ‖Ffun u‖ ≤ 77000 := by
  unfold Ffun
  rw [norm_div]
  have hA := Afun_norm_le hu
  have hQ := QserC_norm_ge hu
  have hQpos : 0 < ‖QserC u‖ := lt_of_lt_of_le (by norm_num) hQ
  have hinv : ‖QserC u‖⁻¹ ≤ 7000 := by
    rw [inv_le_comm₀ hQpos (by norm_num)]
    simpa using hQ
  calc ‖Afun u‖ / ‖QserC u‖ = ‖Afun u‖ * ‖QserC u‖⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ 11 * 7000 := by
        apply mul_le_mul hA hinv (inv_nonneg.mpr hQpos.le) (by norm_num)
    _ = 77000 := by norm_num

end CD005Envelope
