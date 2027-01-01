import CondenserUniform
import MassFinal
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Nodal

open CD005Quantile CD005Condenser

/-- For a nonnegative truncation threshold, the truncated logarithmic kernel is
bounded above by the positive part of the raw logarithm. -/
lemma truncatedLog_le_max_zero_log {T : ℝ} (hT : 0 ≤ T) (z y : ℝ) :
    truncatedLog T z y ≤ max 0 (Real.log |z - y|) := by
  unfold truncatedLog
  have hpos : 0 < max (Real.exp (-T)) |z - y| := by
    exact lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hle : Real.exp (-T) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmax : max (Real.exp (-T)) |z - y| ≤ max 1 |z - y| :=
    max_le_max hle le_rfl
  refine (Real.log_le_log hpos hmax).trans ?_
  by_cases h : (1 : ℝ) ≤ |z - y|
  · rw [max_eq_right h]
    exact le_max_right 0 (Real.log |z - y|)
  · have hle1 : |z - y| ≤ 1 := le_of_not_ge h
    rw [max_eq_left hle1, Real.log_one]
    exact le_max_left 0 (Real.log |z - y|)

/-- Distinct naturals have real distance at least one. -/
lemma one_le_abs_cast_sub {a b : ℕ} (hab : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne hab with h | h
  · have hnat : 1 ≤ b - a := by omega
    have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
      rw [Nat.cast_sub h.le]
    rw [abs_sub_comm, ← hcast]
    exact_mod_cast hnat
  · have hnat : 1 ≤ a - b := by omega
    have hcast : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by
      rw [Nat.cast_sub h.le]
    rw [← hcast]
    exact_mod_cast hnat

/-- Integrability of the raw logarithmic kernel along a quantile map, derived
from the truncation machinery and the CDF modulus. -/
lemma intervalIntegrable_log_distance_of_modulus {t : ℝ → ℝ} {L c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (ht : MonotoneOn t (Set.Icc 0 1)) (hL : 0 ≤ L)
    (hmodc : ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - c| ≤ L * Real.sqrt |t c - t u|) :
    IntervalIntegrable (fun u => Real.log |t c - t u|) volume 0 1 := by
  have htrI := integrableOn_truncatedLog (t := t) (c := c) (T := 0) hc ht
  have herrI := (integrableOn_logTruncationError_and_integral_le
    (t := t) (c := c) (T := 0) hL ht hmodc).1
  have hd := htrI.sub herrI
  have hii : IntegrableOn (fun u => Real.log |t c - t u|) (Set.Icc 0 1) := by
    apply hd.congr
    filter_upwards [ae_truncatedLog_eq_log_add_error (t := t) (c := c)
      (T := 0) (L := L) hmodc] with u hu
    change truncatedLog 0 (t c) (t u) - logTruncationError 0 (t c) (t u) =
      Real.log |t c - t u|
    linarith
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le
    (by norm_num : (0 : ℝ) ≤ 1)).mpr hii

/-- Lower bound for the nodal derivative product at a grid quantile point:
the discrete logarithmic product is at least `D` times the raw logarithmic
potential minus endpoint penalties, where `D = m+1` and the grid consists of
the `m` interior quantiles `1/(m+1), ..., m/(m+1)`. -/
theorem quantile_log_derivative_lower {t : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ht : MonotoneOn t (Set.Icc (0 : ℝ) 1))
    (hmod : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |u - c| ≤ L * Real.sqrt |t c - t u|)
    {m : ℕ} (hm : 0 < m) (i : Fin m) :
    let D : ℝ := ((m + 1 : ℕ) : ℝ)
    let c : ℝ := (((i : ℕ) + 1 : ℕ) : ℝ) / D
    Real.log |∏ j ∈ Finset.univ.erase i,
        (t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D))| ≥
      D * (∫ u in (0 : ℝ)..1, Real.log |t c - t u|) -
        (max 0 (Real.log |t c - t 0|) + max 0 (Real.log |t c - t 1|)) := by
  intro D c
  let M : ℝ := max L 1
  let T : ℝ := 2 * Real.log (D * M)
  have hmpos : (0 : ℝ) < D := by dsimp [D]; positivity
  have hM1 : 1 ≤ M := le_max_right L 1
  have hDM : 0 < D * M := mul_pos hmpos (lt_of_lt_of_le zero_lt_one hM1)
  have hD1 : (1 : ℝ) ≤ D := by
    dsimp [D]
    exact_mod_cast (show 1 ≤ m + 1 by omega)
  have hDM1 : 1 ≤ D * M := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ D * M := mul_le_mul hD1 hM1 (by norm_num) (by linarith)
  have hT : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hDM1)
  have hgrid_mem : ∀ j : Fin m, ((((j : ℕ) + 1 : ℕ) : ℝ) / D) ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    constructor
    · positivity
    · rw [div_le_one hmpos]
      dsimp [D]
      push_cast
      have hj := j.isLt
      have hle : (j : ℕ) + 1 ≤ m + 1 := by omega
      exact_mod_cast hle
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := hgrid_mem i
  have hsep : ∀ j : Fin m, j ≠ i →
      (1 : ℝ) ≤ |((((j : ℕ) + 1 : ℕ) : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ))| := by
    intro j hj
    apply one_le_abs_cast_sub
    intro h
    apply hj
    apply Fin.ext
    omega
  have hu_sep : ∀ j : Fin m, j ≠ i →
      (1 : ℝ) / D ≤ |((((j : ℕ) + 1 : ℕ) : ℝ) / D) - c| := by
    intro j hj
    have hnum := hsep j hj
    have hfrac : ((((j : ℕ) + 1 : ℕ) : ℝ) / D) - c =
        (((((j : ℕ) + 1 : ℕ) : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ)) / D) := by
      dsimp [c]
      rw [div_sub_div_same]
    rw [hfrac, abs_div, abs_of_pos hmpos]
    exact div_le_div_of_nonneg_right hnum hmpos.le
  have htr_eq : ∀ j : Fin m, j ≠ i →
      truncatedLog T (t c) (t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)) =
        Real.log |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| := by
    intro j hj
    have hu := hgrid_mem j
    have hmodj := hmod c hc_mem ((((j : ℕ) + 1 : ℕ) : ℝ) / D) hu
    have hLleM : L ≤ M := le_max_left L 1
    have hMle : |((((j : ℕ) + 1 : ℕ) : ℝ) / D) - c| ≤
        M * Real.sqrt |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| :=
      hmodj.trans (mul_le_mul_of_nonneg_right hLleM (Real.sqrt_nonneg _))
    have h1 : (1 : ℝ) / D ≤
        M * Real.sqrt |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| :=
      (hu_sep j hj).trans hMle
    have h1' : (1 : ℝ) ≤ D * (M * Real.sqrt |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)|) := by
      rw [div_le_iff₀ hmpos] at h1
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h1
    have hsq : (1 : ℝ) / (D * M) ≤
        Real.sqrt |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| := by
      rw [div_le_iff₀ hDM]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (D * (M * Real.sqrt |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)|)) * 1 := by
              nlinarith [h1']
        _ = Real.sqrt |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| * (D * M) := by ring
    have hsq2 : (1 / (D * M)) ^ 2 ≤
        |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| := by
      have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (D * M)) hsq 2
      rwa [Real.sq_sqrt (abs_nonneg _)] at h2
    have hexp : Real.exp (-T) = (1 / (D * M)) ^ 2 := by
      dsimp [T]
      calc Real.exp (-(2 * Real.log (D * M)))
          = Real.exp (-Real.log (D * M) + -Real.log (D * M)) := by ring_nf
        _ = Real.exp (-Real.log (D * M)) * Real.exp (-Real.log (D * M)) :=
              Real.exp_add _ _
        _ = (1 / (D * M)) * (1 / (D * M)) := by
              rw [Real.exp_neg, Real.exp_log hDM]
              simp only [one_div]
        _ = (1 / (D * M)) ^ 2 := by ring
    dsimp [truncatedLog]
    rw [max_eq_right (hexp.le.trans hsq2)]
  let f : ℝ → ℝ := fun u => truncatedLog T (t c) (t u)
  obtain ⟨hdown, hup⟩ := truncatedLog_comp_valley (t := t) (c := c) (T := T) hc_mem ht
  have hval := (valley_gridAverage_bounds hc_mem hdown hup m).1
  have hgridsum : gridAverage f m =
      (∑ j : Fin m, f ((((j : ℕ) + 1 : ℕ) : ℝ) / D)) / D := by
    unfold gridAverage
    rw [Finset.sum_range]
  have hsum_ge : (∫ x in (0 : ℝ)..1, f x) - f 1 / D + (f c - f 0) / D ≤
      (∑ j : Fin m, f ((((j : ℕ) + 1 : ℕ) : ℝ) / D)) / D := by
    rw [← hgridsum]
    exact hval
  have hDsum : (∫ x in (0 : ℝ)..1, f x) * D - f 1 + (f c - f 0) ≤
      ∑ j : Fin m, f ((((j : ℕ) + 1 : ℕ) : ℝ) / D) := by
    have h := mul_le_mul_of_nonneg_right hsum_ge hmpos.le
    have hR : ((∑ j : Fin m, f ((((j : ℕ) + 1 : ℕ) : ℝ) / D)) / D) * D =
        ∑ j : Fin m, f ((((j : ℕ) + 1 : ℕ) : ℝ) / D) := by
      field_simp
    have hL : ((∫ x in (0 : ℝ)..1, f x) - f 1 / D + (f c - f 0) / D) * D =
        (∫ x in (0 : ℝ)..1, f x) * D - f 1 + (f c - f 0) := by
      field_simp
    rw [hR, hL] at h
    exact h
  have hfc : f c = -T := by
    dsimp [f]
    exact truncatedLog_self T (t c)
  have hui : f ((((i : ℕ) + 1 : ℕ) : ℝ) / D) = -T := by
    have hc_eq : c = ((((i : ℕ) + 1 : ℕ) : ℝ) / D) := rfl
    rw [← hc_eq]
    exact hfc
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, f ((((j : ℕ) + 1 : ℕ) : ℝ) / D)
      = (∑ j : Fin m, f ((((j : ℕ) + 1 : ℕ) : ℝ) / D)) - (-T) := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun j : Fin m => f ((((j : ℕ) + 1 : ℕ) : ℝ) / D)) (Finset.mem_univ i)
    rw [hui] at hadd
    linarith
  have hlog_prod : Real.log |∏ j ∈ Finset.univ.erase i,
        (t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D))|
      = ∑ j ∈ Finset.univ.erase i,
          Real.log |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| := by
    rw [Finset.abs_prod]
    apply Real.log_prod
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    apply abs_ne_zero.mpr
    intro hzero
    have htc : t c = t ((((j : ℕ) + 1 : ℕ) : ℝ) / D) := sub_eq_zero.mp hzero
    have hmod0 := hmod c hc_mem ((((j : ℕ) + 1 : ℕ) : ℝ) / D) (hgrid_mem j)
    rw [← htc, sub_self, abs_zero, Real.sqrt_zero, mul_zero] at hmod0
    have hu_eq : ((((j : ℕ) + 1 : ℕ) : ℝ) / D) = c := by
      have := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hmod0 (abs_nonneg _)))
      exact this
    have hnum : (((j : ℕ) + 1 : ℕ) : ℝ) = (((i : ℕ) + 1 : ℕ) : ℝ) := by
      have := congrArg (fun x => x * D) hu_eq
      dsimp [c] at this
      field_simp [hmpos.ne'] at this
      linarith
    have hnat : (j : ℕ) + 1 = (i : ℕ) + 1 := by exact_mod_cast hnum
    exact hji (Fin.ext (by omega))
  have herase_log : ∑ j ∈ Finset.univ.erase i, f ((((j : ℕ) + 1 : ℕ) : ℝ) / D)
      = ∑ j ∈ Finset.univ.erase i,
          Real.log |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| := by
    apply Finset.sum_congr rfl
    intro j hj
    exact htr_eq j (Finset.mem_erase.mp hj).1
  have hInt_le : ∫ u in (0 : ℝ)..1, Real.log |t c - t u| ≤
      ∫ u in (0 : ℝ)..1, f u := by
    have heq := integral_truncatedLog_eq_add_error (t := t) (c := c)
      (T := T) (L := L) hc_mem ht hL (hmod c hc_mem)
    have herr := (integrableOn_logTruncationError_and_integral_le
      (t := t) (c := c) (T := T) hL ht (hmod c hc_mem)).1
    have hnn : 0 ≤ ∫ u in Set.Icc (0 : ℝ) 1,
        logTruncationError T (t c) (t u) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc
        (fun u _ => logTruncationError_nonneg T (t c) (t u))
    dsimp [f]
    linarith
  have hf0 : f 0 ≤ max 0 (Real.log |t c - t 0|) := by
    dsimp [f]
    exact truncatedLog_le_max_zero_log hT (t c) (t 0)
  have hf1 : f 1 ≤ max 0 (Real.log |t c - t 1|) := by
    dsimp [f]
    exact truncatedLog_le_max_zero_log hT (t c) (t 1)
  have hsum_eq_log : ∑ j ∈ Finset.univ.erase i, f ((((j : ℕ) + 1 : ℕ) : ℝ) / D)
      = ∑ j ∈ Finset.univ.erase i,
          Real.log |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| := herase_log
  have hkey : D * (∫ x in (0 : ℝ)..1, f x) - f 1 - f 0 ≤
      ∑ j ∈ Finset.univ.erase i,
        Real.log |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| := by
    have h1 := hDsum
    rw [hfc] at h1
    have h2 : (∑ j : Fin m, f ((((j : ℕ) + 1 : ℕ) : ℝ) / D)) =
        -T + ∑ j ∈ Finset.univ.erase i,
          Real.log |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| := by
      rw [← herase_log]
      linarith [hsum_erase]
    rw [h2] at h1
    linarith
  have hfinal : D * (∫ u in (0 : ℝ)..1, Real.log |t c - t u|) - f 1 - f 0 ≤
      ∑ j ∈ Finset.univ.erase i,
        Real.log |t c - t ((((j : ℕ) + 1 : ℕ) : ℝ) / D)| := by
    have hmul : D * (∫ u in (0 : ℝ)..1, Real.log |t c - t u|) ≤
        D * (∫ u in (0 : ℝ)..1, f u) :=
      mul_le_mul_of_nonneg_left hInt_le hmpos.le
    linarith
  rw [hlog_prod]
  linarith

end CD005Nodal
