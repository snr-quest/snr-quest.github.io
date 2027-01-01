import QuantileDerivative
import CondenserContinuity
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Nodal

open CD005Quantile CD005Condenser

/-- The interior quantile grid point `(k+1)/(m+1)`. -/
def gridCoord (m : ℕ) (k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))

lemma gridCoord_mem (m : ℕ) (i : Fin m) : gridCoord m (i : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gridCoord
  constructor
  · positivity
  · rw [div_le_one (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
    push_cast
    have hi := i.isLt
    have hle : (i : ℕ) + 1 ≤ m + 1 := by omega
    exact_mod_cast hle

lemma gridCoord_injective (m : ℕ) :
    Function.Injective (fun i : Fin m => gridCoord m (i : ℕ)) := by
  intro i j h
  unfold gridCoord at h
  have hD : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul := congrArg (fun x : ℝ => x * ((m + 1 : ℕ) : ℝ)) h
  field_simp [hD] at hmul
  have hnat : (i : ℕ) + 1 = (j : ℕ) + 1 := by exact_mod_cast hmul
  exact Fin.ext (by omega)

/-- Endpoint penalty bound on the support interval `[A, 1]`. -/
lemma max_zero_log_endpoint_bounds {A x : ℝ} (hA : A < -1)
    (hxA : A ≤ x) (hx1 : x ≤ 1) :
    max 0 (Real.log |x - A|) + max 0 (Real.log |x - 1|) ≤
      2 * Real.log (1 - A) := by
  have h1A : 1 < 1 - A := by linarith
  have hlog : 0 < Real.log (1 - A) := Real.log_pos h1A
  have h1 : max 0 (Real.log |x - A|) ≤ Real.log (1 - A) := by
    apply max_le hlog.le
    by_cases hd : |x - A| = 0
    · rw [hd, Real.log_zero]
      exact hlog.le
    · have hpos : 0 < |x - A| := abs_pos.mpr (abs_ne_zero.mp hd)
      have hle : |x - A| ≤ 1 - A := by
        rw [abs_of_nonneg (sub_nonneg.mpr hxA)]
        linarith
      exact Real.log_le_log hpos hle
  have h2 : max 0 (Real.log |x - 1|) ≤ Real.log (1 - A) := by
    apply max_le hlog.le
    by_cases hd : |x - 1| = 0
    · rw [hd, Real.log_zero]
      exact hlog.le
    · have hpos : 0 < |x - 1| := abs_pos.mpr (abs_ne_zero.mp hd)
      have hle : |x - 1| ≤ 1 - A := by
        rw [abs_of_nonpos (sub_nonpos.mpr hx1)]
        linarith
      exact Real.log_le_log hpos hle
  linarith

/-- The global quantile map stays in `[A, 1]` on `[0,1]`. -/
lemma globalQuantile_mem_Icc {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    globalQuantile hAc hc1 u ∈ Set.Icc A 1 := by
  have hmem := globalQuantile_mem_support hAc hc1 hu
  rcases hmem with h | h
  · exact ⟨h.1, by linarith [h.2, hc1]⟩
  · exact ⟨by linarith [h.1, hc1], h.2⟩

/-- Global logarithmic derivative lower bound for the interior quantile nodes. -/
theorem global_quantile_log_derivative_lower {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {m : ℕ} (hm : 0 < m) (i : Fin m) :
    let t := globalQuantile hAc hc1
    let D : ℝ := ((m + 1 : ℕ) : ℝ)
    Real.log |∏ j ∈ Finset.univ.erase i,
        (t (gridCoord m (i : ℕ)) - t (gridCoord m (j : ℕ)))| ≥
      D * globalLogPotential A c (t (gridCoord m (i : ℕ))) -
        (max 0 (Real.log |t (gridCoord m (i : ℕ)) - A|) +
          max 0 (Real.log |t (gridCoord m (i : ℕ)) - 1|)) := by
  intro t D
  have hspec := globalQuantileSpec hAc hc1
  have hmod : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |u - x| ≤ globalHolderConstant A c * Real.sqrt |t x - t u| :=
    fun x hx u hu => hspec.modulus hx u hu
  have h := quantile_log_derivative_lower (t := t) (L := globalHolderConstant A c)
    hspec.hL hspec.hmono hmod hm i
  have hcoord : gridCoord m (i : ℕ) ∈ Set.Icc (0 : ℝ) 1 := gridCoord_mem m i
  have hM := CD005Cauchy.condenserMass_eq_one hAc hc1
  have hint := global_quantile_log_integral_of_mass_one hAc hc1 hM hcoord rfl
  simp only [gridCoord] at hint h ⊢
  rw [hint] at h
  have h0 : t 0 = A := globalQuantile_zero hAc hc1
  have h1 : t 1 = 1 := globalQuantile_one hAc hc1
  simpa only [h0, h1] using h

/-- Exterior upper bound for the nodal polynomial at `R > 1`. -/
theorem global_quantile_nodal_upper_exterior {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) (m : ℕ) :
    let t := globalQuantile hAc hc1
    let D : ℝ := ((m + 1 : ℕ) : ℝ)
    |(Lagrange.nodal (Finset.range m)
        (fun k : ℕ => t (gridCoord m k))).eval R| ≤
      Real.exp (D * globalLogPotential A c R +
        |(Real.log |R - A|)| + |(Real.log |R - 1|)|) := by
  intro t D
  have hM := CD005Cauchy.condenserMass_eq_one hAc hc1
  have hup := (global_nodal_abs_bounds_below_potential_of_mass_one hAc hc1 hM hR1 m).2
  have hD : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine hup.trans (Real.exp_le_exp.mpr ?_)
  have hid : ((m + 1 : ℕ) : ℝ) *
      (globalLogPotential A c R +
        (|(Real.log |R - A|)| + |(Real.log |R - 1|)|) / ((m + 1 : ℕ) : ℝ)) =
      (((m + 1 : ℕ) : ℝ) * globalLogPotential A c R +
        |(Real.log |R - A|)| + |(Real.log |R - 1|)|) := by
    field_simp [hD]
    ring
  rw [hid]

/-- Exterior numerator product bound on the plate nodes. -/
theorem global_quantile_nodal_R_product_le {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) (m : ℕ) (i : Fin m) :
    let t := globalQuantile hAc hc1
    let D : ℝ := ((m + 1 : ℕ) : ℝ)
    |∏ j ∈ Finset.univ.erase i, (R - t (gridCoord m (j : ℕ)))| ≤
      Real.exp (D * globalLogPotential A c R +
        |(Real.log |R - A|)| + 2 * |(Real.log |R - 1|)|) := by
  intro t D
  let P := Lagrange.nodal (Finset.range m) (fun k : ℕ => t (gridCoord m k))
  have hP : P.eval R = ∏ j : Fin m, (R - t (gridCoord m (j : ℕ))) := by
    dsimp [P]
    rw [Lagrange.eval_nodal, Finset.prod_range]
  have hle1 : t (gridCoord m (i : ℕ)) ≤ 1 := by
    have hmem := globalQuantile_mem_Icc hAc hc1 (gridCoord_mem m i)
    exact hmem.2
  have hRpos : 0 < R - t (gridCoord m (i : ℕ)) := by linarith
  have hmul := Finset.mul_prod_erase Finset.univ
    (fun j : Fin m => R - t (gridCoord m (j : ℕ))) (Finset.mem_univ i)
  have hprod_eq : |∏ j ∈ Finset.univ.erase i, (R - t (gridCoord m (j : ℕ)))| =
      |P.eval R| / (R - t (gridCoord m (i : ℕ))) := by
    rw [hP]
    have hP' : ∏ j : Fin m, (R - t (gridCoord m (j : ℕ))) =
        (∏ j ∈ Finset.univ.erase i, (R - t (gridCoord m (j : ℕ)))) *
          (R - t (gridCoord m (i : ℕ))) := by
      rw [← hmul, mul_comm]
    rw [hP', abs_mul, abs_of_pos hRpos]
    field_simp [hRpos.ne']
  have hbound := global_quantile_nodal_upper_exterior (A := A) (c := c) (R := R) hAc hc1 hR1 m
  calc |∏ j ∈ Finset.univ.erase i, (R - t (gridCoord m (j : ℕ)))|
      = |P.eval R| / (R - t (gridCoord m (i : ℕ))) := hprod_eq
    _ ≤ |P.eval R| / (R - 1) := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) ?_
        linarith
    _ ≤ Real.exp (D * globalLogPotential A c R +
          |(Real.log |R - A|)| + |(Real.log |R - 1|)|) / (R - 1) := by
        have hbound_le : |P.eval R| ≤ Real.exp (D * globalLogPotential A c R +
            |(Real.log |R - A|)| + |(Real.log |R - 1|)|) := by
          rcases hbound with h | h
          · exact h.le
          · exact h.le
        apply div_le_div_of_nonneg_right hbound_le (by linarith)
    _ = Real.exp (D * globalLogPotential A c R +
          |(Real.log |R - A|)| + |(Real.log |R - 1|)| - Real.log (R - 1)) := by
        have hpos : 0 < R - 1 := by linarith
        rw [Real.exp_sub, Real.exp_log hpos]
    _ ≤ Real.exp (D * globalLogPotential A c R +
          |(Real.log |R - A|)| + 2 * |(Real.log |R - 1|)|) := by
        apply Real.exp_le_exp.mpr
        have habs : |R - 1| = R - 1 := abs_of_pos (by linarith)
        rw [habs]
        have h3 : -Real.log (R - 1) ≤ |Real.log (R - 1)| := neg_le_abs _
        linarith [abs_nonneg (Real.log (R - 1))]

/-- Plate constancy of the genuine logarithmic potential: the remaining
analytic input separating the quantile nodal bounds from the literal
`PotentialSpec` interface. -/
structure PlateConstancy (A c : ℝ) : Prop where
  hright : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    globalLogPotential A c t = globalLogPotential A c 1
  hleft : ∀ t ∈ Set.Icc A c,
    globalLogPotential A c t = globalLogPotential A c c

/-- Under plate constancy, the genuine logarithmic potential satisfies the
condenser `PotentialSpec` interface. -/
theorem potentialSpec_globalLogPotential {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) (hplate : PlateConstancy A c) :
    PotentialSpec A c R (globalLogPotential A c) := by
  have hlogPot := potentialSpec_logPotential_of_plateConstants hAc hc1 hR1
    (by
      intro x hx
      rw [logPotential_eq_globalLogPotential, logPotential_eq_globalLogPotential]
      exact hplate.hright x hx)
    (by
      intro x hx
      rw [logPotential_eq_globalLogPotential, logPotential_eq_globalLogPotential]
      exact hplate.hleft x hx)
  have hfun : globalLogPotential A c = logPotential A c :=
    funext (fun z => (logPotential_eq_globalLogPotential (A := A) (c := c) (z := z)).symm)
  rw [hfun]
  exact hlogPot

end CD005Nodal
