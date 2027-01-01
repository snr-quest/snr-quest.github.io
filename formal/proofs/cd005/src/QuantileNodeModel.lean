import NodalBounds
import ModelPoleLowerBound
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Nodal

open CD005Quantile CD005Condenser

/-- Distinct quantile grid nodes have distinct images. -/
lemma globalQuantile_grid_ne {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {m : ℕ} {i j : Fin m} (hij : j ≠ i) :
    globalQuantile hAc hc1 (gridCoord m (i : ℕ)) ≠
      globalQuantile hAc hc1 (gridCoord m (j : ℕ)) := by
  intro heq
  have hspec := globalQuantileSpec hAc hc1
  have hmod := hspec.modulus (gridCoord_mem m i) (gridCoord m (j : ℕ)) (gridCoord_mem m j)
  rw [heq, sub_self, abs_zero, Real.sqrt_zero, mul_zero] at hmod
  have h0 : |gridCoord m (j : ℕ) - gridCoord m (i : ℕ)| = 0 :=
    le_antisymm hmod (abs_nonneg _)
  have hu : gridCoord m (j : ℕ) = gridCoord m (i : ℕ) :=
    sub_eq_zero.mp (abs_eq_zero.mp h0)
  exact hij (gridCoord_injective m hu)

/-- Exponential lower bound for the right-plate nodal derivative product. -/
theorem global_quantile_derivative_lower_exp_right {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {m : ℕ} (hm : 0 < m) (i : Fin m) (hplate : PlateConstancy A c)
    (hright : (-1 : ℝ) ≤ globalQuantile hAc hc1 (gridCoord m (i : ℕ))) :
    Real.exp (((m + 1 : ℕ) : ℝ) * globalLogPotential A c 1 -
        2 * Real.log (1 - A)) ≤
      |∏ j ∈ Finset.univ.erase i,
        (globalQuantile hAc hc1 (gridCoord m (i : ℕ)) -
          globalQuantile hAc hc1 (gridCoord m (j : ℕ)))| := by
  let t := globalQuantile hAc hc1
  let v : Fin m → ℝ := fun j => t (gridCoord m (j : ℕ))
  have hlog := global_quantile_log_derivative_lower (A := A) (c := c) hAc hc1 hm i
  dsimp only [gridCoord] at hlog ⊢
  have hmem := globalQuantile_mem_Icc hAc hc1 (gridCoord_mem m i)
  have hAneg : A < -1 := by linarith
  have hpen := max_zero_log_endpoint_bounds hAneg hmem.1 hmem.2
  have hplat := hplate.hright (v i) ⟨hright, hmem.2⟩
  have hD : 0 ≤ ((m + 1 : ℕ) : ℝ) := by positivity
  have hglp_le : ((m + 1 : ℕ) : ℝ) * globalLogPotential A c 1 -
      2 * Real.log (1 - A) ≤
      ((m + 1 : ℕ) : ℝ) * globalLogPotential A c (v i) -
        (max 0 (Real.log |v i - A|) + max 0 (Real.log |v i - 1|)) := by
    have : globalLogPotential A c (v i) = globalLogPotential A c 1 := hplat
    rw [this]
    linarith [mul_le_mul_of_nonneg_left hpen hD]
  have hprod_ne : (∏ j ∈ Finset.univ.erase i, (v i - v j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero.mpr (globalQuantile_grid_ne hAc hc1 hji)
  have hlog' : ((m + 1 : ℕ) : ℝ) * globalLogPotential A c 1 -
      2 * Real.log (1 - A) ≤ Real.log |∏ j ∈ Finset.univ.erase i, (v i - v j)| := by
    dsimp [t, v]
    exact hglp_le.trans hlog
  calc Real.exp (((m + 1 : ℕ) : ℝ) * globalLogPotential A c 1 -
        2 * Real.log (1 - A))
      ≤ Real.exp (Real.log |∏ j ∈ Finset.univ.erase i, (v i - v j)|) :=
        Real.exp_le_exp.mpr hlog'
    _ = |∏ j ∈ Finset.univ.erase i, (v i - v j)| :=
        Real.exp_log (abs_pos.mpr hprod_ne)

/-- Exponential lower bound for the left-plate nodal derivative product. -/
theorem global_quantile_derivative_lower_exp_left {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    {m : ℕ} (hm : 0 < m) (i : Fin m) (hplate : PlateConstancy A c)
    (hleft : globalQuantile hAc hc1 (gridCoord m (i : ℕ)) ∈ Set.Icc A c) :
    Real.exp (((m + 1 : ℕ) : ℝ) * globalLogPotential A c c -
        2 * Real.log (1 - A)) ≤
      |∏ j ∈ Finset.univ.erase i,
        (globalQuantile hAc hc1 (gridCoord m (i : ℕ)) -
          globalQuantile hAc hc1 (gridCoord m (j : ℕ)))| := by
  let t := globalQuantile hAc hc1
  let v : Fin m → ℝ := fun j => t (gridCoord m (j : ℕ))
  have hlog := global_quantile_log_derivative_lower (A := A) (c := c) hAc hc1 hm i
  dsimp only [gridCoord] at hlog ⊢
  have hmem := globalQuantile_mem_Icc hAc hc1 (gridCoord_mem m i)
  have hAneg : A < -1 := by linarith
  have hpen := max_zero_log_endpoint_bounds hAneg hmem.1 hmem.2
  have hplat := hplate.hleft (v i) hleft
  have hD : 0 ≤ ((m + 1 : ℕ) : ℝ) := by positivity
  have hglp_le : ((m + 1 : ℕ) : ℝ) * globalLogPotential A c c -
      2 * Real.log (1 - A) ≤
      ((m + 1 : ℕ) : ℝ) * globalLogPotential A c (v i) -
        (max 0 (Real.log |v i - A|) + max 0 (Real.log |v i - 1|)) := by
    have : globalLogPotential A c (v i) = globalLogPotential A c c := hplat
    rw [this]
    linarith [mul_le_mul_of_nonneg_left hpen hD]
  have hprod_ne : (∏ j ∈ Finset.univ.erase i, (v i - v j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero.mpr (globalQuantile_grid_ne hAc hc1 hji)
  have hlog' : ((m + 1 : ℕ) : ℝ) * globalLogPotential A c c -
      2 * Real.log (1 - A) ≤ Real.log |∏ j ∈ Finset.univ.erase i, (v i - v j)| := by
    dsimp [t, v]
    exact hglp_le.trans hlog
  calc Real.exp (((m + 1 : ℕ) : ℝ) * globalLogPotential A c c -
        2 * Real.log (1 - A))
      ≤ Real.exp (Real.log |∏ j ∈ Finset.univ.erase i, (v i - v j)|) :=
        Real.exp_le_exp.mpr hlog'
    _ = |∏ j ∈ Finset.univ.erase i, (v i - v j)| :=
        Real.exp_log (abs_pos.mpr hprod_ne)

/-- Eventual linear growth of the natural numbers. -/
lemma eventually_nat_mul_ge {η K : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, K ≤ (m : ℝ) * η := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K / η)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hK : K ≤ (N : ℝ) * η := by
    have h := mul_le_mul_of_nonneg_right hN hη.le
    field_simp [hη.ne'] at h
    linarith
  exact hK.trans (mul_le_mul_of_nonneg_right hmN hη.le)

/-- Shifted exponential upper asymptotics. -/
lemma eventually_exp_shift_upper {a b η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp (((m + 1 : ℕ) : ℝ) * a + b) ≤
        Real.exp ((m : ℝ) * (a + η)) := by
  have hev : ∀ᶠ m : ℕ in atTop, a + b ≤ (m : ℝ) * η :=
    eventually_nat_mul_ge hη
  filter_upwards [hev] with m hm
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith

/-- Shifted exponential lower asymptotics. -/
lemma eventually_exp_shift_lower {a b η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp ((m : ℝ) * (a - η)) ≤
        Real.exp (((m + 1 : ℕ) : ℝ) * a - b) := by
  have hev : ∀ᶠ m : ℕ in atTop, b - a ≤ (m : ℝ) * η :=
    eventually_nat_mul_ge hη
  filter_upwards [hev] with m hm
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith

/-- The two-plate quantile node package at every degree `m`. -/
noncomputable def quantileNodes (A c R : ℝ) (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) (hplate : PlateConstancy A c) (m : ℕ) :
    PolePlateNodes m A c R := by
  by_cases hm0 : m = 0
  · subst m
    exact {
      v := fun i : Fin 0 => Fin.elim0 i
      hv := fun i => Fin.elim0 i
      Psel := fun _ => False
      decPsel := fun _ => inferInstance
      hRight := fun i => Fin.elim0 i
      hLeft := fun i => Fin.elim0 i
      Aprod := 1
      BR := 1
      BL := 1
      hBR := one_pos
      hBL := one_pos
      hA := zero_le_one
      hnum := fun i => Fin.elim0 i
      hdenR := fun i => Fin.elim0 i
      hdenL := fun i => Fin.elim0 i }
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    let t := globalQuantile hAc hc1
    let v : Fin m → ℝ := fun i => t (gridCoord m (i : ℕ))
    refine {
      v := v
      hv := ?_
      Psel := fun i => (-1 : ℝ) ≤ v i
      decPsel := fun i => inferInstance
      hRight := ?_
      hLeft := ?_
      Aprod := Real.exp (((m + 1 : ℕ) : ℝ) * globalLogPotential A c R +
        |(Real.log |R - A|)| + 2 * |(Real.log |R - 1|)|)
      BR := Real.exp (((m + 1 : ℕ) : ℝ) * globalLogPotential A c 1 -
        2 * Real.log (1 - A))
      BL := Real.exp (((m + 1 : ℕ) : ℝ) * globalLogPotential A c c -
        2 * Real.log (1 - A))
      hBR := Real.exp_pos _
      hBL := Real.exp_pos _
      hA := (Real.exp_pos _).le
      hnum := ?_
      hdenR := ?_
      hdenL := ?_ }
    · intro i j hij
      apply gridCoord_injective m
      have hspec := globalQuantileSpec hAc hc1
      have hmod := hspec.modulus (gridCoord_mem m i) (gridCoord m (j : ℕ)) (gridCoord_mem m j)
      have hij' : t (gridCoord m (i : ℕ)) = t (gridCoord m (j : ℕ)) := hij
      dsimp only [t] at hij'
      rw [hij', sub_self, abs_zero, Real.sqrt_zero, mul_zero] at hmod
      have h0 : |gridCoord m (j : ℕ) - gridCoord m (i : ℕ)| = 0 :=
        le_antisymm hmod (abs_nonneg _)
      exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm
    · intro i hi
      have hle1 : v i ≤ 1 := (globalQuantile_mem_Icc hAc hc1 (gridCoord_mem m i)).2
      exact ⟨hi, hle1⟩
    · intro i hi
      have hmem := globalQuantile_mem_support hAc hc1 (gridCoord_mem m i)
      rcases hmem with h | h
      · exact h
      · exact absurd h.1 hi
    · intro i
      exact global_quantile_nodal_R_product_le (A := A) (c := c) (R := R) hAc hc1 hR1 m i
    · intro i hi
      have hi' : (-1 : ℝ) ≤ globalQuantile hAc hc1 (gridCoord m (i : ℕ)) := hi
      exact global_quantile_derivative_lower_exp_right hAc hc1 hmpos i hplate hi'
    · intro i hi
      have hmem := globalQuantile_mem_support hAc hc1 (gridCoord_mem m i)
      have hleft : globalQuantile hAc hc1 (gridCoord m (i : ℕ)) ∈ Set.Icc A c := by
        rcases hmem with h | h
        · exact h
        · exact absurd h.1 hi
      exact global_quantile_derivative_lower_exp_left hAc hc1 hmpos i hplate hleft

lemma quantileNodes_Aprod {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) (hplate : PlateConstancy A c) {m : ℕ} (hm : m ≠ 0) :
    (quantileNodes A c R hAc hc1 hR1 hplate m).Aprod =
      Real.exp (((m + 1 : ℕ) : ℝ) * globalLogPotential A c R +
        |(Real.log |R - A|)| + 2 * |(Real.log |R - 1|)|) := by
  unfold quantileNodes
  rw [dite_eq_right hm]

lemma quantileNodes_BR {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) (hplate : PlateConstancy A c) {m : ℕ} (hm : m ≠ 0) :
    (quantileNodes A c R hAc hc1 hR1 hplate m).BR =
      Real.exp (((m + 1 : ℕ) : ℝ) * globalLogPotential A c 1 -
        2 * Real.log (1 - A)) := by
  unfold quantileNodes
  rw [dite_eq_right hm]

lemma quantileNodes_BL {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) (hplate : PlateConstancy A c) {m : ℕ} (hm : m ≠ 0) :
    (quantileNodes A c R hAc hc1 hR1 hplate m).BL =
      Real.exp (((m + 1 : ℕ) : ℝ) * globalLogPotential A c c -
        2 * Real.log (1 - A)) := by
  unfold quantileNodes
  rw [dite_eq_right hm]

/-- The `PotentialNodeModel` packaged from the equal-mass quantile nodes under
plate constancy of the genuine logarithmic potential. -/
noncomputable def quantilePotentialNodeModel {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) (hplate : PlateConstancy A c) :
    PotentialNodeModel A c R where
  U := globalLogPotential A c
  potential := potentialSpec_globalLogPotential hAc hc1 hR1 hplate
  nodes := quantileNodes A c R hAc hc1 hR1 hplate
  hnum := by
    intro η hη
    filter_upwards [eventually_ne_atTop (0 : ℕ),
      eventually_exp_shift_upper (a := globalLogPotential A c R)
        (b := |(Real.log |R - A|)| + 2 * |(Real.log |R - 1|)|) hη] with m hm hm2
    rw [quantileNodes_Aprod hAc hc1 hR1 hplate hm]
    simpa only [add_assoc] using hm2
  hdenR := by
    intro η hη
    filter_upwards [eventually_ne_atTop (0 : ℕ),
      eventually_exp_shift_lower (a := globalLogPotential A c 1)
        (b := 2 * Real.log (1 - A)) hη] with m hm hm2
    rw [quantileNodes_BR hAc hc1 hR1 hplate hm]
    exact hm2
  hdenL := by
    intro η hη
    filter_upwards [eventually_ne_atTop (0 : ℕ),
      eventually_exp_shift_lower (a := globalLogPotential A c c)
        (b := 2 * Real.log (1 - A)) hη] with m hm hm2
    rw [quantileNodes_BL hAc hc1 hR1 hplate hm]
    exact hm2

/-- Conditional literal model-pole lower bound: if the genuine logarithmic
potential is constant on both plates, then every high-degree polynomial
approximation of `1/(R-x)` on `[-1,1]` is either wrong by `exp(-m(Jint+δ))`
on `[-1,1]` or exceeds `exp(m(Iint-Jint-δ))` on the left plate. -/
theorem eventual_modelPole_lower_bound_quantile {A c R δ : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R)
    (hplate : PlateConstancy A c)
    (hδ : 0 < δ) (hδI : δ < Iint A c - Jint A R c) :
    ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m R A c P ε M →
        Real.exp (-(m : ℝ) * (Jint A R c + δ)) < ε ∨
          Real.exp ((m : ℝ) * ((Iint A c - Jint A R c) - δ)) < M :=
  eventual_modelPole_lower_bound_of_potentialNodeModel
    (quantilePotentialNodeModel hAc hc1 hR1 hplate) hδ hδI

#print axioms CD005Nodal.global_quantile_log_derivative_lower
#print axioms CD005Nodal.global_quantile_nodal_R_product_le
#print axioms CD005Nodal.quantilePotentialNodeModel
#print axioms CD005Nodal.eventual_modelPole_lower_bound_quantile

end CD005Nodal
