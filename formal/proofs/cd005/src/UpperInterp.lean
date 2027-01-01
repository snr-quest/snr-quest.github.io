import UpperGap
import Probe10
import CoeffRep
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology BigOperators

namespace CD005Upper

open CD005Condenser CD005Envelope

/-! ### Positivity and monotonicity of the logarithmic potential -/

lemma sq_sub_one_pos_of_lt_neg_one {x : ℝ} (hx : x < -1) : 0 < x * x - 1 := by
  have h1 : x - 1 < 0 := by linarith
  have h2 : x + 1 < 0 := by linarith
  have hp : 0 < (x - 1) * (x + 1) := mul_pos_of_neg_of_neg h1 h2
  have heq : (x - 1) * (x + 1) = x * x - 1 := by ring
  linarith [heq ▸ hp]

lemma sq_sub_one_pos_of_gt_one {x : ℝ} (hx : 1 < x) : 0 < x * x - 1 := by
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < x + 1 := by linarith
  have hp : 0 < (x - 1) * (x + 1) := mul_pos h1 h2
  have heq : (x - 1) * (x + 1) = x * x - 1 := by ring
  linarith [heq ▸ hp]

lemma sq_Q_pos_gap {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Ioo c (-1)) : 0 < Q A c x := by
  have h1 : 0 < x - A := by linarith [hx.1]
  have h2 : 0 < x - c := by linarith [hx.1]
  have h3 : 0 < x * x - 1 := by
    have hx' : x < -1 := hx.2
    have := sq_sub_one_pos_of_lt_neg_one hx'
    exact this
  unfold Q
  exact mul_pos (mul_pos h1 h2) h3

lemma sq_Q_pos_right {A c R x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hx : x ∈ Set.Ioo (1 : ℝ) R) : 0 < Q A c x := by
  have h1 : 0 < x - A := by linarith [hx.1]
  have h2 : 0 < x - c := by linarith [hx.1, hc1]
  have h3 : 0 < x * x - 1 := sq_sub_one_pos_of_gt_one hx.1
  unfold Q
  exact mul_pos (mul_pos h1 h2) h3

lemma glp_strictAntiOn_gap {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    StrictAntiOn (globalLogPotential A c) (Set.Icc c (-1 : ℝ)) := by
  have hU := CD005Nodal.potentialSpec_globalLogPotential_unconditional hAc hc1
    (R := 2) one_lt_two
  refine strictAntiOn_of_deriv_neg (convex_Icc c (-1)) hU.hcont_gap ?_
  intro x hx
  rw [interior_Icc] at hx
  have hder := hU.hderiv_gap x hx
  rw [hder.deriv]
  have hQ := sq_Q_pos_gap hAc hc1 hx
  have hsq : 0 < Real.sqrt (Q A c x) := Real.sqrt_pos_of_pos hQ
  have hxc : 0 < x - c := by linarith [hx.1]
  have hneg : -((x - c) / Real.sqrt (Q A c x)) < 0 := by
    have hpos : 0 < (x - c) / Real.sqrt (Q A c x) := div_pos hxc hsq
    linarith
  exact hneg

lemma glp_strictMonoOn_right {A c R : ℝ} (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    StrictMonoOn (globalLogPotential A c) (Set.Icc (1 : ℝ) R) := by
  have hU := CD005Nodal.potentialSpec_globalLogPotential_unconditional hAc hc1 hR1
  refine strictMonoOn_of_deriv_pos (convex_Icc (1 : ℝ) R) hU.hcont_right ?_
  intro x hx
  rw [interior_Icc] at hx
  have hder := hU.hderiv_right x hx
  rw [hder.deriv]
  have hQ := sq_Q_pos_right hAc hc1 (R := R) hx
  have hsq : 0 < Real.sqrt (Q A c x) := Real.sqrt_pos_of_pos hQ
  have hxc : 0 < x - c := by linarith [hx.1, hc1]
  exact div_pos hxc hsq

lemma Iint_pos {A c : ℝ} (hAc : A < c) (hc1 : c < -1) : 0 < Iint A c := by
  have hU := CD005Nodal.potentialSpec_globalLogPotential_unconditional hAc hc1
    (R := 2) one_lt_two
  have hI := potential_plate_left_sub_plate_right hU
  have hstrict := glp_strictAntiOn_gap hAc hc1
  have hlt : globalLogPotential A c (-1) < globalLogPotential A c c :=
    hstrict ⟨le_rfl, hc1.le⟩ ⟨by linarith, le_rfl⟩ hc1
  have h1m := hU.hplate_right (-1) ⟨by norm_num, by norm_num⟩
  linarith

lemma Jint_pos {A R c : ℝ} (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) : 0 < Jint A R c := by
  have hU := CD005Nodal.potentialSpec_globalLogPotential_unconditional hAc hc1 hR1
  have hJ := potential_R_sub_plate_right hU
  have hstrict := glp_strictMonoOn_right hAc hc1 hR1
  have hlt : globalLogPotential A c 1 < globalLogPotential A c R :=
    hstrict ⟨le_rfl, hR1.le⟩ ⟨hR1.le, le_rfl⟩ hR1
  linarith

end CD005Upper

namespace CD005Upper

open CD005Condenser CD005Envelope

lemma glp_sub_R_one {A c R : ℝ} (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    globalLogPotential A c R - globalLogPotential A c 1 = Jint A R c := by
  have hU := CD005Nodal.potentialSpec_globalLogPotential_unconditional hAc hc1 hR1
  exact potential_R_sub_plate_right hU

lemma glp_sub_c_one {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    globalLogPotential A c c - globalLogPotential A c 1 = Iint A c := by
  have hU := CD005Nodal.potentialSpec_globalLogPotential_unconditional hAc hc1
    (R := 2) one_lt_two
  have hI := potential_plate_left_sub_plate_right hU
  have h1m := hU.hplate_right (-1) ⟨by norm_num, by norm_num⟩
  linarith

lemma glp_le_left_on_AR {A c R : ℝ} (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R)
    (hIJ : Jint A R c ≤ Iint A c) :
    ∀ z ∈ Set.Icc A R, globalLogPotential A c z ≤ globalLogPotential A c c := by
  intro z hz
  have hU := CD005Nodal.potentialSpec_globalLogPotential_unconditional hAc hc1 hR1
  have hIpos := Iint_pos hAc hc1
  have hIc := glp_sub_c_one hAc hc1
  have hJR := glp_sub_R_one hAc hc1 hR1
  have hzA : A ≤ z := hz.1
  have hzR : z ≤ R := hz.2
  by_cases hzc : z ≤ c
  · have := hU.hplate_left z ⟨hzA, hzc⟩
    exact le_of_eq this
  · have hcz : c < z := lt_of_not_ge hzc
    by_cases hzm1 : z ≤ -1
    · exact globalLogPotential_le_left_of_gap hAc hc1 ⟨hcz.le, hzm1⟩
    · have hneg1 : -1 < z := lt_of_not_ge hzm1
      by_cases hz1 : z ≤ 1
      · have := hU.hplate_right z ⟨hneg1.le, hz1⟩
        rw [this]
        linarith
      · have h1z : 1 < z := lt_of_not_ge hz1
        have hmono := (glp_strictMonoOn_right hAc hc1 hR1).monotoneOn
        have hzR' : globalLogPotential A c z ≤ globalLogPotential A c R :=
          hmono ⟨h1z.le, hzR⟩ ⟨hR1.le, le_rfl⟩ hzR
        have hRc : globalLogPotential A c R ≤ globalLogPotential A c c := by
          linarith
        exact hzR'.trans hRc

end CD005Upper

namespace CD005Upper

open CD005Condenser CD005Envelope

lemma globalQuantile_left_surj {A c z : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hz : z ∈ Set.Icc A c) :
    globalQuantile hAc hc1 (globalLeftCdf A c z) = z := by
  have hinv := (globalLeftCdfBranch hAc hc1).inverse_apply hz
  have hmem := (globalLeftCdfBranch hAc hc1).apply_mem hz
  rw [globalLeftCdf_apply_left, globalLeftCdf_apply_right] at hmem
  rw [globalQuantile_of_le hAc hc1 hmem.2]
  exact hinv

/-- Nodal lower bound at the exterior point `R`. -/
lemma nodal_R_lower {A c R : ℝ} (hAc : A < c) (hc1 : c < -1) (hM : condenserMass A c = 1)
    (hR1 : 1 < R) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c R - η)) ≤
        |(Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R| := by
  intro η hη
  have hDtop : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hinv : Tendsto (fun n : ℕ => (abs (Real.log (abs (R - A))) + abs (Real.log (abs (R - 1)))) /
      ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDtop
  have hev := hinv.eventually (Iio_mem_nhds hη)
  filter_upwards [hev] with n hn
  have h := global_nodal_abs_bounds_below_potential_of_mass_one hAc hc1 hM hR1 n
  have hlow := h.1
  refine le_trans ?_ hlow
  apply Real.exp_le_exp.mpr
  have hDpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  have h1 : (abs (Real.log (abs (R - A))) + abs (Real.log (abs (R - 1)))) / ((n : ℝ) + 1) < η := by
    simpa [hcast] using hn
  have hmul : (abs (Real.log (abs (R - A))) + abs (Real.log (abs (R - 1)))) < η * ((n : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1)] at h1
    linarith
  rw [hcast]
  nlinarith [hmul]

/-- Monotonicity of the monic nodal product once all nodes lie to the left. -/
lemma nodal_abs_le_of_nodes_le {n : ℕ} {v : ℕ → ℝ} {z z' : ℝ}
    (hnodes : ∀ k ∈ Finset.range n, v k ≤ z) (hzz : z ≤ z') :
    |(Lagrange.nodal (Finset.range n) v).eval z| ≤
      |(Lagrange.nodal (Finset.range n) v).eval z'| := by
  rw [nodal_eval_eq_prod, nodal_eval_eq_prod, Finset.abs_prod, Finset.abs_prod]
  apply prod_le_prod_nonneg (fun k hk => abs_nonneg _)
  intro k hk
  have h1 : 0 ≤ z - v k := by linarith [hnodes k hk]
  have h2 : 0 ≤ z' - v k := by linarith [hnodes k hk, hzz]
  rw [abs_of_nonneg h1, abs_of_nonneg h2]
  linarith

/-- Uniform upper nodal bound on the right exterior interval `[1,R]`. -/
lemma nodal_exterior_upper {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) (hR1 : 1 < R) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Icc (1 : ℝ) R,
      |(Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
        ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c R + η)) := by
  intro η hη
  have hmono := (glp_strictMonoOn_right hAc hc1 hR1).monotoneOn
  set δ : ℝ := (R - 1) / 2 with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; linarith
  have hδlt : δ < R - 1 := by rw [hδdef]; linarith
  set z0 : ℝ := 1 + δ with hz0def
  have hz0gt : 1 < z0 := by rw [hz0def]; linarith
  have hz0le : z0 ≤ R := by rw [hz0def, hδdef]; linarith
  set E0 : ℝ := abs (Real.log (abs (z0 - A))) + abs (Real.log (abs (z0 - 1))) with hE0def
  set E1 : ℝ := abs (Real.log (abs (R - A))) + abs (Real.log (abs δ))
    + abs (Real.log (abs (R - 1))) + 1 with hE1def
  have hlarge : ∀ᶠ n : ℕ in atTop, max E0 E1 ≤ ((n + 1 : ℕ) : ℝ) * η := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max E0 E1 / η)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : max E0 E1 / η < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hη] at h1
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith
  filter_upwards [hlarge] with n hn
  intro z hz
  have hDpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hz1 : 1 ≤ z := hz.1
  have hzR : z ≤ R := hz.2
  have hnodes1 : ∀ k ∈ Finset.range n,
      globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
    intro k hk
    have hu0 : 0 ≤ ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    have hu1 : ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))]
      exact_mod_cast (show k + 1 ≤ n + 1 by have := Finset.mem_range.mp hk; omega)
    exact globalQuantile_le_one hAc hc1 hu0 hu1
  have hglp0 : globalLogPotential A c z0 ≤ globalLogPotential A c R :=
    hmono ⟨hz0gt.le, hz0le⟩ ⟨hR1.le, le_rfl⟩ hz0le
  by_cases hzz0 : z ≤ z0
  · -- left part: monotonicity of the product
    have hprod := nodal_abs_le_of_nodes_le (n := n)
      (v := fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
      (fun k hk => (hnodes1 k hk).trans hz1) hzz0
    have hex := global_nodal_abs_bounds_below_potential_of_mass_one hAc hc1 hM hz0gt n
    have hub := hex.2
    refine hprod.trans (hub.trans ?_)
    apply Real.exp_le_exp.mpr
    have hE : E0 ≤ ((n + 1 : ℕ) : ℝ) * η :=
      (le_max_left E0 E1).trans hn
    have hmul := mul_le_mul_of_nonneg_left hglp0 hDpos.le
    have hsimp : ((n + 1 : ℕ) : ℝ) * (globalLogPotential A c z0 +
        E0 / ((n + 1 : ℕ) : ℝ)) =
        ((n + 1 : ℕ) : ℝ) * globalLogPotential A c z0 + E0 := by
      field_simp [hDpos.ne']
    rw [hsimp]
    linarith
  · -- right part: apply the exterior bound at z
    have hz0z : z0 < z := lt_of_not_ge hzz0
    have h1z : 1 < z := lt_of_lt_of_le hz0gt hz0z.le
    have hex := global_nodal_abs_bounds_below_potential_of_mass_one hAc hc1 hM h1z n
    have hub := hex.2
    refine hub.trans ?_
    apply Real.exp_le_exp.mpr
    have hglpz : globalLogPotential A c z ≤ globalLogPotential A c R :=
      hmono ⟨h1z.le, hzR⟩ ⟨hR1.le, le_rfl⟩ hzR
    have hEz : abs (Real.log (abs (z - A))) + abs (Real.log (abs (z - 1))) ≤ E1 := by
      have hzA_lo : 1 ≤ z - A := by linarith [hAc, hc1, hz1]
      have hzA_hi : z - A ≤ R - A := by linarith
      have hRA_lo : 1 ≤ R - A := by linarith [hAc, hc1, hR1]
      have hlogA : abs (Real.log (abs (z - A))) ≤ abs (Real.log (abs (R - A))) := by
        have h1 := Real.log_le_log (by linarith : 0 < z - A) hzA_hi
        have h2 : 0 ≤ Real.log (z - A) := Real.log_nonneg hzA_lo
        have h3 : 0 ≤ Real.log (R - A) := Real.log_nonneg hRA_lo
        rw [Real.log_abs, Real.log_abs, abs_of_nonneg h2, abs_of_nonneg h3]
        exact h1
      have hlogR : abs (Real.log (abs (z - 1))) ≤
          abs (Real.log (abs δ)) + abs (Real.log (abs (R - 1))) := by
        have hzlo : δ ≤ z - 1 := by rw [hz0def, hδdef] at hz0z; linarith
        have hzhi : z - 1 ≤ R - 1 := by linarith
        have h1 : Real.log δ ≤ Real.log (z - 1) :=
          Real.log_le_log hδpos hzlo
        have h2 : Real.log (z - 1) ≤ Real.log (R - 1) :=
          Real.log_le_log (by linarith) hzhi
        rw [Real.log_abs, Real.log_abs, Real.log_abs]
        rw [abs_le]
        constructor
        · have hA := neg_abs_le (Real.log δ)
          have hB : 0 ≤ abs (Real.log (R - 1)) := abs_nonneg _
          linarith
        · have hA := le_abs_self (Real.log (R - 1))
          have hB : 0 ≤ abs (Real.log δ) := abs_nonneg _
          linarith
      have hE1nonneg : 0 ≤ E1 := by rw [hE1def]; positivity
      linarith [hlogA, hlogR, hE1nonneg]
    have hE : E1 ≤ ((n + 1 : ℕ) : ℝ) * η :=
      (le_max_right E0 E1).trans hn
    have hmul := mul_le_mul_of_nonneg_left hglpz hDpos.le
    have hsimp : ((n + 1 : ℕ) : ℝ) *
        (globalLogPotential A c z +
          (abs (Real.log (abs (z - A))) + abs (Real.log (abs (z - 1)))) /
            ((n + 1 : ℕ) : ℝ)) =
        ((n + 1 : ℕ) : ℝ) * globalLogPotential A c z +
          (abs (Real.log (abs (z - A))) + abs (Real.log (abs (z - 1)))) := by
      field_simp [hDpos.ne']
    rw [hsimp]
    have hEmul : ((n + 1 : ℕ) : ℝ) *
        (abs (Real.log (abs (z - A))) + abs (Real.log (abs (z - 1)))) ≤
        ((n + 1 : ℕ) : ℝ) * E1 := mul_le_mul_of_nonneg_left hEz hDpos.le
    linarith

end CD005Upper

namespace CD005Upper

open CD005Condenser CD005Envelope

lemma eventually_holder_discrepancy_lt (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      (4 * L + 2 * Real.log ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) < η := by
  have hDtop : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hlog := tendsto_log_add_one_div.const_mul (2 : ℝ)
  have hinv : Tendsto (fun n : ℕ => (4 * L) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDtop
  have hsum := hlog.add hinv
  have heq : (fun n : ℕ => (4 * L + 2 * Real.log ((n + 1 : ℕ) : ℝ)) /
        ((n + 1 : ℕ) : ℝ)) =
      (fun n : ℕ => 2 * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) +
        (4 * L) / ((n + 1 : ℕ) : ℝ)) := by
    funext n
    push_cast
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ => (4 * L + 2 * Real.log ((n + 1 : ℕ) : ℝ)) /
        ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    rw [heq]; simpa using hsum
  exact hlim.eventually (Iio_mem_nhds hη)

lemma glp_one_le_c {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    globalLogPotential A c 1 ≤ globalLogPotential A c c := by
  have hI := Iint_pos hAc hc1
  have hIc := glp_sub_c_one hAc hc1
  linarith

/-- Nodal bound on the left plate `[A,c]`. -/
lemma nodal_left_plate_bound {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Icc A c,
      |(Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
        ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c + η)) := by
  intro η hη
  have hU := CD005Nodal.potentialSpec_globalLogPotential_unconditional hAc hc1
    (R := 2) one_lt_two
  have hev := eventually_holder_discrepancy_lt (globalHolderConstant A c) hη
  filter_upwards [hev] with n hn
  intro z hz
  have htu : globalQuantile hAc hc1 (globalLeftCdf A c z) = z :=
    globalQuantile_left_surj hAc hc1 hz
  have hmem := (globalLeftCdfBranch hAc hc1).apply_mem hz
  rw [globalLeftCdf_apply_left, globalLeftCdf_apply_right] at hmem
  have hu_mem : globalLeftCdf A c z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hmem.1, hmem.2.trans (leftFraction_le_one hAc hc1)⟩
  have h := global_nodal_bound_of_mass_one hAc hc1 hM hu_mem n
  have hglp : globalLogPotential A c (globalQuantile hAc hc1 (globalLeftCdf A c z)) =
      globalLogPotential A c c := by
    rw [htu]
    exact hU.hplate_left z hz
  simp only at h
  rw [hglp, htu] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hDpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmul := mul_lt_mul_of_pos_left hn hDpos
  have heq : ((n + 1 : ℕ) : ℝ) *
      ((4 * globalHolderConstant A c + 2 * Real.log ((n + 1 : ℕ) : ℝ)) /
        ((n + 1 : ℕ) : ℝ)) =
      4 * globalHolderConstant A c + 2 * Real.log ((n + 1 : ℕ) : ℝ) := by
    field_simp [hDpos.ne']
  rw [heq] at hmul
  nlinarith [hmul]

/-- Uniform nodal sup bound on `[A,R]`, under `Jint ≤ Iint`. -/
lemma nodal_sup_bound {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hM : condenserMass A c = 1) (hR1 : 1 < R) (hIJ : Jint A R c ≤ Iint A c) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Icc A R,
      |(Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z|
        ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c + η)) := by
  intro η hη
  have h4 : 0 < η / 4 := by linarith
  have hleft := nodal_left_plate_bound hAc hc1 hM (η / 4) h4
  have hgap := gap_nodal_bound hAc hc1 hM (η / 4) h4
  have hband := band_nodal_bound hAc hc1 hM (η / 4) h4
  have hext := nodal_exterior_upper hAc hc1 hM hR1 (η / 4) h4
  have h1c := glp_one_le_c hAc hc1
  have hIc := glp_sub_c_one hAc hc1
  have hJR := glp_sub_R_one hAc hc1 hR1
  have hRc : globalLogPotential A c R ≤ globalLogPotential A c c := by linarith
  filter_upwards [hleft, hgap, hband, hext] with n hl hg hb he
  intro z hz
  have hDpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hzA : A ≤ z := hz.1
  have hzR : z ≤ R := hz.2
  have hbound_eta : ∀ g : ℝ, g ≤ globalLogPotential A c c →
      ((n + 1 : ℕ) : ℝ) * (g + η / 4) ≤
        ((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c + η) := by
    intro g hg
    have h1 : ((n + 1 : ℕ) : ℝ) * (g + η / 4) ≤
        ((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c + η / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hDpos.le
    have h2 : ((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c + η / 4) ≤
        ((n + 1 : ℕ) : ℝ) * (globalLogPotential A c c + η) :=
      mul_le_mul_of_nonneg_left (by linarith) hDpos.le
    exact h1.trans h2
  by_cases hzc : z ≤ c
  · have := hl z ⟨hzA, hzc⟩
    refine this.trans (Real.exp_le_exp.mpr (hbound_eta _ (le_refl _)))
  · have hcz : c < z := lt_of_not_ge hzc
    by_cases hzm1 : z ≤ -1
    · have := hg z ⟨hcz.le, hzm1⟩
      refine this.trans (Real.exp_le_exp.mpr (hbound_eta _ (le_refl _)))
    · have hneg1 : -1 < z := lt_of_not_ge hzm1
      by_cases hz1 : z ≤ 1
      · have := hb z ⟨hneg1.le, hz1⟩
        refine this.trans (Real.exp_le_exp.mpr (hbound_eta _ h1c))
      · have h1z : 1 < z := lt_of_not_ge hz1
        have := he z ⟨h1z.le, hzR⟩
        refine this.trans (Real.exp_le_exp.mpr (hbound_eta _ hRc))

end CD005Upper

namespace CD005Upper

open CD005Condenser CD005Envelope

lemma globalQuantile_injOn {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    Set.InjOn (globalQuantile hAc hc1) (Set.Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  have h := congrArg (globalCdf A c) huv
  rwa [globalCdf_globalQuantile hAc hc1 hu, globalCdf_globalQuantile hAc hc1 hv] at h

noncomputable def poleInterp (A c : ℝ) (hAc : A < c) (hc1 : c < -1)
    (R : ℝ) (n : ℕ) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.range n)
    (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
    (fun k => (R - globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))⁻¹)

lemma poleInterp_natDegree_le {A c R : ℝ} (hAc : A < c) (hc1 : c < -1) (n : ℕ) :
    (poleInterp A c hAc hc1 R n).natDegree ≤ n := by
  have hvs : Set.InjOn
      (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
      (Finset.range n) := by
    intro i hi j hj hij
    have hui : (((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))]
        exact_mod_cast (show i + 1 ≤ n + 1 by have := Finset.mem_range.mp hi; omega)
    have huj : (((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))]
        exact_mod_cast (show j + 1 ≤ n + 1 by have := Finset.mem_range.mp hj; omega)
    have hcast : (((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        (((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      globalQuantile_injOn hAc hc1 hui huj hij
    have hnatR : ((i + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by
      have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have := congrArg (fun x : ℝ => x * ((n + 1 : ℕ) : ℝ)) hcast
      field_simp [hden.ne'] at this
      exact this
    have hnat : i + 1 = j + 1 := by exact_mod_cast hnatR
    omega
  by_cases hp : poleInterp A c hAc hc1 R n = 0
  · rw [hp]; simp
  · have hdeg := Lagrange.degree_interpolate_lt (s := Finset.range n)
      (v := fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
      (r := fun k => (R - globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))⁻¹)
      hvs
    rw [Finset.card_range] at hdeg
    have hlt : (poleInterp A c hAc hc1 R n).natDegree < n :=
      (Polynomial.natDegree_lt_iff_degree_lt hp).mpr hdeg
    omega

lemma nodal_natDegree {n : ℕ} (v : ℕ → ℝ) :
    (Lagrange.nodal (Finset.range n) v).natDegree = n := by
  rw [Lagrange.natDegree_nodal, Finset.card_range]

/-- Exact interpolation identity: `(R - X) * poleInterp = 1 - N / N(R)`. -/
lemma poleInterp_mul_eq {A c R : ℝ} (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) (n : ℕ) :
    (Polynomial.C R - Polynomial.X) * poleInterp A c hAc hc1 R n =
      (1 : Polynomial ℝ) - Polynomial.C
        (1 / (Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R) *
        Lagrange.nodal (Finset.range n)
          (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  set v : ℕ → ℝ := fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) with hvdef
  set N : Polynomial ℝ := Lagrange.nodal (Finset.range n) v with hNdef
  set I : Polynomial ℝ := poleInterp A c hAc hc1 R n with hIdef
  set H : Polynomial ℝ := (Polynomial.C R - Polynomial.X) * I -
    ((1 : Polynomial ℝ) - Polynomial.C (1 / N.eval R) * N) with hHdef
  have hvs : Set.InjOn v (Finset.range n) := by
    intro i hi j hj hij
    have hui : (((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))]
        exact_mod_cast (show i + 1 ≤ n + 1 by have := Finset.mem_range.mp hi; omega)
    have huj : (((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))]
        exact_mod_cast (show j + 1 ≤ n + 1 by have := Finset.mem_range.mp hj; omega)
    have hcast : (((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        (((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      globalQuantile_injOn hAc hc1 hui huj hij
    have hnatR : ((i + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by
      have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have := congrArg (fun x : ℝ => x * ((n + 1 : ℕ) : ℝ)) hcast
      field_simp [hden.ne'] at this
      exact this
    have hnat : i + 1 = j + 1 := by exact_mod_cast hnatR
    omega
  have hNdeg : N.natDegree ≤ n := (nodal_natDegree v).le
  -- the identity for n = 0
  by_cases hn0 : n = 0
  · subst hn0
    simp [hHdef, hNdef, hIdef, hvdef, poleInterp, Lagrange.interpolate_empty,
      Lagrange.nodal_empty]
  · have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hIdeg : I.natDegree ≤ n - 1 := by
      by_cases hpI : I = 0
      · rw [hpI, Polynomial.natDegree_zero]; omega
      · have hdeg := Lagrange.degree_interpolate_lt (s := Finset.range n) (v := v)
          (r := fun k => (R - v k)⁻¹) hvs
        rw [Finset.card_range] at hdeg
        have hlt : I.natDegree < n := by
          rw [hIdef]
          exact (Polynomial.natDegree_lt_iff_degree_lt hpI).mpr hdeg
        omega
    have hHdeg : H.natDegree ≤ n := by
      rw [hHdef]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have hlin : (Polynomial.C R - Polynomial.X).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          rw [max_le_iff]
          constructor
          · rw [Polynomial.natDegree_C]; exact zero_le_one
          · rw [Polynomial.natDegree_X]
        have hsum : (Polynomial.C R - Polynomial.X).natDegree + I.natDegree ≤ 1 + (n - 1) :=
          Nat.add_le_add hlin hIdeg
        omega
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact (Polynomial.natDegree_C_mul_le _ _).trans hNdeg
    -- enumerate the n+1 evaluation points: nodes plus R
    let f : Fin (n + 1) → ℝ := fun i => if h : i.val < n then v i.val else R
    have hvi_le : ∀ i : ℕ, i < n → v i ≤ 1 := by
      intro i hi
      have hu0 : 0 ≤ ((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
      have hu1 : ((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))]
        exact_mod_cast (show i + 1 ≤ n + 1 by omega)
      exact globalQuantile_le_one hAc hc1 hu0 hu1
    have hfinj : Function.Injective f := by
      intro i j hij
      by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · have hij' : v i.val = v j.val := by simpa [f, hi, hj] using hij
        have hiv := hvs (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hij'
        exact Fin.ext hiv
      · have hij' : v i.val = R := by simpa [f, hi, hj] using hij
        have hle : v i.val ≤ 1 := hvi_le i.val hi
        linarith [hR1, hij', hle]
      · have hij' : R = v j.val := by simpa [f, hi, hj] using hij
        have hle : v j.val ≤ 1 := hvi_le j.val hj
        linarith [hR1, hij', hle]
      · exact Fin.ext (by omega)
    have hNRpos : 0 < N.eval R := by
      rw [hNdef, Lagrange.eval_nodal]
      apply Finset.prod_pos
      intro j hj
      have hu0 : 0 ≤ ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
      have hu1 : ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))]
        exact_mod_cast (show j + 1 ≤ n + 1 by have := Finset.mem_range.mp hj; omega)
      have hle : v j ≤ 1 := globalQuantile_le_one hAc hc1 hu0 hu1
      linarith
    have heval : ∀ i : Fin (n + 1), H.eval (f i) = 0 := by
      intro i
      by_cases hi : i.val < n
      · have hmem : i.val ∈ Finset.range n := Finset.mem_range.mpr hi
        simp only [f, hi, dif_pos]
        have hIval : I.eval (v i.val) = (R - v i.val)⁻¹ := by
          rw [hIdef]
          exact Lagrange.eval_interpolate_at_node
            (r := fun k => (R - v k)⁻¹) hvs hmem
        have hNval : N.eval (v i.val) = 0 := by
          rw [hNdef]
          exact Lagrange.eval_nodal_at_node hmem
        have hRne : R - v i.val ≠ 0 := by linarith [hvi_le i.val hi, hR1]
        rw [hHdef]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_X, hIval, hNval]
        field_simp [hRne]
        ring
      · have hif : f i = R := by simp [f, hi]
        rw [hif, hHdef]
        have h1 : (Polynomial.C R - Polynomial.X).eval R = 0 := by simp
        have h2 : (Polynomial.C (1 / N.eval R)).eval R * N.eval R = 1 := by
          simp only [Polynomial.eval_C]
          field_simp [hNRpos.ne']
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
          h1, h2]
        ring
    have hHzer : H = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero H hfinj heval
      simpa using Nat.lt_succ_of_le hHdeg
    simpa [hHdef] using sub_eq_zero.mp hHzer

end CD005Upper

namespace CD005Upper

open CD005Condenser CD005Envelope

lemma nodal_eval_R_pos {A c R : ℝ} (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) (n : ℕ) :
    0 < (Lagrange.nodal (Finset.range n)
      (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R := by
  rw [Lagrange.eval_nodal]
  apply Finset.prod_pos
  intro j hj
  have hu0 : 0 ≤ ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
  have hu1 : ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))]
    exact_mod_cast (show j + 1 ≤ n + 1 by have := Finset.mem_range.mp hj; omega)
  have hle : globalQuantile hAc hc1 (((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ 1 :=
    globalQuantile_le_one hAc hc1 hu0 hu1
  linarith

lemma poleInterp_eval_ne {A c R z : ℝ} (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R)
    (n : ℕ) (hz : z ≠ R) :
    (poleInterp A c hAc hc1 R n).eval z =
      (1 - (Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval z /
        (Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R) /
      (R - z) := by
  set v : ℕ → ℝ := fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) with hvdef
  set N : Polynomial ℝ := Lagrange.nodal (Finset.range n) v with hNdef
  have hNRpos : 0 < N.eval R := by
    rw [hNdef]; exact nodal_eval_R_pos hAc hc1 hR1 n
  have hNRne : N.eval R ≠ 0 := hNRpos.ne'
  have hRz : R - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h := congrArg (fun P : Polynomial ℝ => P.eval z)
    (poleInterp_mul_eq hAc hc1 hR1 n)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X] at h
  set Ival : ℝ := (poleInterp A c hAc hc1 R n).eval z with hIvaldef
  have h' : (R - z) * Ival = 1 - (1 / N.eval R) * N.eval z := h
  rw [eq_div_iff hRz]
  calc Ival * (R - z) = (R - z) * Ival := by ring
    _ = 1 - (1 / N.eval R) * N.eval z := h'
    _ = 1 - N.eval z / N.eval R := by field_simp [hNRne]

lemma nodal_derivative_eval {n : ℕ} (v : ℕ → ℝ) (z : ℝ) :
    (Lagrange.nodal (Finset.range n) v).derivative.eval z =
      ∑ i ∈ Finset.range n, (Lagrange.nodal ((Finset.range n).erase i) v).eval z := by
  rw [Lagrange.derivative_nodal]
  simp [Polynomial.eval_finsetSum]

lemma nodal_derivative_ratio_bound {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) (hR2 : 2 ≤ R) (n : ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (R - 1) R) :
    |(Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).derivative.eval z /
      (Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R|
      ≤ (n : ℝ) / (R - 1) := by
  set v : ℕ → ℝ := fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) with hvdef
  set N : Polynomial ℝ := Lagrange.nodal (Finset.range n) v with hNdef
  have hNRpos : 0 < N.eval R := by rw [hNdef]; exact nodal_eval_R_pos hAc hc1 hR1 n
  have hnodes : ∀ j ∈ Finset.range n, v j ≤ 1 := by
    intro j hj
    have hu0 : 0 ≤ ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    have hu1 : ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ))]
      exact_mod_cast (show j + 1 ≤ n + 1 by have := Finset.mem_range.mp hj; omega)
    exact globalQuantile_le_one hAc hc1 hu0 hu1
  have hR1pos : 0 < R - 1 := by linarith
  have hz1 : 1 ≤ z := by linarith [hz.1, hR2]
  have hzle : z ≤ R := hz.2
  rw [nodal_derivative_eval (n := n) v z]
  have hsum_le : |∑ i ∈ Finset.range n,
      (Lagrange.nodal ((Finset.range n).erase i) v).eval z| ≤
      (n : ℝ) * (N.eval R / (R - 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range n,
        |(Lagrange.nodal ((Finset.range n).erase i) v).eval z| ≤ N.eval R / (R - 1) := by
      intro i hi
      have hRvi : 0 < R - v i := by linarith [hnodes i hi, hR1]
      have hRvi_ge : R - 1 ≤ R - v i := by linarith [hnodes i hi]
      have hNerase_pos : 0 < (Lagrange.nodal ((Finset.range n).erase i) v).eval R := by
        rw [Lagrange.eval_nodal]
        apply Finset.prod_pos
        intro j hj
        have hj' := Finset.mem_of_mem_erase hj
        linarith [hnodes j hj', hR1]
      have hprod_erase : N.eval R = (R - v i) *
          (Lagrange.nodal ((Finset.range n).erase i) v).eval R := by
        rw [hNdef, Lagrange.eval_nodal, Lagrange.eval_nodal]
        exact (Finset.mul_prod_erase (Finset.range n) (fun j => R - v j) hi).symm
      have hz_eval_in : 0 ≤ (Lagrange.nodal ((Finset.range n).erase i) v).eval z := by
        rw [Lagrange.eval_nodal]
        apply Finset.prod_nonneg
        intro j hj
        have hj' := Finset.mem_of_mem_erase hj
        linarith [hnodes j hj', hz1]
      have hz_eval : (Lagrange.nodal ((Finset.range n).erase i) v).eval z =
          ∏ j ∈ (Finset.range n).erase i, (z - v j) := by
        rw [Lagrange.eval_nodal]
      have hR_eval : (Lagrange.nodal ((Finset.range n).erase i) v).eval R =
          ∏ j ∈ (Finset.range n).erase i, (R - v j) := by
        rw [Lagrange.eval_nodal]
      have hprod_le : (Lagrange.nodal ((Finset.range n).erase i) v).eval z ≤
          (Lagrange.nodal ((Finset.range n).erase i) v).eval R := by
        rw [hz_eval, hR_eval]
        apply prod_le_prod_nonneg
        · intro j hj
          have hj' := Finset.mem_of_mem_erase hj
          linarith [hnodes j hj', hz1]
        · intro j hj
          have hj' := Finset.mem_of_mem_erase hj
          linarith [hnodes j hj', hzle]
      have habs : |(Lagrange.nodal ((Finset.range n).erase i) v).eval z| =
          (Lagrange.nodal ((Finset.range n).erase i) v).eval z := abs_of_nonneg hz_eval_in
      rw [habs]
      have hdiv : (Lagrange.nodal ((Finset.range n).erase i) v).eval R =
          N.eval R / (R - v i) := by
        rw [eq_div_iff hRvi.ne']
        rw [mul_comm, ← hprod_erase]
      rw [hdiv] at hprod_le
      refine hprod_le.trans ?_
      exact div_le_div_of_nonneg_left hNRpos.le hR1pos hRvi_ge
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    simpa using this
  rw [abs_div, abs_of_pos hNRpos]
  calc |∑ i ∈ Finset.range n,
        (Lagrange.nodal ((Finset.range n).erase i) v).eval z| / N.eval R
      ≤ ((n : ℝ) * (N.eval R / (R - 1))) / N.eval R :=
        div_le_div_of_nonneg_right hsum_le hNRpos.le
    _ = (n : ℝ) / (R - 1) := by
        field_simp [hNRpos.ne', hR1pos.ne']

end CD005Upper

namespace CD005Upper

open CD005Condenser CD005Envelope

lemma poly_hasDerivAt (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => p.eval z) (p.derivative.eval x) x := by
  set S : Finset ℕ := Finset.range (p.natDegree + 1) with hSdef
  have hfun : (fun z : ℝ => p.eval z) = fun z => ∑ i ∈ S, p.coeff i * z ^ i := by
    funext z
    rw [Polynomial.eval_eq_sum_range]
  have hderpoly : p.derivative =
      ∑ i ∈ S, Polynomial.C (p.coeff i * (i : ℝ)) * Polynomial.X ^ (i - 1) := by
    conv_lhs => rw [show p = ∑ i ∈ S, Polynomial.C (p.coeff i) * Polynomial.X ^ i from
      Polynomial.as_sum_range_C_mul_X_pow p]
    rw [Polynomial.derivative_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Polynomial.derivative_C_mul_X_pow]
  have hder_eval : p.derivative.eval x = ∑ i ∈ S, p.coeff i * ((i : ℝ) * x ^ (i - 1)) := by
    calc p.derivative.eval x
        = Polynomial.eval x (∑ i ∈ S,
            Polynomial.C (p.coeff i * (i : ℝ)) * Polynomial.X ^ (i - 1)) := by
            rw [hderpoly]
      _ = (Polynomial.evalRingHom x) (∑ i ∈ S,
            Polynomial.C (p.coeff i * (i : ℝ)) * Polynomial.X ^ (i - 1)) := rfl
      _ = ∑ i ∈ S, (Polynomial.evalRingHom x)
            (Polynomial.C (p.coeff i * (i : ℝ)) * Polynomial.X ^ (i - 1)) :=
            map_sum (Polynomial.evalRingHom x) (fun i =>
              Polynomial.C (p.coeff i * (i : ℝ)) * Polynomial.X ^ (i - 1)) S
      _ = ∑ i ∈ S, p.coeff i * ((i : ℝ) * x ^ (i - 1)) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C, mul_assoc]
  rw [hfun, hder_eval]
  have hsum := HasDerivAt.sum (u := S)
    (A := fun i (z : ℝ) => p.coeff i * z ^ i)
    (A' := fun i => p.coeff i * ((i : ℝ) * x ^ (i - 1)))
    (fun i hi => by
      have hp := (hasDerivAt_pow i x).const_mul (p.coeff i)
      simpa [mul_assoc] using hp)
  rw [← Finset.sum_fn]
  exact hsum

/-- Value of the model-pole interpolant at `R` is `N'(R)/N(R)`. -/
lemma poleInterp_eval_R {A c R : ℝ} (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) (n : ℕ) :
    (poleInterp A c hAc hc1 R n).eval R =
      (Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).derivative.eval R /
      (Lagrange.nodal (Finset.range n)
        (fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))).eval R := by
  set v : ℕ → ℝ := fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) with hvdef
  set Np : Polynomial ℝ := Lagrange.nodal (Finset.range n) v with hNpdef
  set Ip : Polynomial ℝ := poleInterp A c hAc hc1 R n with hIpdef
  have hNRpos : 0 < Np.eval R := by rw [hNpdef]; exact nodal_eval_R_pos hAc hc1 hR1 n
  have hIder : HasDerivAt (fun z : ℝ => Ip.eval z) (Ip.derivative.eval R) R := poly_hasDerivAt Ip R
  have hlin : HasDerivAt (fun z : ℝ => R - z) (-1) R := by
    simpa using (hasDerivAt_id R).const_sub R
  have hL0 := hlin.mul hIder
  have hL : HasDerivAt (fun z : ℝ => (R - z) * Ip.eval z) (-(Ip.eval R)) R := by
    have heq : (-1) * Ip.eval R + (R - R) * Ip.derivative.eval R = -(Ip.eval R) := by ring
    rwa [heq] at hL0
  have hNder : HasDerivAt (fun z : ℝ => Np.eval z) (Np.derivative.eval R) R := poly_hasDerivAt Np R
  have hR0 : HasDerivAt (fun z : ℝ => Np.eval z / Np.eval R) (Np.derivative.eval R / Np.eval R) R :=
    hNder.div_const (Np.eval R)
  have hR : HasDerivAt (fun z : ℝ => 1 - Np.eval z / Np.eval R)
      (-(Np.derivative.eval R / Np.eval R)) R := by
    have := hR0.const_sub (1 : ℝ)
    simpa using this
  have hfun : (fun z : ℝ => (R - z) * Ip.eval z) =
      (fun z : ℝ => 1 - Np.eval z / Np.eval R) := by
    funext z
    have h := congrArg (fun P : Polynomial ℝ => P.eval z)
      (poleInterp_mul_eq hAc hc1 hR1 n)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X] at h
    have hNRne : Np.eval R ≠ 0 := hNRpos.ne'
    rw [show (R - z) * Ip.eval z = 1 - (1 / Np.eval R) * Np.eval z from h]
    field_simp [hNRne]
  rw [hfun] at hL
  have huniq := hL.unique hR
  have : Ip.eval R = Np.derivative.eval R / Np.eval R := by linarith
  simpa [hIpdef, hNpdef, hvdef] using this

/-- On the terminal interval `[R-1,R]` the model-pole interpolant is bounded by
`n/(R-1)` via the mean-value theorem. -/
lemma poleInterp_tail_bound {A c R : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hR1 : 1 < R) (hR2 : 2 ≤ R) (n : ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (R - 1) R) :
    |(poleInterp A c hAc hc1 R n).eval z| ≤ (n : ℝ) / (R - 1) := by
  set v : ℕ → ℝ := fun k => globalQuantile hAc hc1 (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) with hvdef
  set Np : Polynomial ℝ := Lagrange.nodal (Finset.range n) v with hNpdef
  set Ip : Polynomial ℝ := poleInterp A c hAc hc1 R n with hIpdef
  have hNRpos : 0 < Np.eval R := by rw [hNpdef]; exact nodal_eval_R_pos hAc hc1 hR1 n
  rcases eq_or_lt_of_le hz.2 with hzR | hzR
  · -- z = R
    rw [hzR]
    have h := poleInterp_eval_R hAc hc1 hR1 n
    have h' : Ip.eval R = Np.derivative.eval R / Np.eval R := by
      simpa [hIpdef, hNpdef, hvdef] using h
    rw [h']
    exact nodal_derivative_ratio_bound hAc hc1 hR1 hR2 n ⟨by linarith, le_rfl⟩
  · -- z < R: mean value theorem
    have hzlt : z < R := hzR
    have hNRne : Np.eval R ≠ 0 := hNRpos.ne'
    set φ : ℝ → ℝ := fun w => Np.eval w / Np.eval R with hφdef
    have hcont : ContinuousOn φ (Set.Icc z R) := by
      have hc : Continuous (fun w : ℝ => Np.eval w) := Np.continuous
      exact (hc.continuousOn).div_const _
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo z R) := by
      intro w hw
      have hd : DifferentiableAt ℝ (fun w : ℝ => Np.eval w) w :=
        (poly_hasDerivAt Np w).differentiableAt
      exact (hd.differentiableWithinAt).div_const _
    obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope φ hzlt hcont hdiff
    have hξmem : ξ ∈ Set.Icc (R - 1) R := by
      constructor <;> linarith [hξ.1, hξ.2, hz.1, hzR]
    have hderξ : deriv φ ξ = Np.derivative.eval ξ / Np.eval R := by
      have hNd : HasDerivAt (fun w : ℝ => Np.eval w) (Np.derivative.eval ξ) ξ := poly_hasDerivAt Np ξ
      simpa [hφdef] using (hNd.div_const (Np.eval R)).deriv
    have hId : Ip.eval z = (1 - Np.eval z / Np.eval R) / (R - z) := by
      simpa [hIpdef, hNpdef, hvdef] using poleInterp_eval_ne hAc hc1 hR1 n (ne_of_lt hzlt)
    have hratio : (1 - Np.eval z / Np.eval R) / (R - z) =
        (φ R - φ z) / (R - z) := by
      simp only [hφdef]
      rw [div_self hNRne]
    have hval : Ip.eval z = Np.derivative.eval ξ / Np.eval R := by
      rw [hId, hratio, ← hξeq, hderξ]
    rw [hval]
    exact nodal_derivative_ratio_bound hAc hc1 hR1 hR2 n hξmem

end CD005Upper

namespace CD005Upper

open CD005Condenser CD005Envelope

lemma eventually_const_le_exp_mul {C η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, C ≤ Real.exp (((n + 1 : ℕ) : ℝ) * η) := by
  by_cases hC : C ≤ 0
  · filter_upwards with n
    exact hC.trans (Real.exp_pos _).le
  · push Not at hC
    obtain ⟨N, hN⟩ := exists_nat_gt (C / η)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hlt : C / η < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hη] at hlt
    have hD : C ≤ ((n + 1 : ℕ) : ℝ) * η := by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith
    have h1 : 1 + ((n + 1 : ℕ) : ℝ) * η ≤ Real.exp (((n + 1 : ℕ) : ℝ) * η) := by
      have := Real.add_one_le_exp (((n + 1 : ℕ) : ℝ) * η)
      linarith
    linarith

lemma eventually_linear_le_exp_mul {C η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      C * ((n + 1 : ℕ) : ℝ) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * η) := by
  by_cases hC : C ≤ 0
  · filter_upwards with n
    have hD : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    have : C * ((n + 1 : ℕ) : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hD
    exact this.trans (Real.exp_pos _).le
  · push Not at hC
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / η ^ 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hDgt : 2 * C / η ^ 2 < (n : ℝ) + 1 := by linarith
    set D : ℝ := ((n + 1 : ℕ) : ℝ) with hDdef
    have hDcast : D = (n : ℝ) + 1 := by rw [hDdef]; push_cast; ring
    have hDpos : 0 < D := by rw [hDcast]; positivity
    have hx : 0 ≤ D * η := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hx 3
    have hsum_val : (∑ i ∈ Finset.range 3, (D * η) ^ i / ((i : ℕ).factorial : ℝ)) =
        1 + D * η + (D * η) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum_val] at hsum
    have hsquare : (D * η) ^ 2 / 2 ≤ Real.exp (D * η) := by
      have hnonneg : 0 ≤ 1 + D * η := by positivity
      linarith
    have hbound : C ≤ D * η ^ 2 / 2 := by
      have hDgtD : 2 * C / η ^ 2 < D := by rw [hDcast]; exact hDgt
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < η ^ 2)] at hDgtD
      nlinarith [hDgtD, hC]
    have hmul : C * D ≤ (D * η) ^ 2 / 2 := by
      have hDη : 0 ≤ D := hDpos.le
      calc C * D ≤ (D * η ^ 2 / 2) * D := mul_le_mul_of_nonneg_right hbound hDη
        _ = (D * η) ^ 2 / 2 := by ring
    exact hmul.trans hsquare

end CD005Upper
