import CondenserJump
import PotentialConstruct
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

lemma continuousOn_muDens_of_Q_neg {A c : ℝ} {s : Set ℝ}
    (hs : ∀ x ∈ s, Q A c x < 0) : ContinuousOn (muDens A c) s := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hQ : ContinuousAt (Q A c) x := by
    change ContinuousAt (fun t : ℝ => (t - A) * (t - c) * (t * t - 1)) x
    fun_prop
  apply ContinuousAt.div (continuousAt_id.sub continuousAt_const).abs
  · exact continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hQ.neg)
  · exact mul_ne_zero Real.pi_pos.ne'
      (Real.sqrt_ne_zero'.mpr (neg_pos.mpr (hs x hx)))

lemma muDens_eq_sqrt_left {A c t : ℝ} (hAt : 0 < t - A) (htc : t - c < 0)
    (ht2 : 0 < t * t - 1) :
    muDens A c t = Real.sqrt (c - t) /
      (π * Real.sqrt ((t - A) * (t * t - 1))) := by
  have hct : 0 < c - t := by linarith
  have hsA : 0 < Real.sqrt (t - A) := Real.sqrt_pos.mpr hAt
  have hsc : 0 < Real.sqrt (c - t) := Real.sqrt_pos.mpr hct
  have hs2 : 0 < Real.sqrt (t * t - 1) := Real.sqrt_pos.mpr ht2
  have hsqc : Real.sqrt (c - t) * Real.sqrt (c - t) = c - t :=
    Real.mul_self_sqrt hct.le
  have habs : |t - c| = c - t := by rw [abs_of_neg htc]; ring
  dsimp [muDens, Q]
  rw [habs, show -((t - A) * (t - c) * (t * t - 1)) =
    (t - A) * (c - t) * (t * t - 1) by ring]
  have hL : Real.sqrt ((t - A) * (c - t) * (t * t - 1)) =
      Real.sqrt (t - A) * Real.sqrt (c - t) * Real.sqrt (t * t - 1) := by
    rw [Real.sqrt_mul (mul_nonneg hAt.le hct.le), Real.sqrt_mul hAt.le]
  rw [hL]
  calc
    (c - t) / (π * (Real.sqrt (t - A) * Real.sqrt (c - t) *
        Real.sqrt (t * t - 1))) =
      (Real.sqrt (c - t) * Real.sqrt (c - t)) /
        (π * (Real.sqrt (t - A) * Real.sqrt (c - t) *
          Real.sqrt (t * t - 1))) := by rw [hsqc]
    _ = Real.sqrt (c - t) / (π * Real.sqrt ((t - A) * (t * t - 1))) := by
      rw [Real.sqrt_mul hAt.le]
      field_simp [Real.pi_pos.ne', hsA.ne', hsc.ne', hs2.ne']

lemma muDens_eq_sqrt_right {A c t : ℝ} (hAt : 0 < t - A) (htc : 0 < t - c)
    (ht2 : 1 - t * t > 0) :
    muDens A c t = Real.sqrt (t - c) /
      (π * Real.sqrt ((t - A) * (1 - t * t))) := by
  have hsA : 0 < Real.sqrt (t - A) := Real.sqrt_pos.mpr hAt
  have hsc : 0 < Real.sqrt (t - c) := Real.sqrt_pos.mpr htc
  have hs2 : 0 < Real.sqrt (1 - t * t) := Real.sqrt_pos.mpr ht2
  have hsqc : Real.sqrt (t - c) * Real.sqrt (t - c) = t - c :=
    Real.mul_self_sqrt htc.le
  have habs : |t - c| = t - c := abs_of_pos htc
  dsimp [muDens, Q]
  rw [habs, show -((t - A) * (t - c) * (t * t - 1)) =
    (t - A) * (t - c) * (1 - t * t) by ring]
  have hL : Real.sqrt ((t - A) * (t - c) * (1 - t * t)) =
      Real.sqrt (t - A) * Real.sqrt (t - c) * Real.sqrt (1 - t * t) := by
    rw [Real.sqrt_mul (mul_nonneg hAt.le htc.le), Real.sqrt_mul hAt.le]
  rw [hL]
  calc
    (t - c) / (π * (Real.sqrt (t - A) * Real.sqrt (t - c) *
        Real.sqrt (1 - t * t))) =
      (Real.sqrt (t - c) * Real.sqrt (t - c)) /
        (π * (Real.sqrt (t - A) * Real.sqrt (t - c) *
          Real.sqrt (1 - t * t))) := by rw [hsqc]
    _ = Real.sqrt (t - c) / (π * Real.sqrt ((t - A) * (1 - t * t))) := by
      rw [Real.sqrt_mul hAt.le]
      field_simp [Real.pi_pos.ne', hsA.ne', hsc.ne', hs2.ne']

lemma muDens_le_left_core {A c t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (ht : t ∈ Set.Ioo A c) :
    ‖muDens A c t‖ ≤
      (Real.sqrt (c - A) / (π * Real.sqrt (c * c - 1))) *
        (1 / Real.sqrt (t - A)) := by
  have hAt : 0 < t - A := by linarith [ht.1]
  have htc : t - c < 0 := by linarith [ht.2]
  have ht2 : 0 < t * t - 1 := by nlinarith [ht.2, hc1]
  rw [Real.norm_of_nonneg (muDens_pos_left hAc hc1 ht.1 ht.2).le,
    muDens_eq_sqrt_left hAt htc ht2]
  have hD : Real.sqrt ((t - A) * (t * t - 1)) =
      Real.sqrt (t - A) * Real.sqrt (t * t - 1) := Real.sqrt_mul hAt.le _
  rw [hD]
  have hN : Real.sqrt (c - t) ≤ Real.sqrt (c - A) :=
    Real.sqrt_le_sqrt (by linarith [ht.1])
  have h2 : Real.sqrt (c * c - 1) ≤ Real.sqrt (t * t - 1) := by
    apply Real.sqrt_le_sqrt
    nlinarith [ht.2, hc1]
  have hden0 : 0 < π * Real.sqrt (c * c - 1) := by
    apply mul_pos Real.pi_pos
    apply Real.sqrt_pos.mpr
    nlinarith
  have hden : π * Real.sqrt (c * c - 1) ≤ π * Real.sqrt (t * t - 1) :=
    mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
  have hbase : Real.sqrt (c - t) / (π * Real.sqrt (t * t - 1)) ≤
      Real.sqrt (c - A) / (π * Real.sqrt (c * c - 1)) :=
    div_le_div₀ (Real.sqrt_nonneg _) hN hden0 hden
  calc
    Real.sqrt (c - t) / (π * (Real.sqrt (t - A) * Real.sqrt (t * t - 1))) =
        (Real.sqrt (c - t) / (π * Real.sqrt (t * t - 1))) /
          Real.sqrt (t - A) := by ring
    _ ≤ (Real.sqrt (c - A) / (π * Real.sqrt (c * c - 1))) /
          Real.sqrt (t - A) :=
      div_le_div_of_nonneg_right hbase (Real.sqrt_nonneg _)
    _ = (Real.sqrt (c - A) / (π * Real.sqrt (c * c - 1))) *
          (1 / Real.sqrt (t - A)) := by ring

lemma muDens_intervalIntegrable_left {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    IntervalIntegrable (muDens A c) volume A c := by
  apply intervalIntegrable_of_bound hAc.le
    ((intervalIntegrable_inv_sqrt_sub_core A c hAc.le).const_mul
      (Real.sqrt (c - A) / (π * Real.sqrt (c * c - 1))))
  · apply continuousOn_muDens_of_Q_neg
    intro t ht
    exact Q_neg_on_left_plate hAc hc1 ht.1 ht.2
  · intro t ht
    exact muDens_le_left_core hAc hc1 ht

lemma muDens_le_right_leftHalf {A c t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    ‖muDens A c t‖ ≤
      (Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A))) *
        (1 / Real.sqrt (1 + t)) := by
  have hAt : 0 < t - A := by linarith [ht.1, hAc, hc1]
  have htc : 0 < t - c := by linarith [ht.1, hc1]
  have ht2 : 0 < 1 - t * t := by nlinarith [ht.1, ht.2]
  rw [Real.norm_of_nonneg (muDens_pos_right hAc hc1 ht.1 (by linarith [ht.2])).le,
    muDens_eq_sqrt_right hAt htc ht2]
  have hD : Real.sqrt ((t - A) * (1 - t * t)) =
      Real.sqrt (t - A) * Real.sqrt (1 - t) * Real.sqrt (1 + t) := by
    rw [show 1 - t * t = (1 - t) * (1 + t) by ring,
      Real.sqrt_mul hAt.le, Real.sqrt_mul (by linarith [ht.2] : 0 ≤ 1 - t)]
    ring
  rw [hD]
  have hN : Real.sqrt (t - c) ≤ Real.sqrt (1 - c) :=
    Real.sqrt_le_sqrt (by linarith [ht.2])
  have hA : Real.sqrt (-1 - A) ≤ Real.sqrt (t - A) :=
    Real.sqrt_le_sqrt (by linarith [ht.1])
  have h1 : 1 ≤ Real.sqrt (1 - t) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - t by linarith [ht.2])
    simpa using h
  have hden0 : 0 < π * Real.sqrt (-1 - A) := by
    apply mul_pos Real.pi_pos
    exact Real.sqrt_pos.mpr (by linarith)
  have hden : π * Real.sqrt (-1 - A) ≤
      π * Real.sqrt (t - A) * Real.sqrt (1 - t) := by
    have hmul : Real.sqrt (-1 - A) ≤
        Real.sqrt (t - A) * Real.sqrt (1 - t) := by
      calc
        Real.sqrt (-1 - A) = Real.sqrt (-1 - A) * 1 := by ring
        _ ≤ Real.sqrt (t - A) * Real.sqrt (1 - t) :=
          mul_le_mul hA h1 (by norm_num) (Real.sqrt_nonneg _)
    nlinarith [Real.pi_pos]
  have hbase : Real.sqrt (t - c) /
      (π * Real.sqrt (t - A) * Real.sqrt (1 - t)) ≤
      Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A)) :=
    div_le_div₀ (Real.sqrt_nonneg _) hN hden0 hden
  calc
    Real.sqrt (t - c) /
        (π * (Real.sqrt (t - A) * Real.sqrt (1 - t) * Real.sqrt (1 + t))) =
      (Real.sqrt (t - c) / (π * Real.sqrt (t - A) * Real.sqrt (1 - t))) /
        Real.sqrt (1 + t) := by ring
    _ ≤ (Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A))) /
        Real.sqrt (1 + t) :=
      div_le_div_of_nonneg_right hbase (Real.sqrt_nonneg _)
    _ = (Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A))) *
        (1 / Real.sqrt (1 + t)) := by ring

lemma muDens_le_right_rightHalf {A c t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖muDens A c t‖ ≤
      (Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A))) *
        (1 / Real.sqrt (1 - t)) := by
  have hAt : 0 < t - A := by linarith [ht.1, hAc, hc1]
  have htc : 0 < t - c := by linarith [ht.1, hc1]
  have ht2 : 0 < 1 - t * t := by nlinarith [ht.1, ht.2]
  rw [Real.norm_of_nonneg (muDens_pos_right hAc hc1 (by linarith [ht.1]) ht.2).le,
    muDens_eq_sqrt_right hAt htc ht2]
  have hD : Real.sqrt ((t - A) * (1 - t * t)) =
      Real.sqrt (t - A) * Real.sqrt (1 + t) * Real.sqrt (1 - t) := by
    rw [show 1 - t * t = (1 - t) * (1 + t) by ring,
      Real.sqrt_mul hAt.le, Real.sqrt_mul (by linarith [ht.2] : 0 ≤ 1 - t)]
    ring
  rw [hD]
  have hN : Real.sqrt (t - c) ≤ Real.sqrt (1 - c) :=
    Real.sqrt_le_sqrt (by linarith [ht.2])
  have hA : Real.sqrt (-1 - A) ≤ Real.sqrt (t - A) :=
    Real.sqrt_le_sqrt (by linarith [ht.1, hAc, hc1])
  have h1 : 1 ≤ Real.sqrt (1 + t) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + t by linarith [ht.1])
    simpa using h
  have hden0 : 0 < π * Real.sqrt (-1 - A) := by
    apply mul_pos Real.pi_pos
    exact Real.sqrt_pos.mpr (by linarith)
  have hden : π * Real.sqrt (-1 - A) ≤
      π * Real.sqrt (t - A) * Real.sqrt (1 + t) := by
    have hmul : Real.sqrt (-1 - A) ≤
        Real.sqrt (t - A) * Real.sqrt (1 + t) := by
      calc
        Real.sqrt (-1 - A) = Real.sqrt (-1 - A) * 1 := by ring
        _ ≤ Real.sqrt (t - A) * Real.sqrt (1 + t) :=
          mul_le_mul hA h1 (by norm_num) (Real.sqrt_nonneg _)
    nlinarith [Real.pi_pos]
  have hbase : Real.sqrt (t - c) /
      (π * Real.sqrt (t - A) * Real.sqrt (1 + t)) ≤
      Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A)) :=
    div_le_div₀ (Real.sqrt_nonneg _) hN hden0 hden
  calc
    Real.sqrt (t - c) /
        (π * (Real.sqrt (t - A) * Real.sqrt (1 + t) * Real.sqrt (1 - t))) =
      (Real.sqrt (t - c) / (π * Real.sqrt (t - A) * Real.sqrt (1 + t))) /
        Real.sqrt (1 - t) := by ring
    _ ≤ (Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A))) /
        Real.sqrt (1 - t) :=
      div_le_div_of_nonneg_right hbase (Real.sqrt_nonneg _)
    _ = (Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A))) *
        (1 / Real.sqrt (1 - t)) := by ring

lemma muDens_intervalIntegrable_right_leftHalf {A c : ℝ}
    (hAc : A < c) (hc1 : c < -1) :
    IntervalIntegrable (muDens A c) volume (-1) 0 := by
  have hm1 : (-1 : ℝ) ≤ 0 := by norm_num
  have hbase : IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt (1 + x)) volume (-1) 0 := by
    simpa only [sub_neg_eq_add, add_comm] using
      (intervalIntegrable_inv_sqrt_sub_core (-1) 0 hm1)
  apply intervalIntegrable_of_bound hm1
    (hbase.const_mul (Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A))))
  · apply continuousOn_muDens_of_Q_neg
    intro t ht
    exact Q_neg_on_right_plate hAc hc1 ht.1 (by linarith [ht.2])
  · intro t ht
    exact muDens_le_right_leftHalf hAc hc1 ht

lemma muDens_intervalIntegrable_right_rightHalf {A c : ℝ}
    (hAc : A < c) (hc1 : c < -1) :
    IntervalIntegrable (muDens A c) volume 0 1 := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hbase : IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt (1 - x)) volume 0 1 :=
    intervalIntegrable_inv_sqrt_sub_core_rev 1 0 h01
  apply intervalIntegrable_of_bound h01
    (hbase.const_mul (Real.sqrt (1 - c) / (π * Real.sqrt (-1 - A))))
  · apply continuousOn_muDens_of_Q_neg
    intro t ht
    exact Q_neg_on_right_plate hAc hc1 (by linarith [ht.1]) ht.2
  · intro t ht
    exact muDens_le_right_rightHalf hAc hc1 ht

lemma muDens_intervalIntegrable_right {A c : ℝ} (hAc : A < c) (hc1 : c < -1) :
    IntervalIntegrable (muDens A c) volume (-1) 1 :=
  (muDens_intervalIntegrable_right_leftHalf hAc hc1).trans
    (muDens_intervalIntegrable_right_rightHalf hAc hc1)


/-- Off the left plate, its Cauchy kernel is interval integrable. -/
lemma cauchyKernel_intervalIntegrable_left {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1)
    (hz : ∀ x ∈ Set.uIcc A c, z - x ≠ 0) :
    IntervalIntegrable (fun x => muDens A c x / (z - x)) volume A c := by
  have hsub : ContinuousOn (fun x : ℝ => z - x) (Set.uIcc A c) :=
    continuousOn_const.sub continuousOn_id
  have hcont : ContinuousOn (fun x : ℝ => 1 / (z - x)) (Set.uIcc A c) := by
    have hi := hsub.inv₀ hz
    rw [Pi.inv_def] at hi
    simpa only [one_div] using hi
  have hmul := (muDens_intervalIntegrable_left hAc hc1).continuousOn_mul hcont
  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hmul

/-- Off the right plate, its Cauchy kernel is interval integrable. -/
lemma cauchyKernel_intervalIntegrable_right {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1)
    (hz : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, z - x ≠ 0) :
    IntervalIntegrable (fun x => muDens A c x / (z - x)) volume (-1) 1 := by
  have hsub : ContinuousOn (fun x : ℝ => z - x) (Set.uIcc (-1 : ℝ) 1) :=
    continuousOn_const.sub continuousOn_id
  have hcont : ContinuousOn (fun x : ℝ => 1 / (z - x)) (Set.uIcc (-1 : ℝ) 1) := by
    have hi := hsub.inv₀ hz
    rw [Pi.inv_def] at hi
    simpa only [one_div] using hi
  have hmul := (muDens_intervalIntegrable_right hAc hc1).continuousOn_mul hcont
  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hmul

lemma cauchyKernel_intervalIntegrable_exterior_right {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hz : 1 < z) :
    (IntervalIntegrable (fun x => muDens A c x / (z - x)) volume A c) ∧
      (IntervalIntegrable (fun x => muDens A c x / (z - x)) volume (-1) 1) := by
  constructor
  · apply cauchyKernel_intervalIntegrable_left hAc hc1
    intro x hx
    rw [Set.uIcc_of_le hAc.le] at hx
    linarith [hx.2, hc1]
  · apply cauchyKernel_intervalIntegrable_right hAc hc1
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    linarith [hx.2]

lemma cauchyKernel_intervalIntegrable_gap {A c z : ℝ}
    (hAc : A < c) (hc1 : c < -1) (hzc : c < z) (hz1 : z < -1) :
    (IntervalIntegrable (fun x => muDens A c x / (z - x)) volume A c) ∧
      (IntervalIntegrable (fun x => muDens A c x / (z - x)) volume (-1) 1) := by
  constructor
  · apply cauchyKernel_intervalIntegrable_left hAc hc1
    intro x hx
    rw [Set.uIcc_of_le hAc.le] at hx
    linarith [hx.2]
  · apply cauchyKernel_intervalIntegrable_right hAc hc1
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    linarith [hx.1]

end CD005Condenser

#print axioms CD005Condenser.muDens_intervalIntegrable_left
#print axioms CD005Condenser.muDens_intervalIntegrable_right
#print axioms CD005Condenser.cauchyKernel_intervalIntegrable_exterior_right
#print axioms CD005Condenser.cauchyKernel_intervalIntegrable_gap
