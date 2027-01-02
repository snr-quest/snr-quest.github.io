import ScalarIntervalFacts
import ScalarEnvelope
import TriRegimeScalar
import ConcreteWindowDichotomy
import SmallAllocationUnconditional
import QuantNear
import NearUniformity
import BudgetBounds
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar CD005Envelope CD005Condenser
open CD005ScalarEnvelope

namespace CD005Concrete

/-! ### Alignment of the m2 scalar window with the analytic envelope -/

lemma sLo_eq : CD005Scalar.sLo = CD005Envelope.sLo := rfl
lemma sHi_eq : CD005Scalar.sHi = CD005Envelope.sHi := rfl

lemma Abar_eq_A (s : ℝ) : CD005Scalar.Abar s = CD005Envelope.A s := by
  unfold CD005Scalar.Abar CD005Envelope.A CD005Envelope.zOfX CD005Envelope.xMid
    CD005Envelope.zScale
  ring

lemma Rbar_eq_R (s : ℝ) : CD005Scalar.Rbar s = CD005Envelope.R s := by
  unfold CD005Scalar.Rbar CD005Envelope.R CD005Envelope.zOfX CD005Envelope.xMid
    CD005Envelope.zScale
  rfl

lemma Is_eq_Iint (c s : ℝ) :
    CD005Scalar.Is c s = CD005Condenser.Iint (CD005Scalar.Abar s) c := by
  unfold CD005Scalar.Is CD005Condenser.Iint
  simp only [pow_two]

lemma Js_eq_Jint (c s : ℝ) :
    CD005Scalar.Js c s = CD005Condenser.Jint (CD005Scalar.Abar s) (CD005Scalar.Rbar s) c := by
  unfold CD005Scalar.Js CD005Condenser.Jint
  simp only [pow_two]

lemma mem_window_iff {s : ℝ} :
    s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi ↔
      s ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi := by
  rw [sLo_eq, sHi_eq]

lemma Iint_eq_Is {s c : ℝ} : CD005Condenser.Iint (CD005Envelope.A s) c = CD005Scalar.Is c s := by
  rw [← Abar_eq_A s]
  exact (Is_eq_Iint c s).symm

lemma Jint_eq_Js {s c : ℝ} :
    CD005Condenser.Jint (CD005Envelope.A s) (CD005Envelope.R s) c = CD005Scalar.Js c s := by
  rw [← Abar_eq_A s, ← Rbar_eq_R s]
  exact (Js_eq_Jint c s).symm

/-! ### The value of `Js` at the left endpoint `Abar` -/

lemma Js_Abar_eq_log_one_div_poleRz {s : ℝ}
    (hs : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi) :
    CD005Scalar.Js (CD005Scalar.Abar s) s =
      Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) := by
  have hsW : s ∈ Set.Icc CD005Envelope.sLo CD005Envelope.sHi := (mem_window_iff).1 hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [CD005Envelope.sLo]) hsW.1
  have hs8 : s < 1 / 8 := lt_of_le_of_lt (by simpa [CD005Envelope.sHi] using hsW.2) (by norm_num)
  have hR1 : 1 < CD005Envelope.R s := CD005Envelope.R_gt_one hs0 hs8
  have hRbar : CD005Scalar.Rbar s = CD005Envelope.R s := Rbar_eq_R s
  have hAb : CD005Scalar.Abar s < -1 := by
    have h := (CD005Scalar.Abar_window_coarse hs).2
    linarith
  have hJs_eq : CD005Scalar.Js (CD005Scalar.Abar s) s =
      ∫ t in (1 : ℝ)..(CD005Envelope.R s), 1 / Real.sqrt (t ^ 2 - 1) := by
    unfold CD005Scalar.Js
    rw [hRbar]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    have ht' : t ∈ Set.Ioc (1 : ℝ) (CD005Envelope.R s) := by
      rwa [Set.uIoc_of_le hR1.le] at ht
    have ht1 : (1 : ℝ) < t := ht'.1
    have hta : CD005Scalar.Abar s < t := by linarith
    have hpos : 0 < t - CD005Scalar.Abar s := by linarith
    have hsq : 0 < t ^ 2 - 1 := by nlinarith
    have hmul : (t - CD005Scalar.Abar s) * (t ^ 2 - 1) = (t - CD005Scalar.Abar s) * (t ^ 2 - 1) := rfl
    have h1 : Real.sqrt ((t - CD005Scalar.Abar s) * (t ^ 2 - 1)) =
        Real.sqrt (t - CD005Scalar.Abar s) * Real.sqrt (t ^ 2 - 1) := by
      rw [Real.sqrt_mul hpos.le]
    rw [h1]
    have hne : Real.sqrt (t - CD005Scalar.Abar s) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
  rw [hJs_eq]
  calc ∫ t in (1 : ℝ)..(CD005Envelope.R s), 1 / Real.sqrt (t ^ 2 - 1)
      = ∫ t in (1 : ℝ)..(CD005Envelope.R s), 1 / Real.sqrt (t * t - 1) := by
        apply intervalIntegral.integral_congr
        intro t _
        show 1 / Real.sqrt (t ^ 2 - 1) = 1 / Real.sqrt (t * t - 1)
        rw [show t ^ 2 - 1 = t * t - 1 by ring]
    _ = Real.log (CD005Envelope.R s + Real.sqrt (CD005Envelope.R s * CD005Envelope.R s - 1)) :=
        CD005Envelope.integral_inv_sqrt_sq_sub_one hR1
    _ = Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) :=
        (CD005Envelope.log_one_div_poleRz hR1).symm

/-- On the small-`x` region (`rho ≥ Is (Abar s) s`), the maximal envelope `W`
equals the simple pole rate `Js (Abar s) s * x / 2`. -/
lemma W_eq_Js_Abar_mul_half {s x : ℝ}
    (hs : s ∈ Set.Icc CD005Scalar.sLo CD005Scalar.sHi)
    (_hx : 0 < x)
    (hrho : CD005Scalar.Is (CD005Scalar.Abar s) s ≤ CD005ScalarEnvelope.rhoOfX x) :
    W (fun c => CD005Scalar.Is c s) (fun c => CD005Scalar.Js c s)
        (CD005Scalar.Abar s) (CD005Scalar.c0Fun s) x =
      CD005Scalar.Js (CD005Scalar.Abar s) s * x / 2 := by
  have hA0 := (CD005Scalar.c0Fun_spec hs).1
  have hcont := CD005Scalar.continuousOn_Is_Icc_Abar_c0 hs
  have hstrict := CD005Scalar.Is_strictAnti_Icc_Abar_c0 hs
  have hA : CD005Scalar.Abar s ∈ Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s) :=
    ⟨le_rfl, hA0.le⟩
  have hc0 : CD005Scalar.c0Fun s ∈ Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s) :=
    ⟨hA0.le, le_rfl⟩
  have hIlt : CD005Scalar.Is (CD005Scalar.c0Fun s) s < CD005Scalar.Is (CD005Scalar.Abar s) s :=
    hstrict hA hc0 hA0
  have heqJ : CD005Scalar.Is (CD005Scalar.c0Fun s) s = CD005Scalar.Js (CD005Scalar.c0Fun s) s :=
    CD005Scalar.Is_c0Fun_eq_Js hs
  have hnot1 : ¬ CD005ScalarEnvelope.rhoOfX x ≤ CD005Scalar.Js (CD005Scalar.c0Fun s) s := by
    intro hle
    rw [← heqJ] at hle
    linarith
  unfold W mstar
  have hnot1' : ¬ CD005ScalarEnvelope.rhoOfX x ≤
      (fun c => CD005Scalar.Js c s) (CD005Scalar.c0Fun s) := by
    simpa using hnot1
  simp only [hnot1', ↓reduceIte]
  rcases lt_or_eq_of_le hrho with hlt | heq
  · have hnot2 : ¬ CD005ScalarEnvelope.rhoOfX x ≤
        CD005Scalar.Is (CD005Scalar.Abar s) s := not_le.2 hlt
    simp only [hnot2, ↓reduceIte]
    ring
  · have hex : ∃ c ∈ Set.Icc (CD005Scalar.Abar s) (CD005Scalar.c0Fun s),
        (fun c => CD005Scalar.Is c s) c = CD005ScalarEnvelope.rhoOfX x := by
      refine ⟨CD005Scalar.Abar s, hA, ?_⟩
      show CD005Scalar.Is (CD005Scalar.Abar s) s = CD005ScalarEnvelope.rhoOfX x
      rw [heq]
    have hc : CD005ScalarEnvelope.cOfRho (fun c => CD005Scalar.Is c s)
        (CD005Scalar.Abar s) (CD005Scalar.c0Fun s) (CD005ScalarEnvelope.rhoOfX x) =
        CD005Scalar.Abar s := by
      apply CD005ScalarEnvelope.eq_of_I_eq hstrict
      · exact CD005ScalarEnvelope.cOfRho_mem hex
      · exact hA
      · rw [CD005ScalarEnvelope.I_cOfRho hex]
        show CD005ScalarEnvelope.rhoOfX x = CD005Scalar.Is (CD005Scalar.Abar s) s
        exact heq.symm
    have hcond : CD005ScalarEnvelope.rhoOfX x ≤ (fun c => CD005Scalar.Is c s) (CD005Scalar.Abar s) := by
      show CD005ScalarEnvelope.rhoOfX x ≤ CD005Scalar.Is (CD005Scalar.Abar s) s
      rw [heq]
    simp only [hcond, ↓reduceIte]
    rw [hc]
    ring

end CD005Concrete
