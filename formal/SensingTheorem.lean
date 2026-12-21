import SensingSpace
import SensingQuantizer

/-!
Error Sensing, Theorem 3. The fixed sample and bit counts are M = 61 and B = 9.
Quantifier tested: one deterministic decoder of the supplied M quantized values
must work for every admissible input with the same public parameters. The two
loss conventions are stated separately. No model of the infinite stream is
silently substituted for this finite experiment. See THM3.zh.md for scope.
-/

open Real MeasureTheory FourierTransform Finset
noncomputable section
namespace ErrorSensing

def amplitude (f : ℝ → ℝ) := ⨆ t : ℝ, |f t|
def pwaError (f : ℝ → ℝ) (t : ℝ) :=
  f t - (∫ x in (centerAt t - h/2)..(centerAt t + h/2), f x) / h
def readings (f : ℝ → ℝ) (m : SampleIndex) := code radius (pwaError f (m.val*T))

/-- This pair even satisfies the guard band on the entire input. No frequency
    needs to be discarded in the recovery-away-from-DC interpretation. -/
def Valid (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ MemLp f 2 ∧ PW hi f ∧
  (∃ z : L2C, (∀ᵐ t, z t = (f t : ℂ)) ∧
    ∀ᵐ ξ, ¬ InBand ξ → (𝓕 z : L2C) ξ = 0) ∧
  radius = h * hi * amplitude f / 2 ∧
  (∀ t, |pwaError f t| ≤ radius) ∧
  (∀ t, |midpoint radius (code radius (pwaError f t)) - pwaError f t| ≤
          (2:ℝ)⁻¹ ^ (9+1:ℕ) * h * hi * amplitude f)

theorem valid_input (b : ℝ) (hb : |b| = 1) : Valid (input b) := by
  refine ⟨cont_input b,finite_energy b,membership b,
    ⟨representative b,time_ae b,away b⟩,?_,no_clipping b hb,eq_six b hb⟩
  change radius = h * hi * peak b / 2
  rw [peak_eq b hb]
  rfl

theorem data_collision :
    Valid (input 1) ∧ Valid (input (-1)) ∧ readings (input 1) = readings (input (-1)) ∧
    pwaError (input 1) (31*T) ≠ pwaError (input (-1)) (31*T) := by
  refine ⟨valid_input _ (by norm_num),valid_input _ (by norm_num),measured_equal,?_⟩
  have he := at_sample 1 31
  have hf := at_sample (-1) 31
  norm_num at he hf
  change analog 1 _ ≠ analog (-1) _
  rw [he,hf]
  exact extra

def SampleBound (f : ℝ → ℝ) (z : ℤ → ℝ) :=
  √(∑ m ∈ window, (z m - f (m*T))^2) / √61 ≤ rhs (amplitude f)

def ContinuousBound (f z : ℝ → ℝ) :=
  Integrable (fun t => (z t - f t)^2) ∧
  √(∫ t, (z t - f t)^2) / √61 ≤ rhs (amplitude f)

theorem two_inputs {Y : Type} (D : Data9 → Y) (good : (ℝ → ℝ) → Y → Prop)
    (hbad : ∀ z, ¬ (good (input 1) z ∧ good (input (-1)) z)) :
    ∃ f, Valid f ∧ ¬ good f (D (readings f)) := by
  obtain ⟨ha,hb,he,_⟩ := data_collision
  by_cases hx : good (input 1) (D (readings (input 1)))
  · rw [he] at hx
    exact ⟨_,hb,fun hy => hbad _ ⟨hx,hy⟩⟩
  · exact ⟨_,ha,hx⟩

theorem finite_sample_failure (D : Data9 → ℤ → ℝ) :
    ∃ f, Valid f ∧ ¬ SampleBound f (D (readings f)) := by
  apply two_inputs
  intro z
  rintro ⟨ha,hb⟩
  apply sample_obstruction z
  have hn (b : ℝ) : 0 ≤ sampleLoss z b := sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨within_budget 1 (by norm_num) (hn 1) ha,within_budget (-1) (by norm_num) (hn (-1)) hb⟩

theorem finite_continuous_failure (D : Data9 → ℝ → ℝ) :
    ∃ f, Valid f ∧ ¬ ContinuousBound f (D (readings f)) := by
  apply two_inputs
  intro z
  rintro ⟨⟨ia,ha⟩,⟨ib,hb⟩⟩
  apply continuous_obstruction z
  have hn (b : ℝ) : 0 ≤ ∫ t, err z b t := integral_nonneg fun _ => sq_nonneg _
  exact ⟨⟨ia,within_budget 1 (by norm_num) (hn 1) ha⟩,
    ⟨ib,within_budget (-1) (by norm_num) (hn (-1)) hb⟩⟩

/-- The signal's pointwise peak agrees with its L∞ essential supremum. -/
theorem peak_essential (b : ℝ) (hb : |b| = 1) :
    essSup (fun t => |input b t|) volume = amplitude (input b) := by
  let g := fun t => |input b t|
  have hp : Filter.IsBoundedUnder (· ≤ ·) (ae volume) g :=
    Filter.isBoundedUnder_of_eventually_le (a:=1)
      (Filter.Eventually.of_forall fun t => normalized b hb t)
  have hh := ae_le_essSup hp
  have he : (fun t => min (g t) (essSup g volume)) = g := by
    apply Measure.eq_of_ae_eq (μ:=volume) _ ((cont_input b).abs.min continuous_const)
      (cont_input b).abs
    filter_upwards [hh] with t ht
    exact min_eq_left ht
  apply le_antisymm
  · exact essSup_le_of_ae_le _ (Filter.Eventually.of_forall (fun t => peak_ge b hb t))
      (Filter.isCoboundedUnder_le_of_le _ fun _ => abs_nonneg _)
  · apply ciSup_le
    intro t
    exact min_eq_left_iff.mp (congrFun he t)

theorem observed_indices (m : ℤ) : m ∈ window ↔ |m| ≤ 30 := by
  rw [abs_le]
  exact mem_Icc

/-- The same pair cannot be a collision for the full noiseless sequence. -/
theorem infinite_data_separates :
    (fun m : ℤ => pwaError (input 1) (m*T)) ≠
    (fun m : ℤ => pwaError (input (-1)) (m*T)) := by
  intro he
  have hm := congrFun he (31:ℤ)
  norm_num at hm
  exact data_collision.2.2.2 hm

end ErrorSensing
end

#print axioms ErrorSensing.valid_input
#print axioms ErrorSensing.data_collision
#print axioms ErrorSensing.finite_sample_failure
#print axioms ErrorSensing.finite_continuous_failure
#print axioms ErrorSensing.peak_essential
#print axioms ErrorSensing.observed_indices
#print axioms ErrorSensing.infinite_data_separates
