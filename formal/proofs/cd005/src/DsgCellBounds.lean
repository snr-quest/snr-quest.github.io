import DsgIntegralBoxes
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

/-! ### Generic constant-polynomial cell bounds -/

lemma sin2Cell_lower_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {C : QBox} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (gridAng N j) (gridAng N (j + 1))))
    (hpoint : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      qval C.1 * Real.sin θ ^ 2 ≤ f θ) :
    qval (poly123Box (boxPoint C.1) (boxConst 0) (boxConst 0) (momentsAt N j)).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ := by
  let a : ℝ := gridAng N j
  let b : ℝ := gridAng N (j + 1)
  have hab : a ≤ b := by
    have h := (cell_grid_basic hN hj).1
    simpa [a, b, gridAng] using h
  have hPcont : ContinuousOn (fun θ : ℝ => qval C.1 * Real.sin θ ^ 2) (Set.Icc a b) := by
    fun_prop
  have hPint : IntervalIntegrable (fun θ : ℝ => qval C.1 * Real.sin θ ^ 2) volume a b :=
    hPcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hfint : IntervalIntegrable f volume a b :=
    hf.intervalIntegrable_of_Icc (μ := volume) hab
  have hpoint' : ∀ θ ∈ Set.Icc a b, qval C.1 * Real.sin θ ^ 2 ≤ f θ := by
    intro θ hθ
    exact hpoint θ (by simpa [a, b] using hθ)
  have hmono := intervalIntegral.integral_mono_on hab hPint hfint hpoint'
  have hInt : (∫ θ in a..b, qval C.1 * Real.sin θ ^ 2) =
      qval C.1 * RMom j N 1 := by
    rw [intervalIntegral.integral_const_mul]
    have h := integral_sin_even_pow 1 a b
    have hRM : RMom j N 1 = antiSinEven 1 b - antiSinEven 1 a := rfl
    rw [hRM, h]
  have hbox : Sound (poly123Box (boxPoint C.1) (boxConst 0) (boxConst 0) (momentsAt N j))
      (qval C.1 * RMom j N 1 + 0 * RMom j N 2 + 0 * RMom j N 3) := by
    have hmb := momentsAt_sound (N := N) (j := j) hN
    have h := poly123Box_sound (boxPoint_sound C.1) (boxConst_sound 0) (boxConst_sound 0)
      hmb.2.1 hmb.2.2.1 hmb.2.2.2.1
    simpa using h
  have hlow := hbox.1
  rw [hInt] at hmono
  have hsim : qval C.1 * RMom j N 1 + 0 * RMom j N 2 + 0 * RMom j N 3 =
      qval C.1 * RMom j N 1 := by ring
  rw [hsim] at hlow
  exact le_trans hlow hmono

lemma sin2Cell_upper_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {C : QBox} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (gridAng N j) (gridAng N (j + 1))))
    (hpoint : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      f θ ≤ qval C.2 * Real.sin θ ^ 2) :
    (∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ) ≤
      qval (poly123Box (boxPoint C.2) (boxConst 0) (boxConst 0) (momentsAt N j)).2 := by
  let a : ℝ := gridAng N j
  let b : ℝ := gridAng N (j + 1)
  have hab : a ≤ b := by
    have h := (cell_grid_basic hN hj).1
    simpa [a, b, gridAng] using h
  have hPcont : ContinuousOn (fun θ : ℝ => qval C.2 * Real.sin θ ^ 2) (Set.Icc a b) := by
    fun_prop
  have hPint : IntervalIntegrable (fun θ : ℝ => qval C.2 * Real.sin θ ^ 2) volume a b :=
    hPcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hfint : IntervalIntegrable f volume a b :=
    hf.intervalIntegrable_of_Icc (μ := volume) hab
  have hpoint' : ∀ θ ∈ Set.Icc a b, f θ ≤ qval C.2 * Real.sin θ ^ 2 := by
    intro θ hθ
    exact hpoint θ (by simpa [a, b] using hθ)
  have hmono := intervalIntegral.integral_mono_on hab hfint hPint hpoint'
  have hInt : (∫ θ in a..b, qval C.2 * Real.sin θ ^ 2) =
      qval C.2 * RMom j N 1 := by
    rw [intervalIntegral.integral_const_mul]
    have h := integral_sin_even_pow 1 a b
    have hRM : RMom j N 1 = antiSinEven 1 b - antiSinEven 1 a := rfl
    rw [hRM, h]
  have hbox : Sound (poly123Box (boxPoint C.2) (boxConst 0) (boxConst 0) (momentsAt N j))
      (qval C.2 * RMom j N 1 + 0 * RMom j N 2 + 0 * RMom j N 3) := by
    have hmb := momentsAt_sound (N := N) (j := j) hN
    have h := poly123Box_sound (boxPoint_sound C.2) (boxConst_sound 0) (boxConst_sound 0)
      hmb.2.1 hmb.2.2.1 hmb.2.2.2.1
    simpa using h
  have hhigh := hbox.2
  rw [hInt] at hmono
  have hsim : qval C.2 * RMom j N 1 + 0 * RMom j N 2 + 0 * RMom j N 3 =
      qval C.2 * RMom j N 1 := by ring
  rw [hsim] at hhigh
  exact le_trans hmono hhigh

/-! ### Cell boxes for the derivative integrals -/

def dsgICellLow (N j : Nat) (cb Ab : QBox) : QBox :=
  poly123Box (boxPoint (dsgICoefBox N j cb Ab).1) (boxConst 0) (boxConst 0) (momentsAt N j)

def dsgICellHigh (N j : Nat) (cb Ab : QBox) : QBox :=
  poly123Box (boxPoint (dsgICoefBox N j cb Ab).2) (boxConst 0) (boxConst 0) (momentsAt N j)

def dsgJCellLow (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  cosPolyBox (boxPoint (dsgJCoefBox N j cb Ab Rb).1) (boxConst 0) (boxConst 0)
    (boxConst 0) (momentsAt N j)

def dsgJCellHigh (N j : Nat) (cb Ab Rb : QBox) : QBox :=
  cosPolyBox (boxPoint (dsgJCoefBox N j cb Ab Rb).2) (boxConst 0) (boxConst 0)
    (boxConst 0) (momentsAt N j)

def IsSTotalBox (N : Nat) (cb Ab : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (dsgICellLow N j cb Ab).1,
   ∑ j ∈ Finset.range N, (dsgICellHigh N j cb Ab).2)

def JsSTotalBox (N : Nat) (cb Ab Rb : QBox) : QBox :=
  (∑ j ∈ Finset.range N, (dsgJCellLow N j cb Ab Rb).1,
   ∑ j ∈ Finset.range N, (dsgJCellHigh N j cb Ab Rb).2)

lemma dsgICell_lower_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab : QBox} {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : Sound cb c) (hA : Sound Ab (Abar s))
    (hc2 : c ≤ -2) (hcA : 1 ≤ c - Abar s) :
    qval (dsgICellLow N j cb Ab).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgIth c s θ := by
  have hAlt : Abar s < c := by linarith
  have hcneg : c < -1 := by linarith
  have hc0 : c ≤ 0 := by linarith
  have hcont : ContinuousOn (dsgIth c s) (Set.Icc (gridAng N j) (gridAng N (j + 1))) := by
    have hsub : Set.Icc (gridAng N j) (gridAng N (j + 1)) ⊆ Set.Icc (0 : ℝ) (π / 2) := by
      intro θ hθ
      have ha := (cell_grid_basic hN hj).2
      exact ⟨le_trans ha.1 hθ.1, le_trans hθ.2 ha.2⟩
    exact (continuousOn_dsgIth c s hAlt hcneg).mono hsub
  apply sin2Cell_lower_sound hN hj hcont
  intro θ hθ
  have hB := dsgICoefBox_sound hN hj hs hc hA hc2 hcA hθ
  rw [dsgIth_eq_coef c s θ hAlt hcneg]
  have h := mul_le_mul_of_nonneg_right hB.1 (sq_nonneg (Real.sin θ))
  simpa [mul_comm] using h

lemma dsgICell_upper_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab : QBox} {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : Sound cb c) (hA : Sound Ab (Abar s))
    (hc2 : c ≤ -2) (hcA : 1 ≤ c - Abar s) :
    (∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgIth c s θ) ≤
      qval (dsgICellHigh N j cb Ab).2 := by
  have hAlt : Abar s < c := by linarith
  have hcneg : c < -1 := by linarith
  have hc0 : c ≤ 0 := by linarith
  have hcont : ContinuousOn (dsgIth c s) (Set.Icc (gridAng N j) (gridAng N (j + 1))) := by
    have hsub : Set.Icc (gridAng N j) (gridAng N (j + 1)) ⊆ Set.Icc (0 : ℝ) (π / 2) := by
      intro θ hθ
      have ha := (cell_grid_basic hN hj).2
      exact ⟨le_trans ha.1 hθ.1, le_trans hθ.2 ha.2⟩
    exact (continuousOn_dsgIth c s hAlt hcneg).mono hsub
  apply sin2Cell_upper_sound hN hj hcont
  intro θ hθ
  have hB := dsgICoefBox_sound hN hj hs hc hA hc2 hcA hθ
  rw [dsgIth_eq_coef c s θ hAlt hcneg]
  have h := mul_le_mul_of_nonneg_right hB.2 (sq_nonneg (Real.sin θ))
  simpa [mul_comm] using h

lemma dsgJCell_lower_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hc2 : c ≤ -2) (hcA : 1 ≤ c - Abar s) :
    qval (dsgJCellLow N j cb Ab Rb).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgJth c s θ := by
  have hAlt : Abar s < c := by linarith
  have hcneg : c < -1 := by linarith
  have hc0 : c ≤ 0 := by linarith
  have hR1 : 1 < Rbar s := by linarith [Rbar_window_lower hs]
  have hcont : ContinuousOn (dsgJth c s) (Set.Icc (gridAng N j) (gridAng N (j + 1))) := by
    have hsub : Set.Icc (gridAng N j) (gridAng N (j + 1)) ⊆ Set.Icc (0 : ℝ) (π / 2) := by
      intro θ hθ
      have ha := (cell_grid_basic hN hj).2
      exact ⟨le_trans ha.1 hθ.1, le_trans hθ.2 ha.2⟩
    exact (continuousOn_dsgJth c s hAlt hcneg hR1).mono hsub
  have hpoint : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      qval (dsgJCoefBox N j cb Ab Rb).1 * Real.cos θ ≤ dsgJth c s θ := by
    intro θ hθ
    have hB := dsgJCoefBox_sound hN hj hs hc hA hR hc0 hθ
    rw [dsgJth_eq_coef c s θ hAlt hcneg hR1]
    have hcos0 : 0 ≤ Real.cos θ := by
      have hcell := (cell_grid_basic hN hj).2
      have h0 : 0 ≤ θ := le_trans hcell.1 hθ.1
      have h2 : θ ≤ π / 2 := le_trans hθ.2 hcell.2
      rcases eq_or_lt_of_le h2 with h | h
      · rw [h, Real.cos_pi_div_two]
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩).le
    calc qval (dsgJCoefBox N j cb Ab Rb).1 * Real.cos θ
        ≤ (2 * Real.sqrt (Rbar s - 1) *
            Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) /
            Real.sqrt ((1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) *
              (2 + (Rbar s - 1) * Real.sin θ ^ 2)) *
            (dAbar s / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) +
              dRbar s * (1 / (2 * (Rbar s - 1)) +
                Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) -
                Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) -
                Real.sin θ ^ 2 / (2 * (2 + (Rbar s - 1) * Real.sin θ ^ 2))))) *
              Real.cos θ := by
          exact mul_le_mul_of_nonneg_right hB.1 hcos0
      _ = Real.cos θ *
            ((2 * Real.sqrt (Rbar s - 1) *
              Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) /
              Real.sqrt ((1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) *
                (2 + (Rbar s - 1) * Real.sin θ ^ 2))) *
              (dAbar s / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) +
                dRbar s * (1 / (2 * (Rbar s - 1)) +
                  Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) -
                  Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) -
                  Real.sin θ ^ 2 / (2 * (2 + (Rbar s - 1) * Real.sin θ ^ 2))))) := by ring
  have h := cosPolyCell_lower_sound hN hj (boxPoint_sound (dsgJCoefBox N j cb Ab Rb).1)
    (boxConst_sound 0) (boxConst_sound 0) (boxConst_sound 0) hcont ?_
  · simpa [dsgJCellLow] using h
  · intro θ hθ
    have hp := hpoint θ hθ
    simpa [mul_assoc] using hp

lemma dsgJCell_upper_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {cb Ab Rb : QBox} {c s : ℝ} (hs : s ∈ Set.Icc sLo sHi)
    (hc : Sound cb c) (hA : Sound Ab (Abar s)) (hR : Sound Rb (Rbar s))
    (hc2 : c ≤ -2) (hcA : 1 ≤ c - Abar s) :
    (∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgJth c s θ) ≤
      qval (dsgJCellHigh N j cb Ab Rb).2 := by
  have hAlt : Abar s < c := by linarith
  have hcneg : c < -1 := by linarith
  have hc0 : c ≤ 0 := by linarith
  have hR1 : 1 < Rbar s := by linarith [Rbar_window_lower hs]
  have hcont : ContinuousOn (dsgJth c s) (Set.Icc (gridAng N j) (gridAng N (j + 1))) := by
    have hsub : Set.Icc (gridAng N j) (gridAng N (j + 1)) ⊆ Set.Icc (0 : ℝ) (π / 2) := by
      intro θ hθ
      have ha := (cell_grid_basic hN hj).2
      exact ⟨le_trans ha.1 hθ.1, le_trans hθ.2 ha.2⟩
    exact (continuousOn_dsgJth c s hAlt hcneg hR1).mono hsub
  have hpoint : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      dsgJth c s θ ≤ qval (dsgJCoefBox N j cb Ab Rb).2 * Real.cos θ := by
    intro θ hθ
    have hB := dsgJCoefBox_sound hN hj hs hc hA hR hc0 hθ
    have hcos0 : 0 ≤ Real.cos θ := by
      have hcell := (cell_grid_basic hN hj).2
      have h0 : 0 ≤ θ := le_trans hcell.1 hθ.1
      have h2 : θ ≤ π / 2 := le_trans hθ.2 hcell.2
      rcases eq_or_lt_of_le h2 with h | h
      · rw [h, Real.cos_pi_div_two]
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩).le
    calc dsgJth c s θ
        = Real.cos θ *
            ((2 * Real.sqrt (Rbar s - 1) *
              Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) /
              Real.sqrt ((1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) *
                (2 + (Rbar s - 1) * Real.sin θ ^ 2))) *
              (dAbar s / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) +
                dRbar s * (1 / (2 * (Rbar s - 1)) +
                  Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) -
                  Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) -
                  Real.sin θ ^ 2 / (2 * (2 + (Rbar s - 1) * Real.sin θ ^ 2))))) :=
          dsgJth_eq_coef c s θ hAlt hcneg hR1
      _ = ((2 * Real.sqrt (Rbar s - 1) *
            Real.sqrt (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c) /
            Real.sqrt ((1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s) *
              (2 + (Rbar s - 1) * Real.sin θ ^ 2))) *
            (dAbar s / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) +
              dRbar s * (1 / (2 * (Rbar s - 1)) +
                Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) -
                Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - Abar s)) -
                Real.sin θ ^ 2 / (2 * (2 + (Rbar s - 1) * Real.sin θ ^ 2))))) *
              Real.cos θ := by ring
      _ ≤ qval (dsgJCoefBox N j cb Ab Rb).2 * Real.cos θ :=
          mul_le_mul_of_nonneg_right hB.2 hcos0
  have h := cosPolyCell_upper_sound hN hj (boxPoint_sound (dsgJCoefBox N j cb Ab Rb).2)
    (boxConst_sound 0) (boxConst_sound 0) (boxConst_sound 0) hcont ?_
  · simpa [dsgJCellHigh] using h
  · intro θ hθ
    have hp := hpoint θ hθ
    simpa [mul_assoc] using hp

/-! ### Total derivative integral bounds -/

lemma IsS_bounds {N : Nat} (hN : 2 ≤ N) {cb Ab : QBox} {c s : ℝ}
    (hs : s ∈ Set.Icc sLo sHi) (hc : Sound cb c) (hA : Sound Ab (Abar s))
    (hc2 : c ≤ -2) (hcA : 1 ≤ c - Abar s) :
    qval (IsSTotalBox N cb Ab).1 ≤ ∫ θ in (0 : ℝ)..(π / 2), dsgIth c s θ ∧
      (∫ θ in (0 : ℝ)..(π / 2), dsgIth c s θ) ≤ qval (IsSTotalBox N cb Ab).2 := by
  have hAlt : Abar s < c := by linarith
  have hcneg : c < -1 := by linarith
  have hlow : ∀ j < N, qval (dsgICellLow N j cb Ab).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgIth c s θ :=
    fun j hj => dsgICell_lower_sound hN hj hs hc hA hc2 hcA
  have hhigh : ∀ j < N, (∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgIth c s θ) ≤
      qval (dsgICellHigh N j cb Ab).2 :=
    fun j hj => dsgICell_upper_sound hN hj hs hc hA hc2 hcA
  have hint : ∀ j < N, IntervalIntegrable (dsgIth c s) volume
      (gridAng N j) (gridAng N (j + 1)) := by
    intro j hj
    have hab : gridAng N j ≤ gridAng N (j + 1) := by
      have h := (cell_grid_basic hN hj).1
      simpa [gridAng] using h
    have hcont : ContinuousOn (dsgIth c s) (Set.Icc (gridAng N j) (gridAng N (j + 1))) := by
      have hsub : Set.Icc (gridAng N j) (gridAng N (j + 1)) ⊆ Set.Icc (0 : ℝ) (π / 2) := by
        intro θ hθ
        have ha := (cell_grid_basic hN hj).2
        exact ⟨le_trans ha.1 hθ.1, le_trans hθ.2 ha.2⟩
      exact (continuousOn_dsgIth c s hAlt hcneg).mono hsub
    exact hcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hNpos : 0 < N := by omega
  have hsumint := intervalIntegral.sum_integral_adjacent_intervals
    (a := gridAng N) (n := N) (f := dsgIth c s) (μ := volume) hint
  rw [gridAng_zero N, gridAng_N hNpos] at hsumint
  constructor
  · dsimp only [IsSTotalBox]
    rw [qval_sum]
    calc
      ∑ j ∈ Finset.range N, qval (dsgICellLow N j cb Ab).1
          ≤ ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgIth c s θ :=
        Finset.sum_le_sum (fun j hj => hlow j (Finset.mem_range.mp hj))
      _ = ∫ θ in (0 : ℝ)..(π / 2), dsgIth c s θ := hsumint
  · dsimp only [IsSTotalBox]
    rw [qval_sum]
    calc
      (∫ θ in (0 : ℝ)..(π / 2), dsgIth c s θ) =
          ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgIth c s θ :=
        hsumint.symm
      _ ≤ ∑ j ∈ Finset.range N, qval (dsgICellHigh N j cb Ab).2 :=
        Finset.sum_le_sum (fun j hj => hhigh j (Finset.mem_range.mp hj))

lemma JsS_bounds {N : Nat} (hN : 2 ≤ N) {cb Ab Rb : QBox} {c s : ℝ}
    (hs : s ∈ Set.Icc sLo sHi) (hc : Sound cb c) (hA : Sound Ab (Abar s))
    (hR : Sound Rb (Rbar s)) (hc2 : c ≤ -2) (hcA : 1 ≤ c - Abar s) :
    qval (JsSTotalBox N cb Ab Rb).1 ≤ ∫ θ in (0 : ℝ)..(π / 2), dsgJth c s θ ∧
      (∫ θ in (0 : ℝ)..(π / 2), dsgJth c s θ) ≤ qval (JsSTotalBox N cb Ab Rb).2 := by
  have hAlt : Abar s < c := by linarith
  have hcneg : c < -1 := by linarith
  have hR1 : 1 < Rbar s := by linarith [Rbar_window_lower hs]
  have hlow : ∀ j < N, qval (dsgJCellLow N j cb Ab Rb).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgJth c s θ :=
    fun j hj => dsgJCell_lower_sound hN hj hs hc hA hR hc2 hcA
  have hhigh : ∀ j < N, (∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgJth c s θ) ≤
      qval (dsgJCellHigh N j cb Ab Rb).2 :=
    fun j hj => dsgJCell_upper_sound hN hj hs hc hA hR hc2 hcA
  have hint : ∀ j < N, IntervalIntegrable (dsgJth c s) volume
      (gridAng N j) (gridAng N (j + 1)) := by
    intro j hj
    have hab : gridAng N j ≤ gridAng N (j + 1) := by
      have h := (cell_grid_basic hN hj).1
      simpa [gridAng] using h
    have hcont : ContinuousOn (dsgJth c s) (Set.Icc (gridAng N j) (gridAng N (j + 1))) := by
      have hsub : Set.Icc (gridAng N j) (gridAng N (j + 1)) ⊆ Set.Icc (0 : ℝ) (π / 2) := by
        intro θ hθ
        have ha := (cell_grid_basic hN hj).2
        exact ⟨le_trans ha.1 hθ.1, le_trans hθ.2 ha.2⟩
      exact (continuousOn_dsgJth c s hAlt hcneg hR1).mono hsub
    exact hcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hNpos : 0 < N := by omega
  have hsumint := intervalIntegral.sum_integral_adjacent_intervals
    (a := gridAng N) (n := N) (f := dsgJth c s) (μ := volume) hint
  rw [gridAng_zero N, gridAng_N hNpos] at hsumint
  constructor
  · dsimp only [JsSTotalBox]
    rw [qval_sum]
    calc
      ∑ j ∈ Finset.range N, qval (dsgJCellLow N j cb Ab Rb).1
          ≤ ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgJth c s θ :=
        Finset.sum_le_sum (fun j hj => hlow j (Finset.mem_range.mp hj))
      _ = ∫ θ in (0 : ℝ)..(π / 2), dsgJth c s θ := hsumint
  · dsimp only [JsSTotalBox]
    rw [qval_sum]
    calc
      (∫ θ in (0 : ℝ)..(π / 2), dsgJth c s θ) =
          ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j + 1)), dsgJth c s θ :=
        hsumint.symm
      _ ≤ ∑ j ∈ Finset.range N, qval (dsgJCellHigh N j cb Ab Rb).2 :=
        Finset.sum_le_sum (fun j hj => hhigh j (Finset.mem_range.mp hj))

end CD005Interval
