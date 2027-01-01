import RootCertificates
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

lemma existsUnique_eq_zero_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Set.Icc a b, f' x < 0) (ha : 0 < f a) (hb : f b < 0) :
    ∃! c : ℝ, c ∈ Set.Icc a b ∧ f c = 0 := by
  have hcont : ContinuousOn f (Set.Icc a b) := by
    intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  have hstrict : StrictAntiOn f (Set.Icc a b) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hcont
    · intro x hx
      exact (hderiv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      exact hneg x (interior_subset hx)
  have hmem : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨hb.le, ha.le⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hab hcont hmem
  refine ⟨c, ⟨hc, hc0⟩, ?_⟩
  intro d hd
  apply hstrict.injOn hd.1 hc
  rw [hd.2, hc0]

lemma existsUnique_eq_zero_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < f' x) (ha : f a < 0) (hb : 0 < f b) :
    ∃! c : ℝ, c ∈ Set.Icc a b ∧ f c = 0 := by
  have hcont : ContinuousOn f (Set.Icc a b) := by
    intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn f (Set.Icc a b) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hcont
    · intro x hx
      exact (hderiv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      exact hpos x (interior_subset hx)
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨ha.le, hb.le⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab hcont hmem
  refine ⟨c, ⟨hc, hc0⟩, ?_⟩
  intro d hd
  apply hstrict.injOn hd.1 hc
  rw [hd.2, hc0]

lemma star_root_existsUnique :
    ∃! c : ℝ, c ∈ Set.Icc (-57.4) (-56.6) ∧ Nperiod c sLo = 0 := by
  apply existsUnique_eq_zero_of_hasDerivAt_neg (f' := fun c => Nderiv c sLo) (by norm_num)
  · intro x hx
    apply hasDerivAt_Nperiod x sLo
    · obtain ⟨_, hA, _, _⟩ := Abar_Rbar_sLo_bounds
      linarith [hx.1]
    · linarith [hx.2]
    · obtain ⟨_, _, hR, _⟩ := Abar_Rbar_sLo_bounds
      linarith
  · intro x hx
    exact starBracket_deriv_neg x hx
  · exact starLeft_pos
  · exact starRight_neg

lemma min_root_existsUnique :
    ∃! c : ℝ, c ∈ Set.Icc (-13.2) (-12.7) ∧ Nperiod c sLo = 0 := by
  apply existsUnique_eq_zero_of_hasDerivAt_pos (f' := fun c => Nderiv c sLo) (by norm_num)
  · intro x hx
    apply hasDerivAt_Nperiod x sLo
    · obtain ⟨_, hA, _, _⟩ := Abar_Rbar_sLo_bounds
      linarith [hx.1]
    · linarith [hx.2]
    · obtain ⟨_, _, hR, _⟩ := Abar_Rbar_sLo_bounds
      linarith
  · intro x hx
    exact minBracket_deriv_pos x hx
  · exact minLeft_neg
  · exact minRight_pos

end CD005Scalar
