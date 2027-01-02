import CondenserLowerBound
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- Polynomial factors do not spoil a negative exponential rate along `ℕ`. -/
lemma tendsto_nat_mul_exp_neg (a : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => (m : ℝ) * Real.exp (-a * (m : ℝ))) atTop (𝓝 0) := by
  have hn : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hscaled : Tendsto (fun m : ℕ => a * (m : ℝ)) atTop atTop :=
    hn.const_mul_atTop ha
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscaled
  have h' := h.const_mul a⁻¹
  have heq : (fun m : ℕ => (m : ℝ) * Real.exp (-a * (m : ℝ))) =
      (fun m : ℕ => a⁻¹ * ((a * (m : ℝ)) ^ 1 * Real.exp (-(a * (m : ℝ))))) := by
    funext m
    rw [pow_one]
    field_simp
  rw [heq]
  simpa only [Function.comp_apply, mul_zero] using h'

/-- Eventually, two polynomial-times-exponential terms are smaller than one. -/
lemma eventually_exp_terms_lt_one {a b K L : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop,
      K * (m : ℝ) * Real.exp (-a * (m : ℝ)) +
        L * (m : ℝ) * Real.exp (-b * (m : ℝ)) < 1 := by
  have hKa : Tendsto (fun m : ℕ => K * ((m : ℝ) * Real.exp (-a * (m : ℝ))))
      atTop (𝓝 (K * 0)) := (tendsto_nat_mul_exp_neg a ha).const_mul K
  have hLb : Tendsto (fun m : ℕ => L * ((m : ℝ) * Real.exp (-b * (m : ℝ))))
      atTop (𝓝 (L * 0)) := (tendsto_nat_mul_exp_neg b hb).const_mul L
  have hsum := hKa.add hLb
  simp only [mul_zero, add_zero] at hsum
  simpa only [mul_assoc] using (tendsto_order.1 hsum).2 _ zero_lt_one

/-- Division of separate exponential upper/lower bounds. -/
lemma div_le_exp_sub_of_exp_bounds {a b x y : ℝ}
    (ha : a ≤ Real.exp x) (hb : Real.exp y ≤ b) :
    a / b ≤ Real.exp (x - y) := by
  calc
    a / b ≤ Real.exp x / Real.exp y := div_le_div₀ (Real.exp_nonneg x) ha (Real.exp_pos y) hb
    _ = Real.exp (x - y) := (Real.exp_sub x y).symm

/-- Nodal-product form: a numerator with rate `u` and a denominator with rate
`v` gives a ratio with rate `u-v`; half of the requested slack is allocated to
each product. -/
lemma div_le_exp_of_product_rates {a b D u v η : ℝ}
    (ha : a ≤ Real.exp (D * (u + η / 2)))
    (hb : Real.exp (D * (v - η / 2)) ≤ b) :
    a / b ≤ Real.exp (D * ((u - v) + η)) := by
  apply (div_le_exp_sub_of_exp_bounds ha hb).trans_eq
  congr 1
  ring

/-- Eventual sequential form of `div_le_exp_of_product_rates`. -/
lemma eventually_div_le_exp_of_product_rates {a b : ℕ → ℝ} {u v : ℝ}
    (ha : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      a m ≤ Real.exp ((m : ℝ) * (u + η)))
    (hb : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      Real.exp ((m : ℝ) * (v - η)) ≤ b m) :
    ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      a m / b m ≤ Real.exp ((m : ℝ) * ((u - v) + η)) := by
  intro η hη
  filter_upwards [ha (η / 2) (by linarith), hb (η / 2) (by linarith)] with m ham hbm
  exact div_le_exp_of_product_rates ham hbm

/-- Finite-`m` consequence of the two-plate certificate with a strict exponential
margin.  Here `rR` and `rL` are the numerator/denominator product ratios,
`γ = I - J`, and the approximation and left-plate bounds have margins `δ`.
The conclusion isolates the two decaying terms; no limit or potential object is
needed for this algebraic step. -/
theorem one_le_exp_decay_bound_of_strict_gap {m : ℕ} {R A I J δ : ℝ}
    {rR rL ε M : ℝ}
    (hR1 : 0 ≤ R + 1) (hRA : 0 ≤ R - A)
    (hε0 : 0 ≤ ε) (hM0 : 0 ≤ M)
    (hcert : 1 ≤ (m : ℝ) * rR * ((R + 1) * ε) +
      (m : ℝ) * rL * (1 + (R - A) * M))
    (hrR : rR ≤ Real.exp ((m : ℝ) * (J + δ / 4)))
    (hrL : rL ≤ Real.exp ((m : ℝ) * (J - I + δ / 4)))
    (hε : ε ≤ Real.exp (-(m : ℝ) * (J + δ)))
    (hM : M ≤ Real.exp ((m : ℝ) * ((I - J) - δ))) :
    1 ≤ ((R + 1) + (R - A)) * (m : ℝ) *
        Real.exp (-(3 * δ / 4) * (m : ℝ)) +
      (m : ℝ) * Real.exp (-((I - J) - δ / 4) * (m : ℝ)) := by
  have hright : rR * ε ≤ Real.exp (-(3 * δ / 4) * (m : ℝ)) := by
    calc
      rR * ε ≤ Real.exp ((m : ℝ) * (J + δ / 4)) *
          Real.exp (-(m : ℝ) * (J + δ)) :=
        mul_le_mul hrR hε hε0 (Real.exp_nonneg _)
      _ = Real.exp (-(3 * δ / 4) * (m : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hleft : rL ≤ Real.exp (-((I - J) - δ / 4) * (m : ℝ)) := by
    apply hrL.trans
    apply le_of_eq
    congr 1
    ring
  have hleftM : rL * M ≤ Real.exp (-(3 * δ / 4) * (m : ℝ)) := by
    calc
      rL * M ≤ Real.exp ((m : ℝ) * (J - I + δ / 4)) *
          Real.exp ((m : ℝ) * ((I - J) - δ)) :=
        mul_le_mul hrL hM hM0 (Real.exp_nonneg _)
      _ = Real.exp (-(3 * δ / 4) * (m : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hfirst : (m : ℝ) * rR * ((R + 1) * ε) ≤
      (R + 1) * (m : ℝ) * Real.exp (-(3 * δ / 4) * (m : ℝ)) := by
    calc
      (m : ℝ) * rR * ((R + 1) * ε) =
          (R + 1) * (m : ℝ) * (rR * ε) := by ring
      _ ≤ (R + 1) * (m : ℝ) * Real.exp (-(3 * δ / 4) * (m : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hright (mul_nonneg hR1 hm)
  have hsecond : (m : ℝ) * rL * (1 + (R - A) * M) ≤
      (m : ℝ) * Real.exp (-((I - J) - δ / 4) * (m : ℝ)) +
        (R - A) * (m : ℝ) * Real.exp (-(3 * δ / 4) * (m : ℝ)) := by
    have h1 : (m : ℝ) * rL ≤
        (m : ℝ) * Real.exp (-((I - J) - δ / 4) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hleft hm
    have h2 : (m : ℝ) * rL * ((R - A) * M) ≤
        (R - A) * (m : ℝ) * Real.exp (-(3 * δ / 4) * (m : ℝ)) := by
      calc
        (m : ℝ) * rL * ((R - A) * M) =
            (R - A) * (m : ℝ) * (rL * M) := by ring
        _ ≤ (R - A) * (m : ℝ) * Real.exp (-(3 * δ / 4) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hleftM (mul_nonneg hRA hm)
    nlinarith
  calc
    1 ≤ (m : ℝ) * rR * ((R + 1) * ε) +
        (m : ℝ) * rL * (1 + (R - A) * M) := hcert
    _ ≤ ((R + 1) + (R - A)) * (m : ℝ) *
          Real.exp (-(3 * δ / 4) * (m : ℝ)) +
        (m : ℝ) * Real.exp (-((I - J) - δ / 4) * (m : ℝ)) := by
      nlinarith

/-- The strict-gap form of the two-plate lower bound.  If `0 < δ < I-J`, then
the finite certificate is incompatible, for every sufficiently large `m`, with
right error exponent `J+δ`, left growth exponent at most `I-J-δ`, and the
stated nodal-ratio upper bounds with slack `δ/4`.  This is the non-boundary
implication used by the interior (`c*`) condenser branch. -/
theorem eventually_not_certificate_of_strict_gap {R A I J δ : ℝ}
    {rR rL ε M : ℕ → ℝ}
    (hδ : 0 < δ) (hδI : δ < I - J)
    (hR1 : 0 ≤ R + 1) (hRA : 0 ≤ R - A)
    (hε0 : ∀ m : ℕ, 0 ≤ ε m) (hM0 : ∀ m : ℕ, 0 ≤ M m)
    (hcert : ∀ᶠ m : ℕ in atTop, 1 ≤ (m : ℝ) * rR m * ((R + 1) * ε m) +
      (m : ℝ) * rL m * (1 + (R - A) * M m))
    (hrR : ∀ᶠ m : ℕ in atTop,
      rR m ≤ Real.exp ((m : ℝ) * (J + δ / 4)))
    (hrL : ∀ᶠ m : ℕ in atTop,
      rL m ≤ Real.exp ((m : ℝ) * (J - I + δ / 4)))
    (hε : ∀ᶠ m : ℕ in atTop,
      ε m ≤ Real.exp (-(m : ℝ) * (J + δ)))
    (hM : ∀ᶠ m : ℕ in atTop,
      M m ≤ Real.exp ((m : ℝ) * ((I - J) - δ))) : False := by
  have ha : 0 < 3 * δ / 4 := by linarith
  have hb : 0 < (I - J) - δ / 4 := by linarith
  have hlarge := eventually_exp_terms_lt_one
    (K := (R + 1) + (R - A)) (L := 1) ha hb
  have hfalse : ∀ᶠ _m : ℕ in atTop, False := by
    filter_upwards [hlarge, hcert, hrR, hrL, hε, hM] with m hm hcertm hrRm hrLm hεm hMm
    have hbound := one_le_exp_decay_bound_of_strict_gap (m := m) hR1 hRA
      (hε0 m) (hM0 m) hcertm hrRm hrLm hεm hMm
    have heq : ((R + 1) + (R - A)) * (m : ℝ) *
          Real.exp (-(3 * δ / 4) * (m : ℝ)) +
        (m : ℝ) * Real.exp (-((I - J) - δ / 4) * (m : ℝ)) =
        ((R + 1) + (R - A)) * (m : ℝ) *
          Real.exp (-(3 * δ / 4) * (m : ℝ)) +
        1 * (m : ℝ) * Real.exp (-((I - J) - δ / 4) * (m : ℝ)) := by ring
    rw [heq] at hbound
    exact (not_lt_of_ge hbound) hm
  obtain ⟨m, hm⟩ := hfalse.exists
  exact hm

/-- Sharp strict tradeoff for the interior two-plate regime.  If the nodal
ratios have the potential exponents `J` and `J-I` with arbitrarily small
additive slack, no eventual certificate can have approximation exponent
`β > J` and left-plate growth exponent `γ < I-J` simultaneously.

The hypothesis `J < I` is essential: this theorem deliberately makes no claim
at the zero-growth boundary `I = J`, where the constant left-plate summand in
the finite Lagrange certificate does not decay. -/
theorem not_certificate_of_beyond_pareto_exponents {R A I J β γ : ℝ}
    {rR rL ε M : ℕ → ℝ}
    (hIJ : J < I) (hβ : J < β) (hγ : γ < I - J)
    (hR1 : 0 ≤ R + 1) (hRA : 0 ≤ R - A)
    (hε0 : ∀ m : ℕ, 0 ≤ ε m) (hM0 : ∀ m : ℕ, 0 ≤ M m)
    (hcert : ∀ᶠ m : ℕ in atTop, 1 ≤ (m : ℝ) * rR m * ((R + 1) * ε m) +
      (m : ℝ) * rL m * (1 + (R - A) * M m))
    (hnodalR : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      rR m ≤ Real.exp ((m : ℝ) * (J + η)))
    (hnodalL : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      rL m ≤ Real.exp ((m : ℝ) * (J - I + η)))
    (hε : ∀ m : ℕ, ε m ≤ Real.exp (-(m : ℝ) * β))
    (hM : ∀ m : ℕ, M m ≤ Real.exp ((m : ℝ) * γ)) : False := by
  let δ := min ((β - J) / 2) (min ((I - J - γ) / 2) ((I - J) / 2))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδI : δ < I - J := by
    have hle : δ ≤ (I - J) / 2 := by
      exact (min_le_right _ _).trans (min_le_right _ _)
    dsimp [δ] at hle ⊢
    linarith
  have hJδ : J + δ ≤ β := by
    have hle : δ ≤ (β - J) / 2 := min_le_left _ _
    dsimp [δ] at hle ⊢
    linarith
  have hγδ : γ ≤ I - J - δ := by
    have hle : δ ≤ (I - J - γ) / 2 := by
      exact (min_le_right _ _).trans (min_le_left _ _)
    dsimp [δ] at hle ⊢
    linarith
  apply eventually_not_certificate_of_strict_gap (δ := δ) hδ hδI hR1 hRA
    hε0 hM0 hcert (hnodalR (δ / 4) (by linarith)) (hnodalL (δ / 4) (by linarith))
  · filter_upwards with m
    apply (hε m).trans
    apply Real.exp_le_exp.mpr
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [mul_le_mul_of_nonneg_left hJδ hm]
  · filter_upwards with m
    apply (hM m).trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hγδ (Nat.cast_nonneg m)

/-- Potential-coordinate interface for the strict interior lower bound.
`Aprod` bounds the exterior numerator products, while `BR` and `BL` bound the
nodal derivative products on the right and left plates.  Their separate
potential asymptotics imply the required ratio asymptotics automatically.

Since `U R - U right = J` and `U left - U right = I`, the hypotheses
`UR < ULeft`, `UR - URight < β`, and `γ < ULeft - UR` are respectively
`J < I`, `J < β`, and `γ < I-J`. -/
theorem not_certificate_of_potential_exponents {R A UR URight ULeft β γ : ℝ}
    {Aprod BR BL ε M : ℕ → ℝ}
    (hUR : UR < ULeft) (hβ : UR - URight < β) (hγ : γ < ULeft - UR)
    (hR1 : 0 ≤ R + 1) (hRA : 0 ≤ R - A)
    (hε0 : ∀ m : ℕ, 0 ≤ ε m) (hM0 : ∀ m : ℕ, 0 ≤ M m)
    (hcert : ∀ᶠ m : ℕ in atTop,
      1 ≤ (m : ℝ) * (Aprod m / BR m) * ((R + 1) * ε m) +
        (m : ℝ) * (Aprod m / BL m) * (1 + (R - A) * M m))
    (hnum : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      Aprod m ≤ Real.exp ((m : ℝ) * (UR + η)))
    (hdenR : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      Real.exp ((m : ℝ) * (URight - η)) ≤ BR m)
    (hdenL : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      Real.exp ((m : ℝ) * (ULeft - η)) ≤ BL m)
    (hε : ∀ m : ℕ, ε m ≤ Real.exp (-(m : ℝ) * β))
    (hM : ∀ m : ℕ, M m ≤ Real.exp ((m : ℝ) * γ)) : False := by
  apply not_certificate_of_beyond_pareto_exponents
    (J := UR - URight) (I := ULeft - URight) (β := β) (γ := γ)
    (by linarith) hβ (by linarith)
    hR1 hRA hε0 hM0 hcert
  · intro η hη
    exact eventually_div_le_exp_of_product_rates hnum hdenR η hη
  · intro η hη
    have h := eventually_div_le_exp_of_product_rates hnum hdenL η hη
    filter_upwards [h] with m hm
    apply hm.trans_eq
    congr 1
    ring
  · exact hε
  · exact hM

/-- Abstract obstruction at the zero-growth boundary `I = J`.  Even with zero
left-plate growth (`M = 1`) and arbitrarily fast right error decay, all the
finite-certificate and nodal-rate hypotheses can hold.  This is not a polynomial
construction and does not contradict potential theory; it shows that an extra
exterior/two-constant input is logically necessary to extract the sharp bound
from these estimates. -/
theorem zero_growth_boundary_has_abstract_certificate_model (J β : ℝ) :
    ∃ rR rL ε M : ℕ → ℝ,
      (∀ m : ℕ, 0 ≤ ε m) ∧ (∀ m : ℕ, 0 ≤ M m) ∧
      (∀ᶠ m : ℕ in atTop,
        1 ≤ (m : ℝ) * rR m * (3 * ε m) + (m : ℝ) * rL m * (1 + 4 * M m)) ∧
      (∀ η > 0, ∀ᶠ m : ℕ in atTop,
        rR m ≤ Real.exp ((m : ℝ) * (J + η))) ∧
      (∀ η > 0, ∀ᶠ m : ℕ in atTop,
        rL m ≤ Real.exp ((m : ℝ) * (0 + η))) ∧
      (∀ m : ℕ, ε m ≤ Real.exp (-(m : ℝ) * β)) ∧
      (∀ m : ℕ, M m ≤ Real.exp ((m : ℝ) * 0)) := by
  let rR : ℕ → ℝ := fun m => Real.exp ((m : ℝ) * J)
  let rL : ℕ → ℝ := fun _ => 1
  let ε : ℕ → ℝ := fun m => Real.exp (-(m : ℝ) * β)
  let M : ℕ → ℝ := fun _ => 1
  refine ⟨rR, rL, ε, M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    exact Real.exp_nonneg _
  · intro m
    dsimp [M]
    norm_num
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hfirst : 0 ≤ (m : ℝ) * rR m * (3 * ε m) := by
      dsimp [rR, ε]
      positivity
    dsimp [rL, M]
    nlinarith
  · intro η hη
    filter_upwards with m
    dsimp [rR]
    apply Real.exp_le_exp.mpr
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [mul_nonneg hm hη.le]
  · intro η hη
    filter_upwards with m
    dsimp [rL]
    apply Real.one_le_exp
    exact mul_nonneg (Nat.cast_nonneg m) (by simpa using hη.le)
  · intro m
    exact le_rfl
  · intro m
    simp [M]

/-- Scalar consequence of the exterior two-constant theorem at `I = J`.
Here `G` is the exterior Green value and `ω` the harmonic measure of the left
plate, so `J = G + J*ω` when `I = J`.  Only `ω < 1` is needed for the
algebra.  The asymptotic two-constant input is allowed an arbitrary additive
error `η`.  Choosing half the strict margin
proves that no exponent `β > J` is compatible with zero left-plate growth. -/
theorem zero_growth_exponent_barrier_of_two_constant {G J β ω : ℝ}
    (hω1 : ω < 1)
    (hrel : J = G + J * ω) (hβ : J < β)
    (htwo : ∀ η > 0, 0 ≤ G - β + β * ω + η) : False := by
  let η := (β - J) * (1 - ω) / 2
  have hmargin : 0 < (β - J) * (1 - ω) :=
    mul_pos (sub_pos.mpr hβ) (sub_pos.mpr hω1)
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have h := htwo η hη
  have hG : G = J * (1 - ω) := by linarith
  rw [hG] at h
  have heq : J * (1 - ω) - β + β * ω + η = -(β - J) * (1 - ω) / 2 := by
    dsimp [η]
    ring
  rw [heq] at h
  have hneg : 0 < (β - J) * (1 - ω) / 2 := by positivity
  linarith

end CD005Condenser

#print axioms CD005Condenser.tendsto_nat_mul_exp_neg
#print axioms CD005Condenser.eventually_exp_terms_lt_one
#print axioms CD005Condenser.div_le_exp_sub_of_exp_bounds
#print axioms CD005Condenser.div_le_exp_of_product_rates
#print axioms CD005Condenser.eventually_div_le_exp_of_product_rates
#print axioms CD005Condenser.one_le_exp_decay_bound_of_strict_gap
#print axioms CD005Condenser.eventually_not_certificate_of_strict_gap
#print axioms CD005Condenser.not_certificate_of_beyond_pareto_exponents
#print axioms CD005Condenser.not_certificate_of_potential_exponents
#print axioms CD005Condenser.zero_growth_boundary_has_abstract_certificate_model
#print axioms CD005Condenser.zero_growth_exponent_barrier_of_two_constant
