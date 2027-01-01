import ExponentialLowerBound
import CondenserPotential
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- A degree-`<m-1` polynomial approximation to the model pole `1/(R-x)` on
`[-1,1]`, with a uniform polynomial bound on the left plate `[A,c]`. -/
def ModelPoleApprox (m : ℕ) (R A c : ℝ) (P : Polynomial ℝ) (ε M : ℝ) : Prop :=
  P.natDegree + 1 < m ∧ 0 ≤ ε ∧ 0 ≤ M ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(R - x)⁻¹ - P.eval x| ≤ ε) ∧
    (∀ x ∈ Set.Icc A c, |P.eval x| ≤ M)

/-- The exact finite inequality concluded by m4's
`one_le_pole_plate_certificate`, with `rR=Aprod/BR` and `rL=Aprod/BL`. -/
def PolePlateInequality (m : ℕ) (R A rR rL ε M : ℝ) : Prop :=
  1 ≤ (m : ℝ) * rR * ((R + 1) * ε) + (m : ℝ) * rL * (1 + (R - A) * M)

/-- The nodal data required by m4's finite model-pole certificate. -/
structure PolePlateNodes (m : ℕ) (A c R : ℝ) where
  v : Fin m → ℝ
  hv : Function.Injective v
  Psel : Fin m → Prop
  decPsel : DecidablePred Psel
  hRight : ∀ i, Psel i → v i ∈ Set.Icc (-1 : ℝ) 1
  hLeft : ∀ i, ¬ Psel i → v i ∈ Set.Icc A c
  Aprod : ℝ
  BR : ℝ
  BL : ℝ
  hBR : 0 < BR
  hBL : 0 < BL
  hA : 0 ≤ Aprod
  hnum : ∀ i, |∏ j ∈ Finset.univ.erase i, (R - v j)| ≤ Aprod
  hdenR : ∀ i, Psel i → BR ≤ |∏ j ∈ Finset.univ.erase i, (v i - v j)|
  hdenL : ∀ i, ¬ Psel i → BL ≤ |∏ j ∈ Finset.univ.erase i, (v i - v j)|

/-- Direct application of m4's theorem to `ModelPoleApprox`; no additional
certificate axiom or interface assumption is involved. -/
theorem polePlateInequality_of_nodes {m : ℕ} {A c R : ℝ}
    (nodes : PolePlateNodes m A c R) (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R)
    {P : Polynomial ℝ} {ε M : ℝ} (hP : ModelPoleApprox m R A c P ε M) :
    PolePlateInequality m R A (nodes.Aprod / nodes.BR)
      (nodes.Aprod / nodes.BL) ε M := by
  let _ := nodes.decPsel
  rcases hP with ⟨hdeg, hε0, hM0, hperr, hpbound⟩
  exact one_le_pole_plate_certificate hAc hc1 hR1 nodes.hv nodes.Psel
    nodes.hRight nodes.hLeft hdeg hε0 hM0 nodes.hBR nodes.hBL nodes.hA
    hperr hpbound nodes.hnum nodes.hdenR nodes.hdenL

/-- Uniform exponential lower bound for the model pole, with a strict margin.
Eventually in `m`, every approximation must either have right error greater
than `exp(-m(J+δ))` or left growth greater than `exp(m(I-J-δ))`. -/
theorem eventual_modelPole_lower_bound_of_strict_gap {R A c I J δ : ℝ}
    {rR rL : ℕ → ℝ}
    (hδ : 0 < δ) (hδI : δ < I - J)
    (hR1 : 0 ≤ R + 1) (hRA : 0 ≤ R - A)
    (hcert : ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m R A c P ε M →
        PolePlateInequality m R A (rR m) (rL m) ε M)
    (hrR : ∀ᶠ m : ℕ in atTop,
      rR m ≤ Real.exp ((m : ℝ) * (J + δ / 4)))
    (hrL : ∀ᶠ m : ℕ in atTop,
      rL m ≤ Real.exp ((m : ℝ) * (J - I + δ / 4))) :
    ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m R A c P ε M →
        Real.exp (-(m : ℝ) * (J + δ)) < ε ∨
          Real.exp ((m : ℝ) * ((I - J) - δ)) < M := by
  have ha : 0 < 3 * δ / 4 := by linarith
  have hb : 0 < (I - J) - δ / 4 := by linarith
  have hlarge : ∀ᶠ m : ℕ in atTop,
      ((R + 1) + (R - A)) * (m : ℝ) * Real.exp (-(3 * δ / 4) * (m : ℝ)) +
        (m : ℝ) * Real.exp (-((I - J) - δ / 4) * (m : ℝ)) < 1 := by
    have h := eventually_exp_terms_lt_one
      (K := (R + 1) + (R - A)) (L := 1) ha hb
    filter_upwards [h] with m hm
    simpa only [one_mul, mul_assoc] using hm
  filter_upwards [hlarge, hcert, hrR, hrL] with m hm hcertm hrRm hrLm
  intro P ε M hP
  rcases hP with ⟨hdeg, hε0, hM0, hperr, hpbound⟩
  by_contra hnot
  push Not at hnot
  have hbound := one_le_exp_decay_bound_of_strict_gap (m := m) hR1 hRA
    hε0 hM0 (hcertm P ε M ⟨hdeg, hε0, hM0, hperr, hpbound⟩)
    hrRm hrLm hnot.1 hnot.2
  exact (not_lt_of_ge hbound) hm

/-- Potential-spec specialization of the model-pole lower bound.  The abstract
potential rates are identified with m4's actual `Iint` and `Jint`; hence the
conclusion is the strict interior Pareto barrier for the two-interval
condenser, not merely an interface with unrelated scalar names. -/
theorem eventual_modelPole_lower_bound_of_potentialSpec {A c R δ : ℝ}
    {U : ℝ → ℝ} {Aprod BR BL : ℕ → ℝ}
    (hU : PotentialSpec A c R U)
    (hδ : 0 < δ) (hδI : δ < Iint A c - Jint A R c)
    (hcert : ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m R A c P ε M →
        PolePlateInequality m R A (Aprod m / BR m) (Aprod m / BL m) ε M)
    (hnum : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      Aprod m ≤ Real.exp ((m : ℝ) * (U R + η)))
    (hdenR : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      Real.exp ((m : ℝ) * (U 1 - η)) ≤ BR m)
    (hdenL : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      Real.exp ((m : ℝ) * (U c - η)) ≤ BL m) :
    ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m R A c P ε M →
        Real.exp (-(m : ℝ) * (Jint A R c + δ)) < ε ∨
          Real.exp ((m : ℝ) * ((Iint A c - Jint A R c) - δ)) < M := by
  have hJ := potential_R_sub_plate_right hU
  have hI0 := potential_plate_left_sub_plate_right hU
  have hneg : U (-1) = U 1 := hU.hplate_right (-1) (by constructor <;> norm_num)
  have hI : U c - U 1 = Iint A c := by linarith
  have hR1 : 0 ≤ R + 1 := by linarith [hU.hR1]
  have hRA : 0 ≤ R - A := by linarith [hU.hAc, hU.hc1, hU.hR1]
  have hδI' : δ < (U c - U 1) - (U R - U 1) := by linarith
  have hrR : ∀ᶠ m : ℕ in atTop,
      Aprod m / BR m ≤ Real.exp ((m : ℝ) * ((U R - U 1) + δ / 4)) := by
    exact eventually_div_le_exp_of_product_rates hnum hdenR (δ / 4) (by linarith)
  have hrL : ∀ᶠ m : ℕ in atTop,
      Aprod m / BL m ≤ Real.exp ((m : ℝ) *
        (((U R - U 1) - (U c - U 1)) + δ / 4)) := by
    have h := eventually_div_le_exp_of_product_rates hnum hdenL (δ / 4) (by linarith)
    filter_upwards [h] with m hm
    apply hm.trans_eq
    congr 1
    ring
  have hbase := eventual_modelPole_lower_bound_of_strict_gap
    (J := U R - U 1) (I := U c - U 1) hδ hδI' hR1 hRA hcert hrR hrL
  filter_upwards [hbase] with m hm
  intro P ε M hP
  have h := hm P ε M hP
  rw [hJ, hI] at h
  exact h

/-- A potential together with a node sequence and all three asymptotic inputs
needed by the model-pole lower bound. -/
structure PotentialNodeModel (A c R : ℝ) where
  U : ℝ → ℝ
  potential : PotentialSpec A c R U
  nodes : ∀ m : ℕ, PolePlateNodes m A c R
  hnum : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
    (nodes m).Aprod ≤ Real.exp ((m : ℝ) * (U R + η))
  hdenR : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
    Real.exp ((m : ℝ) * (U 1 - η)) ≤ (nodes m).BR
  hdenL : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
    Real.exp ((m : ℝ) * (U c - η)) ≤ (nodes m).BL

/-- Node-sequence form of the `PotentialSpec` lower bound.  The finite
certificate is generated from `PolePlateNodes` by m4 itself; the only analytic
inputs left as hypotheses are the exterior numerator and two nodal-denominator
asymptotics. -/
theorem eventual_modelPole_lower_bound_of_potentialSpec_nodes {A c R δ : ℝ}
    {U : ℝ → ℝ} (hU : PotentialSpec A c R U)
    (nodes : ∀ m : ℕ, PolePlateNodes m A c R)
    (hδ : 0 < δ) (hδI : δ < Iint A c - Jint A R c)
    (hnum : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      (nodes m).Aprod ≤ Real.exp ((m : ℝ) * (U R + η)))
    (hdenR : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      Real.exp ((m : ℝ) * (U 1 - η)) ≤ (nodes m).BR)
    (hdenL : ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      Real.exp ((m : ℝ) * (U c - η)) ≤ (nodes m).BL) :
    ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m R A c P ε M →
        Real.exp (-(m : ℝ) * (Jint A R c + δ)) < ε ∨
          Real.exp ((m : ℝ) * ((Iint A c - Jint A R c) - δ)) < M := by
  apply eventual_modelPole_lower_bound_of_potentialSpec hU hδ hδI ?_ hnum hdenR hdenL
  filter_upwards with m
  intro P ε M hP
  exact polePlateInequality_of_nodes (nodes m) hU.hAc hU.hc1 hU.hR1 hP

/-- Packaged form of the model-pole lower bound. -/
theorem eventual_modelPole_lower_bound_of_potentialNodeModel {A c R δ : ℝ}
    (model : PotentialNodeModel A c R)
    (hδ : 0 < δ) (hδI : δ < Iint A c - Jint A R c) :
    ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m R A c P ε M →
        Real.exp (-(m : ℝ) * (Jint A R c + δ)) < ε ∨
          Real.exp ((m : ℝ) * ((Iint A c - Jint A R c) - δ)) < M := by
  exact eventual_modelPole_lower_bound_of_potentialSpec_nodes model.potential
    model.nodes hδ hδI model.hnum model.hdenR model.hdenL

/-- Margin form of the model-pole lower bound, including the zero-growth
boundary consequence.  If `J < β` and `0 < I-J`, every sufficiently high-degree
approximation has error `> exp(-mβ)` or left bound `M > 1`. -/
theorem eventual_modelPole_exclusion_of_margin {A c R J I β : ℝ}
    (hI : Iint A c = I) (hJ : Jint A R c = J)
    (hJβ : J < β) (hgamma : 0 < I - J)
    (model : PotentialNodeModel A c R) :
    ∀ᶠ m : ℕ in atTop, ∀ (P : Polynomial ℝ) (ε M : ℝ),
      ModelPoleApprox m R A c P ε M →
        Real.exp (-(m : ℝ) * β) < ε ∨ 1 < M := by
  let δ := min ((β - J) / 2) ((I - J) / 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (by linarith)
  have hδI : δ < I - J := by
    have hle : δ ≤ (I - J) / 2 := min_le_right _ _
    dsimp [δ] at hle ⊢
    linarith
  have hJδ : J + δ ≤ β := by
    have hle : δ ≤ (β - J) / 2 := min_le_left _ _
    dsimp [δ] at hle ⊢
    linarith
  have hδI' : δ < Iint A c - Jint A R c := by
    rw [hI, hJ]
    exact hδI
  have hbase := eventual_modelPole_lower_bound_of_potentialNodeModel model hδ hδI'
  rw [hI, hJ] at hbase
  filter_upwards [hbase] with m hm
  intro P ε M hP
  have h := hm P ε M hP
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hfirst : Real.exp (-(m : ℝ) * β) ≤ Real.exp (-(m : ℝ) * (J + δ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hJδ hm0]
  have hsecond : (1 : ℝ) ≤ Real.exp ((m : ℝ) * ((I - J) - δ)) := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    apply mul_nonneg hm0
    have hle : δ ≤ (I - J) / 2 := min_le_right _ _
    dsimp [δ] at hle ⊢
    linarith
  exact h.imp (fun h => hfirst.trans_lt h) (fun h => hsecond.trans_lt h)

end CD005Condenser

#print axioms CD005Condenser.polePlateInequality_of_nodes
#print axioms CD005Condenser.eventual_modelPole_lower_bound_of_strict_gap
#print axioms CD005Condenser.eventual_modelPole_lower_bound_of_potentialSpec
#print axioms CD005Condenser.eventual_modelPole_lower_bound_of_potentialSpec_nodes
#print axioms CD005Condenser.eventual_modelPole_lower_bound_of_potentialNodeModel
#print axioms CD005Condenser.eventual_modelPole_exclusion_of_margin
