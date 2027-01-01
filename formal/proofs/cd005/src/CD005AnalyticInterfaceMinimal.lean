import ResearchTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5

namespace CD005Scalar

/-- The normalized sample allocation at which one exponential branch peaks. -/
def branchX (I : ℝ) : ℝ := Real.sqrt (2 * Real.log 2 / I)

/-- The exponential decay rate at the peak of one branch. -/
def branchPeak (I J : ℝ) : ℝ := J * branchX I / 2

/-- The exact scalar budget envelope for one approximation branch. -/
def branchE (I J x : ℝ) : ℝ :=
  min (J * x / 2) (Real.log 2 / x - (I - J) * x / 2)

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma branchX_pos {I : ℝ} (hI : 0 < I) : 0 < branchX I := by
  unfold branchX
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) log_two_pos) hI)

lemma branchX_sq {I : ℝ} (hI : 0 < I) :
    (branchX I) ^ 2 = 2 * Real.log 2 / I := by
  unfold branchX
  rw [Real.sq_sqrt]
  positivity

lemma log_two_eq {I : ℝ} (hI : 0 < I) :
    Real.log 2 = I * (branchX I) ^ 2 / 2 := by
  have h := branchX_sq hI
  field_simp [hI.ne'] at h ⊢
  nlinarith

lemma branchPeak_pos {I J : ℝ} (hI : 0 < I) (hJ : 0 < J) :
    0 < branchPeak I J := by
  unfold branchPeak
  exact div_pos (mul_pos hJ (branchX_pos hI)) (by norm_num)

lemma branchE_self {I J : ℝ} (hI : 0 < I) :
    branchE I J (branchX I) = branchPeak I J := by
  have hX := (branchX_pos hI).ne'
  have hL := log_two_eq hI
  have hterm : Real.log 2 / branchX I - (I - J) * branchX I / 2 =
      J * branchX I / 2 := by
    rw [hL]
    field_simp [hX]
    ring
  simp only [branchE, branchPeak, hterm, min_self]

lemma peak_sub_second {I J x : ℝ} (hI : 0 < I) (hx : 0 < x) :
    branchPeak I J - (Real.log 2 / x - (I - J) * x / 2) =
      (x - branchX I) / 2 * (I * branchX I / x + (I - J)) := by
  have hX := (branchX_pos hI).ne'
  have hL := log_two_eq hI
  rw [hL]
  unfold branchPeak
  field_simp [hX, hx.ne']
  ring

/-- A quantitative strict-gap lemma for the scalar budget envelope.
    The two bounds are the exact linear localization rates on the two sides
    of the peak; the hypothesis `η < I * X / 4` handles the reciprocal tail. -/
lemma branch_localization {I J x η : ℝ} (hI : 0 < I) (hJ : 0 < J)
    (hγ : 0 ≤ I - J) (hx : 0 < x) (hη : 0 < η)
    (hηsmall : η < I * branchX I / 4)
    (hE : branchPeak I J - η ≤ branchE I J x) :
    branchX I - 2 * η / J ≤ x ∧ x ≤ branchX I + 4 * η / I := by
  have hX : 0 < branchX I := branchX_pos hI
  have hD : branchPeak I J - branchE I J x ≤ η := by linarith
  have hfirst : branchPeak I J - J * x / 2 ≤ η := by
    have hmin : branchE I J x ≤ J * x / 2 := by
      exact min_le_left _ _
    linarith
  have hsecond : branchPeak I J -
      (Real.log 2 / x - (I - J) * x / 2) ≤ η := by
    have hmin : branchE I J x ≤ Real.log 2 / x - (I - J) * x / 2 := by
      exact min_le_right _ _
    linarith
  have hlow : J * (branchX I - x) / 2 ≤ η := by
    by_cases hxx : x ≤ branchX I
    · unfold branchPeak at hfirst
      nlinarith
    · have hXx : branchX I ≤ x := le_of_not_ge hxx
      have hnonpos : J * (branchX I - x) / 2 ≤ 0 := by
        have : branchX I - x ≤ 0 := by linarith
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hJ.le this) (by norm_num)
      linarith
  have hlower : branchX I - 2 * η / J ≤ x := by
    have hdiv : branchX I - x ≤ 2 * η / J := by
      apply (le_div_iff₀ hJ).2
      nlinarith [hlow]
    linarith
  refine ⟨hlower, ?_⟩
  by_cases hxx : x ≤ branchX I
  · have : 0 ≤ 4 * η / I := by positivity
    linarith
  · have hXx : branchX I ≤ x := le_of_not_ge hxx
    rw [peak_sub_second hI hx] at hsecond
    have hDmult : (x - branchX I) * (I * branchX I + (I - J) * x) ≤ η * (2 * x) := by
      have hpos : 0 < 2 * x := by positivity
      apply (div_le_iff₀ hpos).mp
      convert hsecond using 1
      field_simp [hx.ne']
    by_cases h2x : 2 * branchX I ≤ x
    · have hdx : x / 2 ≤ x - branchX I := by linarith
      have hIX : 0 ≤ I * branchX I := mul_nonneg hI.le hX.le
      have hfirst' : I * branchX I * (x / 2) ≤
          I * branchX I * (x - branchX I) :=
        mul_le_mul_of_nonneg_left hdx hIX
      have hγ' : 0 ≤ (I - J) * x * (x - branchX I) := by
        exact mul_nonneg (mul_nonneg hγ hx.le) (by linarith)
      have hleft : I * branchX I * (x / 2) ≤
          (x - branchX I) * (I * branchX I + (I - J) * x) := by
        nlinarith [hfirst', hγ']
      have hcontra : I * branchX I / 4 ≤ η := by
        apply (mul_le_mul_iff_left₀ (show 0 < 2 * x by positivity)).mp
        calc
          (I * branchX I / 4) * (2 * x) = I * branchX I * (x / 2) := by ring
          _ ≤ (x - branchX I) * (I * branchX I + (I - J) * x) := hleft
          _ ≤ η * (2 * x) := hDmult
      linarith
    · have hx2 : x < 2 * branchX I := lt_of_not_ge h2x
      have hdx0 : 0 ≤ x - branchX I := by linarith
      have hxX : x / 2 ≤ branchX I := by linarith
      have hfirst' : (I * x / 2) * (x - branchX I) ≤
          (I * branchX I) * (x - branchX I) := by
        apply mul_le_mul_of_nonneg_right _ hdx0
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hxX hI.le
      have hγ' : 0 ≤ (x - branchX I) * ((I - J) * x) := by
        exact mul_nonneg hdx0 (mul_nonneg hγ hx.le)
      have hleft : (I * x / 2) * (x - branchX I) ≤
          (x - branchX I) * (I * branchX I + (I - J) * x) := by
        nlinarith [hfirst', hγ']
      have hcomb : (I * x / 2) * (x - branchX I) ≤ 2 * η * x := by
        calc
          (I * x / 2) * (x - branchX I) ≤
              (x - branchX I) * (I * branchX I + (I - J) * x) := hleft
          _ ≤ η * (2 * x) := hDmult
          _ = 2 * η * x := by ring
      have hupper : x - branchX I ≤ 4 * η / I := by
        apply (le_div_iff₀ hI).2
        apply (mul_le_mul_iff_left₀ hx).mp
        calc
          (x - branchX I) * I * x = 2 * ((I * x / 2) * (x - branchX I)) := by ring
          _ ≤ 2 * (2 * η * x) := mul_le_mul_of_nonneg_left hcomb (by norm_num)
          _ = 4 * η * x := by ring
      linarith

lemma branch_localization_abs {I J x η : ℝ} (hI : 0 < I) (hJ : 0 < J)
    (hγ : 0 ≤ I - J) (hx : 0 < x) (hη : 0 < η)
    (hηsmall : η < I * branchX I / 4)
    (hE : branchPeak I J - η ≤ branchE I J x) :
    |branchX I - x| ≤ 2 * η / J + 4 * η / I := by
  rcases branch_localization hI hJ hγ hx hη hηsmall hE with ⟨hl, hu⟩
  have hJ' : 0 ≤ 2 * η / J := by positivity
  have hI' : 0 ≤ 4 * η / I := by positivity
  rw [abs_le]
  constructor <;> linarith


/-- A uniform exponential model on one side of the candidate threshold.
The first conjunct supplies one good allowed competitor.  The second is a
lower bound for every optimal plan.  No basin hypothesis is hidden here. -/
def GlobalLogModel (t : RT5.Candidate) (left : Bool) (I J : ℝ) : Prop :=
  RT5.near t left (fun η s C =>
    (∃ v : Plan, allowed C v ∧ 0 < radius s v ∧
      Real.log (radius s v) ≤
        -Real.sqrt C * (branchPeak I J - η) + η * Real.sqrt C) ∧
    ∀ p : Plan, optimal s C p → 0 < radius s p ∧
      -Real.sqrt C * branchE I J (RT5.x C p) - η * Real.sqrt C ≤
        Real.log (radius s p))


end CD005Scalar

namespace CD005Gap

/-- A one-sided uniform exponential model for an arbitrary global envelope.
The additive logarithmic error is `η * sqrt C` on both sides. -/
def GapLogModel (t : Candidate) (left : Bool) (E : ℝ → ℝ) (P : ℝ) : Prop :=
  near t left (fun η s C =>
    (∃ v : Plan, allowed C v ∧ 0 < radius s v ∧
      Real.log (radius s v) ≤ -Real.sqrt C * (P - η) + η * Real.sqrt C) ∧
    ∀ p : Plan, optimal s C p → 0 < radius s p ∧
      -Real.sqrt C * E (x C p) - η * Real.sqrt C ≤ Real.log (radius s p))

/-- The finite scalar gap needed on each side.  The factor three is exactly
`η₀ + 2κ/L` after taking `η₀ = η` and `κ = η*L`. -/
def Separation (E : ℝ → ℝ) (P r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ x : ℝ, 0 < x → P - 3 * η ≤ E x → |x - r| < ε

lemma x_pos {C : ℕ} (hC : 0 < C) (p : Plan) : 0 < x C p := by
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hs : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC'
  have hp : (0 : ℝ) < samples p := by
    exact_mod_cast (show 0 < samples p by simp [samples])
  exact div_pos hp hs

lemma near_localize_of_gapLogModel {t : Candidate} {left : Bool}
    {E : ℝ → ℝ} {P r : ℝ} (hsep : Separation E P r)
    (hM : GapLogModel t left E P) :
    near t left (fun ε s C => ∀ p : Plan, optimal s C p → |x C p - r| < ε) := by
  intro ε hε
  rcases hsep ε hε with ⟨η, hη, hsep'⟩
  rcases hM η hη with ⟨δ, hδ, hM'⟩
  refine ⟨δ, hδ, ?_⟩
  intro s hs0 hs8 hside hdist
  rcases hM' s hs0 hs8 hside hdist with ⟨C₀, hC₀, hMC⟩
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC p hp
  have hCpos : 0 < C := hC₀.trans_le hC
  have hCreal : (0 : ℝ) < C := by exact_mod_cast hCpos
  have hsqrt : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCreal
  rcases hMC C hC with ⟨⟨v, hv, hRv, hupper⟩, hlowerAll⟩
  rcases hlowerAll p hp with ⟨hRp, hlower⟩
  have hlog : Real.log (radius s p) ≤ Real.log (radius s v) :=
    (Real.log_le_log_iff hRp hRv).mpr (hp.2 v hv)
  have hchain := hlower.trans (hlog.trans hupper)
  have hE : P - 3 * η ≤ E (x C p) := by
    by_contra hn
    have hpos : 0 < P - 3 * η - E (x C p) := by linarith
    have hm := mul_pos hsqrt hpos
    nlinarith [hchain]
  exact hsep' (x C p) (x_pos hCpos p) hE

/-- For a fixed bit budget there are only finitely many allowed plans. -/
lemma finite_allowed (C : ℕ) : {p : Plan | allowed C p}.Finite := by
  apply Set.Finite.of_injOn (f := fun p : Plan => (p.n, p.bits))
    (t := {n : ℕ | n ≤ C} ×ˢ {b : ℕ | b ≤ C})
  · intro p hp
    have hp' : 0 < p.bits ∧ samples p * p.bits ≤ C := hp
    have hs : samples p ≤ C := by
      calc
        samples p = samples p * 1 := by rw [Nat.mul_one]
        _ ≤ samples p * p.bits := Nat.mul_le_mul_left _ hp'.1
        _ ≤ C := hp'.2
    have hn : p.n ≤ C := by
      have h : p.n ≤ samples p := by dsimp [samples]; omega
      exact h.trans hs
    have hb : p.bits ≤ C := by
      calc
        p.bits = 1 * p.bits := by rw [Nat.one_mul]
        _ ≤ samples p * p.bits := Nat.mul_le_mul_right _ (by dsimp [samples]; omega)
        _ ≤ C := hp'.2
    exact ⟨hn, hb⟩
  · intro p _ q _ h
    have hn : p.n = q.n := congrArg Prod.fst h
    have hb : p.bits = q.bits := congrArg Prod.snd h
    cases p
    cases q
    simp_all
  · exact (Set.finite_le_nat C).prod (Set.finite_le_nat C)

lemma exists_optimal_of_allowed (s : ℝ) (C : ℕ) (v : Plan)
    (hv : allowed C v) : ∃ p, optimal s C p := by
  obtain ⟨p, hp, hmin⟩ :=
    Set.exists_min_image {p : Plan | allowed C p} (radius s)
      (finite_allowed C) ⟨v, hv⟩
  exact ⟨p, hp, fun w hw => hmin w hw⟩

lemma exists_optimal (s : ℝ) {C : ℕ} (hC : 0 < C) : ∃ p, optimal s C p := by
  apply exists_optimal_of_allowed s C (Plan.mk 0 1)
  exact ⟨by simp, by simpa [samples] using (show 1 ≤ C by omega)⟩

/-- Localization of all optimal plans, with no `chosen` hypothesis. -/
def StrongLocalize (t : Candidate) : Prop :=
  ∀ left : Bool, near t left (fun ε s C =>
    ∀ p : Plan, optimal s C p → |x C p - (if left then t.a else t.b)| < ε)

lemma strongLocalize_of_gapLogModels {t : Candidate} {Ea Eb : ℝ → ℝ} {Pa Pb : ℝ}
    (hsepa : Separation Ea Pa t.a) (hsepb : Separation Eb Pb t.b)
    (hMa : GapLogModel t true Ea Pa) (hMb : GapLogModel t false Eb Pb) :
    StrongLocalize t := by
  intro left
  cases left with
  | false => exact near_localize_of_gapLogModel hsepb hMb
  | true => exact near_localize_of_gapLogModel hsepa hMa

lemma switch_side_of_strongLocalize {t : Candidate} (left : Bool)
    (hab : t.a < t.b)
    (hloc : near t left (fun ε s C =>
      ∀ p : Plan, optimal s C p → |x C p - (if left then t.a else t.b)| < ε)) :
    near t left (fun _ s C =>
      (∃ p, optimal s C p) ∧ ∀ p, optimal s C p → chosen t left C p) := by
  let e : ℝ := (t.b - t.a) / 4
  have he : 0 < e := by dsimp [e]; linarith
  rcases hloc e he with ⟨δ, hδ, hloc'⟩
  intro ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs0 hs8 hside hdist
  rcases hloc' s hs0 hs8 hside hdist with ⟨C₀, hC₀, hAll⟩
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC
  have hCpos : 0 < C := hC₀.trans_le hC
  refine ⟨exists_optimal s hCpos, ?_⟩
  intro p hp
  have h := hAll C hC p hp
  cases left with
  | false =>
      change (t.a + t.b) / 2 ≤ x C p
      change |x C p - t.b| < e at h
      have hlow : t.b - e < x C p := by
        have h' := (abs_lt.mp h).1
        linarith
      dsimp [e] at hlow
      linarith
  | true =>
      change x C p < (t.a + t.b) / 2
      change |x C p - t.a| < e at h
      have hhigh : x C p < t.a + e := by
        have h' := (abs_lt.mp h).2
        linarith
      dsimp [e] at hhigh
      linarith

lemma localize_side_of_strongLocalize {t : Candidate} (left : Bool)
    (hloc : near t left (fun ε s C =>
      ∀ p : Plan, optimal s C p → |x C p - (if left then t.a else t.b)| < ε)) :
    near t left (fun ε s C =>
      ∀ p : Plan, optimal s C p → chosen t left C p →
        |x C p - (if left then t.a else t.b)| < ε) := by
  intro ε hε
  rcases hloc ε hε with ⟨δ, hδ, hloc'⟩
  refine ⟨δ, hδ, ?_⟩
  intro s hs0 hs8 hside hdist
  rcases hloc' s hs0 hs8 hside hdist with ⟨C₀, hC₀, hAll⟩
  exact ⟨C₀, hC₀, fun C hC p hp _ => hAll C hC p hp⟩

theorem switch_localize_of_strongLocalize (t : Candidate)
    (hab : t.a < t.b) (hloc : StrongLocalize t) : Switch t ∧ Localize t := by
  exact ⟨fun left => switch_side_of_strongLocalize left hab (hloc left),
    fun left => localize_side_of_strongLocalize left (hloc left)⟩

theorem joint_of_gapLogModels {t : Candidate} {Ea Eb : ℝ → ℝ} {Pa Pb : ℝ}
    (ht : valid t)
    (hsepa : Separation Ea Pa t.a) (hsepb : Separation Eb Pb t.b)
    (hMa : GapLogModel t true Ea Pa) (hMb : GapLogModel t false Eb Pb)
    (hB : Budget t) : Joint := by
  have ha : 0 < t.a := ht.2.2.1
  have hratio : 29 / 10 < t.b / t.a := ht.2.2.2.2.1
  have hab : t.a < t.b := by
    have h := (lt_div_iff₀ ha).mp hratio
    nlinarith
  have hSL := switch_localize_of_strongLocalize t hab
    (strongLocalize_of_gapLogModels hsepa hsepb hMa hMb)
  exact ⟨t, ht, hSL.1, hSL.2, hB⟩

/-- Full asymptotic utilization, only for optimal plans. -/
def OptimalUtilization (t : Candidate) : Prop :=
  ∀ left : Bool, near t left (fun ε s C =>
    ∀ p : Plan, optimal s C p → 1 - ε < utilized C p)

lemma defeated_of_allowed_not_optimal {s : ℝ} {C : ℕ} {p : Plan}
    (hp : allowed C p) (hno : ¬ optimal s C p) : defeated s C p := by
  by_contra hnd
  apply hno
  refine ⟨hp, ?_⟩
  intro v hv
  exact le_of_not_gt (fun hlt => hnd ⟨v, hv, hlt⟩)

/-- Optimal utilization suffices for Budget; no chosen-basin or localization
argument is needed in this step. -/
theorem budget_of_optimalUtilization (t : Candidate)
    (hU : OptimalUtilization t) : Budget t := by
  intro left ε hε
  rcases hU left ε hε with ⟨δ, hδ, hU'⟩
  refine ⟨δ, hδ, ?_⟩
  intro s hs0 hs8 hside hdist
  rcases hU' s hs0 hs8 hside hdist with ⟨C₀, hC₀, hAll⟩
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC p hp _ _ hslack
  by_cases hopt : optimal s C p
  · exfalso
    have hu := hAll C hC p hopt
    linarith
  · exact defeated_of_allowed_not_optimal hp hopt

/-- Minimal analytic assembly for the shared-witness target. -/
theorem joint_of_gapLogModels_utilization {t : Candidate} {Ea Eb : ℝ → ℝ} {Pa Pb : ℝ}
    (ht : valid t)
    (hsepa : Separation Ea Pa t.a) (hsepb : Separation Eb Pb t.b)
    (hMa : GapLogModel t true Ea Pa) (hMb : GapLogModel t false Eb Pb)
    (hU : OptimalUtilization t) : Joint := by
  exact joint_of_gapLogModels ht hsepa hsepb hMa hMb
    (budget_of_optimalUtilization t hU)

end CD005Gap

#print axioms CD005Gap.near_localize_of_gapLogModel
#print axioms CD005Gap.strongLocalize_of_gapLogModels
#print axioms CD005Gap.switch_localize_of_strongLocalize
#print axioms CD005Gap.joint_of_gapLogModels
#print axioms CD005Gap.budget_of_optimalUtilization
#print axioms CD005Gap.joint_of_gapLogModels_utilization


namespace CD005Gap

/-- The two global models settle both leaf targets for the same candidate. -/
theorem switch_localize_of_gapLogModels {t : Candidate} {Ea Eb : ℝ → ℝ} {Pa Pb : ℝ}
    (ht : valid t)
    (hsepa : Separation Ea Pa t.a) (hsepb : Separation Eb Pb t.b)
    (hMa : GapLogModel t true Ea Pa) (hMb : GapLogModel t false Eb Pb) :
    Switch t ∧ Localize t := by
  have ha : 0 < t.a := ht.2.2.1
  have hratio : 29 / 10 < t.b / t.a := ht.2.2.2.2.1
  have hab : t.a < t.b := by
    have h := (lt_div_iff₀ ha).mp hratio
    nlinarith
  exact switch_localize_of_strongLocalize t hab
    (strongLocalize_of_gapLogModels hsepa hsepb hMa hMb)

/-- Accepted finite algebra for `RootJoin`, kept behind the same interface. -/
theorem rootJoin_transport : RootJoin := by
  have not_defeated_of_optimal {s : ℝ} {C : ℕ} {p : Plan}
      (hp : optimal s C p) : ¬ defeated s C p := by
    rintro ⟨v, hv, hlt⟩
    exact (not_lt_of_ge (hp.2 v hv)) hlt


  have utilized_eq_mul (C : ℕ) (p : Plan) (hC : 0 < C) :
      utilized C p = x C p * ((p.bits : ℝ) / Real.sqrt C) := by
    have hsqrt : Real.sqrt (C : ℝ) * Real.sqrt (C : ℝ) = (C : ℝ) := by
      calc
        Real.sqrt (C : ℝ) * Real.sqrt (C : ℝ) = Real.sqrt (C : ℝ) ^ 2 := by ring
        _ = (C : ℝ) := Real.sq_sqrt (Nat.cast_nonneg C)
    unfold utilized x
    rw [div_mul_div_comm, hsqrt]


  have utilized_le_one {C : ℕ} {p : Plan} (hp : allowed C p) :
      utilized C p ≤ 1 := by
    have hmul : 0 < samples p * p.bits :=
      Nat.mul_pos (by simp [samples]) hp.1
    have hC : 0 < C := lt_of_lt_of_le hmul hp.2
    have hCreal : 0 < (C : ℝ) := by exact_mod_cast hC
    rw [utilized, div_le_one hCreal]
    exact_mod_cast hp.2


  have abs_sub_inv_of_mul_bounds
      {x y r ε ex eb : ℝ}
      (hr : 0 < r) (hε : 0 < ε) (hex : 0 < ex) (heb : 0 < eb)
      (hex_eps : ex ≤ ε * r ^ 2 / 4) (hex_r : ex ≤ r / 4)
      (heb_half : eb ≤ 1 / 2) (heb_eps : eb ≤ ε * r / 4)
      (hx : |x - r| < ex)
      (hlower : 1 - eb < x * y) (hupper : x * y ≤ 1) :
      |y - 1 / r| < ε := by
    have hx' := abs_lt.mp hx
    have hxlow : r - ex < x := by linarith [hx'.1]
    have hxhigh : x < r + ex := by linarith [hx'.2]
    have hdiffpos : 0 < r - ex := by linarith
    have hxpos : 0 < x := lt_trans hdiffpos hxlow
    have hsumpos : 0 < r + ex := by positivity
    have hone_eb : 0 < 1 - eb := by linarith
    have hxypos : 0 < x * y := lt_trans hone_eb hlower
    have hypos : 0 < y := by
      by_contra hy
      have hy' : y ≤ 0 := le_of_not_gt hy
      have := mul_nonpos_of_nonneg_of_nonpos hxpos.le hy'
      linarith
    have hmlow := mul_lt_mul_of_pos_right hxhigh hypos
    have hmup := mul_lt_mul_of_pos_left hxlow hypos
    have hy_lower : (1 - eb) / (r + ex) < y := by
      apply (div_lt_iff₀ hsumpos).2
      nlinarith
    have hy_upper : y < 1 / (r - ex) := by
      apply (lt_div_iff₀ hdiffpos).2
      nlinarith

    have hid_lower : 1 / r - (1 - eb) / (r + ex) =
        (ex + r * eb) / (r * (r + ex)) := by
      field_simp [ne_of_gt hr, ne_of_gt hsumpos]
      ring
    have heb_scaled : r * eb ≤ r * (ε * r / 4) :=
      mul_le_mul_of_nonneg_left heb_eps hr.le
    have haux_lower : 0 ≤ (ε / 2) * r * ex := by positivity
    have hbound_lower : (ex + r * eb) / (r * (r + ex)) ≤ ε / 2 := by
      apply (div_le_iff₀ (mul_pos hr hsumpos)).2
      nlinarith
    have hlower_err : 1 / r - y < ε / 2 := by
      have hcmp : 1 / r - y < 1 / r - (1 - eb) / (r + ex) := by
        linarith
      rw [hid_lower] at hcmp
      linarith

    have hid_upper : 1 / (r - ex) - 1 / r = ex / (r * (r - ex)) := by
      field_simp [ne_of_gt hr, ne_of_gt hdiffpos]
      ring
    have hhalf : r / 2 ≤ r - ex := by linarith
    have hnon : 0 ≤ (ε / 2) * r := by positivity
    have haux_upper := mul_le_mul_of_nonneg_left hhalf hnon
    have hbound_upper : ex / (r * (r - ex)) ≤ ε / 2 := by
      apply (div_le_iff₀ (mul_pos hr hdiffpos)).2
      nlinarith
    have hupper_err : y - 1 / r < ε / 2 := by
      have hcmp : y - 1 / r < 1 / (r - ex) - 1 / r := by
        linarith
      rw [hid_upper] at hcmp
      linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩


  have sideLimits_of_valid_switch_localize_budget (t : Candidate)
      (ht : valid t) (hS : Switch t) (hL : Localize t) (hB : Budget t) :
      sideLimit t.s₀ t.a (· < ·) ∧ sideLimit t.s₀ t.b (· > ·) := by
    rcases ht with ⟨hs₀lo, hs₀hi, ha, hb, hratio_lo, hratio_hi⟩
    have main : ∀ left : Bool,
        sideLimit t.s₀ (if left then t.a else t.b)
          (fun s s₀ => if left then s < s₀ else s₀ < s) := by
      intro left ε hε
      let r : ℝ := if left then t.a else t.b
      have hr : 0 < r := by cases left <;> simp [r, ha, hb]
      let ex : ℝ := min (min (ε / 2) (ε * r ^ 2 / 4)) (min (r / 4) (t.a / 4))
      let eb : ℝ := min (1 / 2) (ε * r / 4)
      have hex : 0 < ex := by
        apply lt_min
        · exact lt_min (by positivity) (by positivity)
        · exact lt_min (by positivity) (by positivity)
      have heb : 0 < eb := lt_min (by norm_num) (by positivity)
      have hex_half : ex ≤ ε / 2 :=
        (min_le_left _ _).trans (min_le_left _ _)
      have hex_eps : ex ≤ ε * r ^ 2 / 4 :=
        (min_le_left _ _).trans (min_le_right _ _)
      have hex_r : ex ≤ r / 4 :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hex_a : ex ≤ t.a / 4 :=
        (min_le_right _ _).trans (min_le_right _ _)
      have heb_half : eb ≤ 1 / 2 := min_le_left _ _
      have heb_eps : eb ≤ ε * r / 4 := min_le_right _ _
      rcases hS left 1 zero_lt_one with ⟨δS, hδS, hS'⟩
      rcases hL left ex hex with ⟨δL, hδL, hL'⟩
      rcases hB left eb heb with ⟨δB, hδB, hB'⟩
      refine ⟨min δS (min δL δB), lt_min hδS (lt_min hδL hδB), ?_⟩
      intro s hs0 hs8 hside hdist
      have hdistS : |s - t.s₀| < δS := hdist.trans_le (min_le_left _ _)
      have hdistL : |s - t.s₀| < δL :=
        hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hdistB : |s - t.s₀| < δB :=
        hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rcases hS' s hs0 hs8 hside hdistS with ⟨CS, hCS, hS''⟩
      rcases hL' s hs0 hs8 hside hdistL with ⟨CL, hCL, hL''⟩
      rcases hB' s hs0 hs8 hside hdistB with ⟨CB, hCB, hB''⟩
      refine ⟨max CS (max CL CB), by omega, ?_⟩
      intro C hC
      have hCS' : CS ≤ C := (le_max_left _ _).trans hC
      have hCL' : CL ≤ C := (le_max_left CL CB).trans
        ((le_max_right CS (max CL CB)).trans hC)
      have hCB' : CB ≤ C := (le_max_right CL CB).trans
        ((le_max_right CS (max CL CB)).trans hC)
      rcases hS'' C hCS' with ⟨hexists, hchosen⟩
      refine ⟨hexists, ?_⟩
      intro p hp
      have hpc : chosen t left C p := hchosen p hp
      have hxloc : |x C p - r| < ex := hL'' C hCL' p hp hpc
      constructor
      · change |x C p - r| < ε
        have hex_e : ex ≤ ε := by linarith
        exact hxloc.trans_le hex_e
      · have hxa : |x C p - r| < t.a / 2 := by
          apply hxloc.trans_le
          linarith
        have hu : 1 - eb < utilized C p := by
          by_contra hnot
          have hle : utilized C p ≤ 1 - eb := le_of_not_gt hnot
          exact not_defeated_of_optimal hp (hB'' C hCB' p hp.1 hpc hxa hle)
        have hCpos : 0 < C := lt_of_lt_of_le hCS hCS'
        have hueq := utilized_eq_mul C p hCpos
        have hu1 := utilized_le_one hp.1
        change |(p.bits : ℝ) / Real.sqrt C - 1 / r| < ε
        apply abs_sub_inv_of_mul_bounds hr hε hex heb hex_eps hex_r
          heb_half heb_eps hxloc
        · rwa [← hueq]
        · rwa [← hueq]
    exact ⟨by simpa using main true, by simpa using main false⟩


  have rootJoin_checked : RootJoin := by
    rintro ⟨t, ht, hS, hL, hB⟩
    have hsides := sideLimits_of_valid_switch_localize_budget t ht hS hL hB
    rcases ht with ⟨hs₀lo, hs₀hi, ha, hb, hratio_lo, hratio_hi⟩
    exact ⟨t.s₀, t.a, t.b, hs₀lo, hs₀hi, ha, hb,
      hsides.1, hsides.2, hratio_lo, hratio_hi⟩
  exact rootJoin_checked

/-- Complete reduction of the root conjecture to the weighted asymptotic
models, their finite scalar gaps, and full optimal utilization. -/
theorem conjecture_of_gapLogModels_utilization {t : Candidate} {Ea Eb : ℝ → ℝ} {Pa Pb : ℝ}
    (ht : valid t)
    (hsepa : Separation Ea Pa t.a) (hsepb : Separation Eb Pb t.b)
    (hMa : GapLogModel t true Ea Pa) (hMb : GapLogModel t false Eb Pb)
    (hU : OptimalUtilization t) : LCD005_SamplingPhaseTransition.Conjecture := by
  exact rootJoin_transport (joint_of_gapLogModels_utilization ht hsepa hsepb hMa hMb hU)

end CD005Gap

#print axioms CD005Gap.switch_localize_of_gapLogModels
#print axioms CD005Gap.rootJoin_transport
#print axioms CD005Gap.conjecture_of_gapLogModels_utilization

namespace CD005Scalar

/-- The checked scalar tent bound supplies the arbitrary-envelope separation
interface used by `CD005Gap`. -/
lemma branch_separation {I J : ℝ} (hI : 0 < I) (hJ : 0 < J)
    (hγ : 0 ≤ I - J) :
    CD005Gap.Separation (branchE I J) (branchPeak I J) (branchX I) := by
  intro ε hε
  let η : ℝ := min (I * branchX I / 16) (min (ε * J / 24) (ε * I / 48))
  have hXI : 0 < I * branchX I := mul_pos hI (branchX_pos hI)
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hsmall : 3 * η < I * branchX I / 4 := by
    have hle : η ≤ I * branchX I / 16 := min_le_left _ _
    nlinarith
  have hcoefJ : 6 * η / J ≤ ε / 4 := by
    have hle : η ≤ ε * J / 24 := (min_le_right _ _).trans (min_le_left _ _)
    apply (div_le_iff₀ hJ).2
    nlinarith [mul_le_mul_of_nonneg_right hle hJ.le]
  have hcoefI : 12 * η / I ≤ ε / 4 := by
    have hle : η ≤ ε * I / 48 := (min_le_right _ _).trans (min_le_right _ _)
    apply (div_le_iff₀ hI).2
    nlinarith [mul_le_mul_of_nonneg_right hle hI.le]
  refine ⟨η, hη, ?_⟩
  intro x hx hE
  have hloc := branch_localization_abs hI hJ hγ hx (by positivity : 0 < 3 * η)
    hsmall hE
  rw [abs_sub_comm] at hloc
  have heq : 2 * (3 * η) / J + 4 * (3 * η) / I = 6 * η / J + 12 * η / I := by
    ring
  rw [heq] at hloc
  exact hloc.trans_lt (by linarith)

lemma globalLogModel_to_gap {t : RT5.Candidate} {left : Bool} {I J : ℝ}
    (hM : GlobalLogModel t left I J) :
    CD005Gap.GapLogModel t left (branchE I J) (branchPeak I J) := by
  exact hM

/-- The leaf interface does not need a utilization hypothesis. -/
theorem switch_localize_of_globalLogModels {t : RT5.Candidate} {Ia Ja Ib Jb : ℝ}
    (ht : RT5.valid t)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hγa : 0 ≤ Ia - Ja)
    (hIb : 0 < Ib) (hJb : 0 < Jb) (hγb : 0 ≤ Ib - Jb)
    (hXa : branchX Ia = t.a) (hXb : branchX Ib = t.b)
    (hMa : GlobalLogModel t true Ia Ja)
    (hMb : GlobalLogModel t false Ib Jb) : RT5.Switch t ∧ RT5.Localize t := by
  apply CD005Gap.switch_localize_of_gapLogModels ht
  · rw [← hXa]
    exact branch_separation hIa hJa hγa
  · rw [← hXb]
    exact branch_separation hIb hJb hγb
  · exact globalLogModel_to_gap hMa
  · exact globalLogModel_to_gap hMb

/-- Potential-theory interface for `RT5.Joint`: two weighted-approximation
models and full utilization, with no separate Budget obligation. -/
theorem joint_of_globalLogModels_utilization {t : RT5.Candidate} {Ia Ja Ib Jb : ℝ}
    (ht : RT5.valid t)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hγa : 0 ≤ Ia - Ja)
    (hIb : 0 < Ib) (hJb : 0 < Jb) (hγb : 0 ≤ Ib - Jb)
    (hXa : branchX Ia = t.a) (hXb : branchX Ib = t.b)
    (hMa : GlobalLogModel t true Ia Ja)
    (hMb : GlobalLogModel t false Ib Jb)
    (hU : CD005Gap.OptimalUtilization t) : RT5.Joint := by
  apply CD005Gap.joint_of_gapLogModels_utilization ht
  · rw [← hXa]
    exact branch_separation hIa hJa hγa
  · rw [← hXb]
    exact branch_separation hIb hJb hγb
  · exact globalLogModel_to_gap hMa
  · exact globalLogModel_to_gap hMb
  · exact hU

/-- The same analytic interface proves the actual CD-005 root statement. -/
theorem conjecture_of_globalLogModels_utilization {t : RT5.Candidate} {Ia Ja Ib Jb : ℝ}
    (ht : RT5.valid t)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hγa : 0 ≤ Ia - Ja)
    (hIb : 0 < Ib) (hJb : 0 < Jb) (hγb : 0 ≤ Ib - Jb)
    (hXa : branchX Ia = t.a) (hXb : branchX Ib = t.b)
    (hMa : GlobalLogModel t true Ia Ja)
    (hMb : GlobalLogModel t false Ib Jb)
    (hU : CD005Gap.OptimalUtilization t) :
    LCD005_SamplingPhaseTransition.Conjecture := by
  exact CD005Gap.rootJoin_transport
    (joint_of_globalLogModels_utilization ht hIa hJa hγa hIb hJb hγb hXa hXb hMa hMb hU)

end CD005Scalar

#print axioms CD005Scalar.branch_separation
#print axioms CD005Scalar.switch_localize_of_globalLogModels
#print axioms CD005Scalar.joint_of_globalLogModels_utilization
#print axioms CD005Scalar.conjecture_of_globalLogModels_utilization
