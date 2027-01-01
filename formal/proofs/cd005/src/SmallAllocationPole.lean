import ConcreteWindowDichotomy
import PolynomialL2SupBound
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open LCD005_SamplingPhaseTransition RT5 CD005Scalar
open CD005ScalarEnvelope CD005Envelope CD005Condenser

namespace CD005ScalarEnvelope

/-!
# Small-allocation unconstrained-pole reduction

This module isolates the small-`x` endpoint of `BranchLowerFromAnalyticE`.

The dual objective `approxE` is the weighted `L²` error of `target` against
polynomials of degree at most `n` in the `z` variable.  Since `Qfun s c` is
such a polynomial, pairing the error against the degree-`(n+1)` Legendre
polynomial annihilates `Qfun` and yields the exact lower bound

`|legTargetCoeff s (n+1)| * sqrt (wmin * (2n+3)/2) ≤ approxE s c`

where `wmin > 0` is a lower bound for the weight `weightedQ s` on `[-1,1]`.

The remaining analytic input is the single scalar hypothesis
`TargetLegendreLower s c₀`: the `(n+1)`-st Legendre coefficient of the actual
target dominates `c₀ * poleRz(R s)^(n+2)` for every `n`.  Under it, the
unconstrained-pole lower bound for `analyticE` follows with rate
`(x/2) * log (1 / poleRz (R s))`, and hence with rate `J*x/2` for every
`J ≤ log (1 / poleRz (R s))`.
-/

/-- The `m`-th Legendre coefficient of the actual target on `[-1,1]`. -/
def legTargetCoeff (s : ℝ) (m : ℕ) : ℝ :=
  ∫ z in (-1 : ℝ)..1, (CD005Legendre.leg m).eval z * CD005Envelope.target s z

/-- Explicit small-allocation analytic hypothesis: the Legendre coefficients
of the actual target dominate the simple-pole geometric rate. -/
def TargetLegendreLower (s : ℝ) (c₀ : ℝ) : Prop :=
  0 < c₀ ∧ ∀ n : ℕ,
    c₀ * (CD005Envelope.poleRz (CD005Envelope.R s)) ^ (n + 2) /
        Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      |legTargetCoeff s (n + 1)|

/-- Orthogonality of `leg (n+1)` to all polynomials of degree at most `n`. -/
lemma intPoly_leg_mul_poly_eq_zero (n : ℕ) (P : Polynomial ℝ)
    (hP : P.natDegree ≤ n) :
    CD005Legendre.intPoly (CD005Legendre.leg (n + 1) * P) = 0 := by
  obtain ⟨c, hc⟩ := CD005Legendre.exists_leg_expansion P n hP
  rw [hc]
  have hmul :
      CD005Legendre.leg (n + 1) *
          (∑ k : Fin (n + 1),
            Polynomial.C (c k) * CD005Legendre.leg k.val) =
        ∑ k : Fin (n + 1),
          Polynomial.C (c k) *
            (CD005Legendre.leg (n + 1) * CD005Legendre.leg k.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hmul, CD005Legendre.intPoly_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [CD005Legendre.intPoly_const_mul]
  have hne : n + 1 ≠ k.val := by omega
  rw [CD005Legendre.intPoly_leg_mul_leg]
  simp [hne]

/-- `Qfun s c` is evaluation of a polynomial in `z` of degree at most `n`. -/
lemma exists_poly_of_Qfun (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ ∀ z : ℝ, P.eval z = Qfun s c z := by
  let A0 : Polynomial ℝ :=
    ∑ k : Fin (n + 1),
      Polynomial.C (c k) * Polynomial.Chebyshev.T ℝ (k.val : ℤ)
  have hA0eval : ∀ x : ℝ, A0.eval x = chebPoly c x := by
    intro x
    unfold chebPoly
    simp [A0, Polynomial.eval_finsetSum]
  have hA0deg : A0.natDegree ≤ n := by
    have hsum : A0.natDegree ≤
        (Finset.univ : Finset (Fin (n + 1))).sup
          (fun k => (Polynomial.C (c k) *
            Polynomial.Chebyshev.T ℝ (k.val : ℤ)).natDegree) :=
      Polynomial.natDegree_sum_le _ _
    refine hsum.trans ?_
    rw [Finset.sup_le_iff]
    intro k _
    have h1 : (Polynomial.C (c k) *
        Polynomial.Chebyshev.T ℝ (k.val : ℤ)).natDegree ≤
        (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    have h2 : (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).natDegree = k.val := by
      rw [Polynomial.Chebyshev.natDegree_T]
      omega
    omega
  let xm : Polynomial ℝ := Polynomial.C (xMid s)
  let zs : Polynomial ℝ := Polynomial.C (zScale s) * Polynomial.X
  let P : Polynomial ℝ := A0.comp (xm + zs)
  have hlin : (xm + zs).natDegree ≤ 1 := by
    have h1 : xm.natDegree ≤ 1 := by
      rw [show xm = Polynomial.C (xMid s) from rfl, Polynomial.natDegree_C]
      omega
    have h2 : zs.natDegree ≤ 1 := by
      dsimp [zs]
      simpa using (Polynomial.natDegree_C_mul_X_pow_le (zScale s) 1)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  have hPdeg : P.natDegree ≤ n := by
    have hcomp : P.natDegree ≤ A0.natDegree * (xm + zs).natDegree :=
      Polynomial.natDegree_comp_le
    calc P.natDegree ≤ A0.natDegree * (xm + zs).natDegree := hcomp
      _ ≤ n * 1 := Nat.mul_le_mul hA0deg hlin
      _ = n := Nat.mul_one _
  refine ⟨P, hPdeg, ?_⟩
  intro z
  have heval : P.eval z = A0.eval ((xm + zs).eval z) := by
    dsimp [P]
    rw [Polynomial.eval_comp]
  have harg : (xm + zs).eval z = xOfZ s z := by
    dsimp [xm, zs, xOfZ]
    simp
  rw [heval, harg, hA0eval]
  rfl

/-- The target is interval integrable against any polynomial on `[-1,1]`. -/
lemma intervalIntegrable_leg_mul_target {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (m : ℕ) :
    IntervalIntegrable
      (fun z : ℝ => (CD005Legendre.leg m).eval z * target s z) volume (-1) 1 := by
  have hcont : ContinuousOn
      (fun z : ℝ => (CD005Legendre.leg m).eval z * target s z) (Set.Icc (-1) 1) :=
    ((CD005Legendre.leg m).continuous.continuousOn).mul
      (continuousOn_target hs0 hs8)
  simpa using hcont.intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1)

lemma intervalIntegrable_leg_mul_Qfun {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {n : ℕ} (c : Fin (n + 1) → ℝ) (m : ℕ) :
    IntervalIntegrable
      (fun z : ℝ => (CD005Legendre.leg m).eval z * Qfun s c z) volume (-1) 1 := by
  have hcont : ContinuousOn
      (fun z : ℝ => (CD005Legendre.leg m).eval z * Qfun s c z) (Set.Icc (-1) 1) :=
    ((CD005Legendre.leg m).continuous.continuousOn).mul
      (continuousOn_Qfun hs0 hs8 c)
  simpa using hcont.intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1)

/-- Pairing against `leg (n+1)` annihilates `Qfun s c`. -/
lemma legTargetCoeff_eq_sub {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {n : ℕ} (c : Fin (n + 1) → ℝ) :
    legTargetCoeff s (n + 1) =
      ∫ z in (-1 : ℝ)..1,
        (CD005Legendre.leg (n + 1)).eval z * (target s z - Qfun s c z) := by
  obtain ⟨P, hPdeg, hPeval⟩ := exists_poly_of_Qfun s c
  have hQzero :
      ∫ z in (-1 : ℝ)..1,
        (CD005Legendre.leg (n + 1)).eval z * Qfun s c z = 0 := by
    have hpoly : (fun z : ℝ =>
        (CD005Legendre.leg (n + 1)).eval z * Qfun s c z) =
        fun z => (CD005Legendre.leg (n + 1) * P).eval z := by
      funext z
      rw [Polynomial.eval_mul, hPeval z]
    rw [hpoly, ← CD005Legendre.intPoly]
    exact intPoly_leg_mul_poly_eq_zero n P hPdeg
  have hsub := intervalIntegral.integral_sub
    (intervalIntegrable_leg_mul_target hs0 hs8 (n + 1))
    (intervalIntegrable_leg_mul_Qfun hs0 hs8 c (n + 1))
  unfold legTargetCoeff
  have hpt : (fun z : ℝ =>
      (CD005Legendre.leg (n + 1)).eval z * (target s z - Qfun s c z)) =
      fun z => (CD005Legendre.leg (n + 1)).eval z * target s z -
        (CD005Legendre.leg (n + 1)).eval z * Qfun s c z := by
    funext z; ring
  rw [hpt, hsub, hQzero]
  ring

/-- Elementary Cauchy–Schwarz for interval integrals, specialized to a fixed
square-integrable test function of positive norm. -/
lemma integral_mul_sq_le {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x => f x ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x => g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x => f x * g x) volume a b)
    (hC : 0 < ∫ x in a..b, g x ^ 2) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  let A : ℝ := ∫ x in a..b, f x ^ 2
  let B : ℝ := ∫ x in a..b, f x * g x
  let Cc : ℝ := ∫ x in a..b, g x ^ 2
  have hC' : 0 < Cc := hC
  have hq : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * Cc := by
    intro t
    have hsq : (fun x : ℝ => (f x + t * g x) ^ 2) =
        fun x => f x ^ 2 + 2 * t * (f x * g x) + t ^ 2 * g x ^ 2 := by
      funext x; ring
    have hnonneg : 0 ≤ ∫ x in a..b, (f x + t * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le (fun x _ => sq_nonneg _)
    rw [hsq] at hnonneg
    have hfg2 : IntervalIntegrable (fun x => 2 * t * (f x * g x)) volume a b :=
      hfg.const_mul (2 * t)
    have hg2 : IntervalIntegrable (fun x => t ^ 2 * g x ^ 2) volume a b :=
      hg.const_mul (t ^ 2)
    have hint1 : IntervalIntegrable
        (fun x => f x ^ 2 + 2 * t * (f x * g x)) volume a b := hf.add hfg2
    have hint2 : IntervalIntegrable
        (fun x => f x ^ 2 + 2 * t * (f x * g x) + t ^ 2 * g x ^ 2) volume a b :=
      hint1.add hg2
    rw [intervalIntegral.integral_add hint1 hg2,
      intervalIntegral.integral_add hf hfg2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
    simpa [A, B, Cc] using hnonneg
  have ht := hq (-B / Cc)
  have hcalc : A + 2 * (-B / Cc) * B + (-B / Cc) ^ 2 * Cc =
      A - B ^ 2 / Cc := by
    field_simp [hC'.ne']
    ring
  rw [hcalc] at ht
  have hmul : 0 ≤ (A - B ^ 2 / Cc) * Cc := mul_nonneg ht hC'.le
  have hrewrite : (A - B ^ 2 / Cc) * Cc = A * Cc - B ^ 2 := by
    field_simp [hC'.ne']
  rw [hrewrite] at hmul
  show B ^ 2 ≤ A * Cc
  linarith

/-- Legendre pairing lower bound on `approxE` for every coefficient vector. -/
lemma approxE_ge_legTargetCoeff {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {n : ℕ} (c : Fin (n + 1) → ℝ) {wmin : ℝ}
    (hwmin : 0 < wmin)
    (hwle : ∀ z ∈ Set.Icc (-1 : ℝ) 1, wmin ≤ weightedQ s z) :
    |legTargetCoeff s (n + 1)| *
        Real.sqrt (wmin * (2 * (n : ℝ) + 3) / 2) ≤ approxE s c := by
  let f : ℝ → ℝ := fun z => target s z - Qfun s c z
  let g : ℝ → ℝ := fun z => (CD005Legendre.leg (n + 1)).eval z
  have hB : legTargetCoeff s (n + 1) = ∫ z in (-1 : ℝ)..1, f z * g z := by
    rw [legTargetCoeff_eq_sub hs0 hs8 c]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp [f, g]
    ring
  have hf2 : IntervalIntegrable (fun z => f z ^ 2) volume (-1) 1 :=
    intervalIntegrable_sq_diff hs0 hs8 c
  have hg2 : IntervalIntegrable (fun z => g z ^ 2) volume (-1) 1 := by
    have hc : Continuous (fun z : ℝ => g z ^ 2) :=
      ((CD005Legendre.leg (n + 1)).continuous.pow 2)
    simpa using hc.intervalIntegrable (a := (-1 : ℝ)) (b := 1)
  have hfg : IntervalIntegrable (fun z => f z * g z) volume (-1) 1 := by
    have hcont : ContinuousOn (fun z : ℝ => f z * g z) (Set.Icc (-1) 1) :=
      ((continuousOn_target hs0 hs8).sub (continuousOn_Qfun hs0 hs8 c)).mul
        ((CD005Legendre.leg (n + 1)).continuous.continuousOn)
    simpa using hcont.intervalIntegrable (μ := volume) (a := (-1 : ℝ)) (b := 1)
  have hCint : (∫ z in (-1 : ℝ)..1, g z ^ 2) =
      CD005Legendre.intPoly
        (CD005Legendre.leg (n + 1) * CD005Legendre.leg (n + 1)) := by
    unfold CD005Legendre.intPoly
    apply intervalIntegral.integral_congr
    intro z _
    dsimp [g]
    rw [Polynomial.eval_mul]
    ring
  have hC : (∫ z in (-1 : ℝ)..1, g z ^ 2) = 2 / (2 * (n : ℝ) + 3) := by
    rw [hCint, CD005Legendre.intPoly_leg_sq]
    push_cast
    ring
  have hCpos : 0 < ∫ z in (-1 : ℝ)..1, g z ^ 2 := by
    rw [hC]
    positivity
  have hCS := integral_mul_sq_le (a := (-1 : ℝ)) (b := 1) (by norm_num) hf2 hg2 hfg hCpos
  rw [← hB] at hCS
  have happrox := approxE_sq_eq hs0 hs8 c
  have hintW : IntervalIntegrable
      (fun z : ℝ => f z ^ 2 * weightedQ s z) volume (-1) 1 :=
    intervalIntegrable_sq_diff_weighted hs0 hs8 c
  have hweighted : wmin * (∫ z in (-1 : ℝ)..1, f z ^ 2) ≤
      ∫ z in (-1 : ℝ)..1, f z ^ 2 * weightedQ s z := by
    have hmono : (∫ z in (-1 : ℝ)..1, wmin * f z ^ 2) ≤
        ∫ z in (-1 : ℝ)..1, f z ^ 2 * weightedQ s z := by
      apply intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      · exact hf2.const_mul wmin
      · exact hintW
      · intro z hz
        have hz' : z ∈ Set.Icc (-1 : ℝ) 1 := by simpa using hz
        have hf2nonneg : 0 ≤ f z ^ 2 := sq_nonneg _
        have hle := hwle z hz'
        nlinarith
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hA_le : ∫ z in (-1 : ℝ)..1, f z ^ 2 ≤
      (approxE s c) ^ 2 / wmin := by
    rw [happrox]
    rw [le_div_iff₀ hwmin]
    linarith [hweighted]
  have hBC : (legTargetCoeff s (n + 1)) ^ 2 ≤
      (approxE s c) ^ 2 * (2 / (2 * (n : ℝ) + 3)) / wmin := by
    have hmul : (∫ z in (-1 : ℝ)..1, f z ^ 2) * (∫ z in (-1 : ℝ)..1, g z ^ 2) ≤
        ((approxE s c) ^ 2 / wmin) * (2 / (2 * (n : ℝ) + 3)) := by
      apply mul_le_mul hA_le (le_of_eq hC) (by positivity) (by positivity)
    calc (legTargetCoeff s (n + 1)) ^ 2
        ≤ (∫ z in (-1 : ℝ)..1, f z ^ 2) * (∫ z in (-1 : ℝ)..1, g z ^ 2) := hCS
      _ ≤ ((approxE s c) ^ 2 / wmin) * (2 / (2 * (n : ℝ) + 3)) := hmul
      _ = (approxE s c) ^ 2 * (2 / (2 * (n : ℝ) + 3)) / wmin := by ring
  have htarget : (|legTargetCoeff s (n + 1)| *
      Real.sqrt (wmin * (2 * (n : ℝ) + 3) / 2)) ^ 2 ≤ (approxE s c) ^ 2 := by
    have hsq : (Real.sqrt (wmin * (2 * (n : ℝ) + 3) / 2)) ^ 2 =
        wmin * (2 * (n : ℝ) + 3) / 2 := by
      exact Real.sq_sqrt (by positivity)
    have hB2 : |legTargetCoeff s (n + 1)| ^ 2 =
        (legTargetCoeff s (n + 1)) ^ 2 := sq_abs _
    rw [mul_pow, hsq, hB2]
    have h2n : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
    have hw2 : 0 < wmin := hwmin
    have hpos1 : 0 ≤ (legTargetCoeff s (n + 1)) ^ 2 := sq_nonneg _
    have happrox_nonneg : 0 ≤ (approxE s c) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hBC (by positivity : 0 ≤ wmin * (2 * (n : ℝ) + 3) / 2)
    have hright_eq : ((approxE s c) ^ 2 * (2 / (2 * (n : ℝ) + 3)) / wmin) *
        (wmin * (2 * (n : ℝ) + 3) / 2) = (approxE s c) ^ 2 := by
      field_simp [ne_of_gt h2n, hw2.ne']
    rw [hright_eq] at hmul
    exact hmul
  have hsqrt := Real.sqrt_le_sqrt htarget
  have hleft_nonneg : 0 ≤ |legTargetCoeff s (n + 1)| *
      Real.sqrt (wmin * (2 * (n : ℝ) + 3) / 2) := by positivity
  have hright_nonneg : 0 ≤ approxE s c := Real.sqrt_nonneg _
  rw [Real.sqrt_sq hleft_nonneg, Real.sqrt_sq hright_nonneg] at hsqrt
  exact hsqrt

/-- Uniform-in-`B` analyticE lower bound from the Legendre inequality. -/
lemma analyticE_ge_legTargetCoeff {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {n B : ℕ} (_hB : 1 ≤ B) {wmin : ℝ}
    (hwmin : 0 < wmin)
    (hwle : ∀ z ∈ Set.Icc (-1 : ℝ) 1, wmin ≤ weightedQ s z) :
    |legTargetCoeff s (n + 1)| *
        Real.sqrt (wmin * (2 * (n : ℝ) + 3) / 2) ≤ analyticE s n B := by
  apply le_analyticE
  intro coef
  have h1 := approxE_ge_legTargetCoeff hs0 hs8 (n := n) coef hwmin hwle
  have h2 : approxE s coef ≤ dualE s B coef := by
    unfold dualE
    exact le_add_of_nonneg_right (quantE_nonneg s B coef)
  exact h1.trans h2

/-- Branch envelope on the small-allocation side: if `x ≤ branchX I`, the
first branch saturates and `branchE I J x = J*x/2`. -/
lemma branchE_eq_J_mul_half_of_le_branchX {I J x : ℝ} (hI : 0 < I) (hx : 0 < x)
    (hxle : x ≤ branchX I) :
    branchE I J x = J * x / 2 := by
  have hXpos := branchX_pos hI
  have hrho : I ≤ rhoOfX x := by
    have hsq : x ^ 2 ≤ (branchX I) ^ 2 := by nlinarith
    have hXsq := branchX_sq hI
    have hmul : I * x ^ 2 ≤ 2 * Real.log 2 := by
      rw [hXsq] at hsq
      have hle := (le_div_iff₀ hI).mp hsq
      nlinarith
    unfold rhoOfX
    rw [le_div_iff₀ (by positivity : 0 < x ^ 2)]
    exact hmul
  have hlog : Real.log 2 / x = rhoOfX x * x / 2 := by
    unfold rhoOfX
    field_simp [hx.ne']
  have hsecond : J * x / 2 ≤ Real.log 2 / x - (I - J) * x / 2 := by
    rw [hlog]
    have hmul : I * (x / 2) ≤ rhoOfX x * (x / 2) :=
      mul_le_mul_of_nonneg_right hrho (by positivity)
    linarith [hmul]
  unfold branchE
  rw [min_eq_left hsecond]

/-- Small-allocation unconstrained-pole lower bound for `analyticE`. -/
theorem small_x_log_analyticE_ge
    {s I J η : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {c₀ : ℝ} (hleg : TargetLegendreLower s c₀)
    (hI : 0 < I) (_hJ : 0 < J)
    (hJL : Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) ≤ J)
    (hη : 0 < η) :
    ∃ C0 : ℕ, 0 < C0 ∧ ∀ C : ℕ, C0 ≤ C → ∀ p : Plan, allowed C p →
      x C p ≤ branchX I →
      -Real.sqrt (C : ℝ) * branchE I J (x C p) - η * Real.sqrt (C : ℝ) ≤
        Real.log (analyticE s p.n p.bits) := by
  obtain ⟨c₀pos, hlegcoef⟩ := hleg
  obtain ⟨wmin, wmax, hwmin, hwmax, hwle⟩ := weightedQ_bounds hs0 hs8
  have hwle' : ∀ z ∈ Set.Icc (-1 : ℝ) 1, wmin ≤ weightedQ s z :=
    fun z hz => (hwle z hz).1
  have hR1 : 1 < CD005Envelope.R s := CD005Envelope.R_gt_one hs0 hs8
  set r : ℝ := CD005Envelope.poleRz (CD005Envelope.R s) with hrdef
  have hrpos : 0 < r := CD005Envelope.poleRz_pos hR1
  have hrlt : r < 1 := CD005Envelope.poleRz_lt_one hR1
  set L : ℝ := Real.log (1 / r) with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]
    apply Real.log_pos
    rw [one_div]
    exact one_lt_inv_iff₀.mpr ⟨hrpos, hrlt⟩
  have hlogr : Real.log r = -L := by
    rw [hLdef, one_div, Real.log_inv]
    ring
  set K0 : ℝ := Real.log c₀ - (3 / 2) * L + (1 / 2) * Real.log wmin with hK0def
  obtain ⟨Cbig, hCbig⟩ := exists_nat_gt (max ((-(2 * K0 / η)) ^ 2) (1 : ℝ))
  refine ⟨max Cbig 1, by positivity, ?_⟩
  intro C hC p hp hxle
  have hCbig_le : Cbig ≤ C := (le_max_left _ _).trans hC
  have hC1 : 1 ≤ C := (le_max_right _ _).trans hC
  have hCpos : 0 < C := by omega
  have hCreal_gt : (-(2 * K0 / η)) ^ 2 < (C : ℝ) := by
    have hlt : max ((-(2 * K0 / η)) ^ 2) (1 : ℝ) < (Cbig : ℝ) := hCbig
    have h1 := (lt_of_le_of_lt (le_max_left _ _) hlt)
    have h2 : (Cbig : ℝ) ≤ (C : ℝ) := by exact_mod_cast hCbig_le
    linarith
  have hsqrt_ge : - (2 * K0 / η) ≤ Real.sqrt (C : ℝ) := by
    have hsq : (-(2 * K0 / η)) ^ 2 ≤ (Real.sqrt (C : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have habs := (sq_le_sq.mp hsq)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (C : ℝ) := Real.sqrt_nonneg _
    rw [abs_of_nonneg hsqrt_nonneg] at habs
    have hleabs : -(2 * K0 / η) ≤ |-(2 * K0 / η)| := le_abs_self _
    linarith
  have hK0ge : -K0 ≤ (η / 2) * Real.sqrt (C : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : 0 ≤ η / 2)
    have hsimp : (η / 2) * (-(2 * K0 / η)) = -K0 := by
      field_simp [hη.ne']
    linarith
  have hB : 1 ≤ p.bits := by
    have h0 : 0 < p.bits := hp.1
    omega
  have hpowpos : 0 < r ^ (p.n + 2) := pow_pos hrpos _
  have hsqrtarg : 0 < wmin * (2 * (p.n : ℝ) + 3) / 2 := by positivity
  have hsqrtpos : 0 < Real.sqrt (wmin * (2 * (p.n : ℝ) + 3) / 2) :=
    Real.sqrt_pos.mpr hsqrtarg
  have hcoef := hlegcoef p.n
  have hn1pos : 0 < Real.sqrt ((p.n + 1 : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    have : (0 : ℝ) < (p.n : ℝ) + 1 := by positivity
    simpa using this
  have hcoef_mult : c₀ * r ^ (p.n + 2) ≤
      |legTargetCoeff s (p.n + 1)| * Real.sqrt ((p.n + 1 : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcoef hn1pos.le
    rw [div_mul_cancel₀ _ hn1pos.ne'] at this
    exact this
  have hpair := analyticE_ge_legTargetCoeff hs0 hs8 hB hwmin hwle' (n := p.n) (B := p.bits)
  have hsqrt_ineq : Real.sqrt wmin * Real.sqrt ((p.n + 1 : ℕ) : ℝ) ≤
      Real.sqrt (wmin * (2 * (p.n : ℝ) + 3) / 2) := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ wmin)]
    apply Real.sqrt_le_sqrt
    have hn0 : (0 : ℝ) ≤ (p.n : ℝ) := by positivity
    push_cast
    nlinarith
  have hprod_le : c₀ * r ^ (p.n + 2) * Real.sqrt wmin ≤
      |legTargetCoeff s (p.n + 1)| *
        Real.sqrt (wmin * (2 * (p.n : ℝ) + 3) / 2) := by
    calc c₀ * r ^ (p.n + 2) * Real.sqrt wmin
        = (c₀ * r ^ (p.n + 2)) * Real.sqrt wmin := by ring
      _ ≤ (|legTargetCoeff s (p.n + 1)| * Real.sqrt ((p.n + 1 : ℕ) : ℝ)) *
            Real.sqrt wmin := by
          apply mul_le_mul_of_nonneg_right hcoef_mult (Real.sqrt_nonneg _)
      _ = |legTargetCoeff s (p.n + 1)| *
            (Real.sqrt wmin * Real.sqrt ((p.n + 1 : ℕ) : ℝ)) := by ring
      _ ≤ |legTargetCoeff s (p.n + 1)| *
            Real.sqrt (wmin * (2 * (p.n : ℝ) + 3) / 2) := by
          apply mul_le_mul_of_nonneg_left hsqrt_ineq (abs_nonneg _)
  have hAE_lower : c₀ * r ^ (p.n + 2) * Real.sqrt wmin ≤
      analyticE s p.n p.bits := hprod_le.trans hpair
  have hsqrtwpos : 0 < Real.sqrt wmin := Real.sqrt_pos.mpr hwmin
  have hAE_pos : 0 < analyticE s p.n p.bits := by
    have hpos : 0 < c₀ * r ^ (p.n + 2) * Real.sqrt wmin :=
      mul_pos (mul_pos c₀pos hpowpos) hsqrtwpos
    exact lt_of_lt_of_le hpos hAE_lower
  have hlog_le : Real.log (c₀ * r ^ (p.n + 2) * Real.sqrt wmin) ≤
      Real.log (analyticE s p.n p.bits) :=
    Real.log_le_log (mul_pos (mul_pos c₀pos hpowpos) hsqrtwpos) hAE_lower
  have hlog_lhs : Real.log (c₀ * r ^ (p.n + 2) * Real.sqrt wmin) =
      Real.log c₀ + ((p.n : ℝ) + 2) * Real.log r + (1 / 2) * Real.log wmin := by
    have h1 : c₀ * r ^ (p.n + 2) ≠ 0 := by positivity
    have h2 : Real.sqrt wmin ≠ 0 := hsqrtwpos.ne'
    rw [Real.log_mul h1 h2, Real.log_mul c₀pos.ne' (ne_of_gt hpowpos),
      Real.log_pow, Real.log_sqrt hwmin.le]
    push_cast
    ring
  have hexpand_le : Real.log c₀ + ((p.n : ℝ) + 2) * Real.log r +
      (1 / 2) * Real.log wmin ≤ Real.log (analyticE s p.n p.bits) := by
    have hle' := hlog_le
    rw [hlog_lhs] at hle'
    exact hle'
  have hxdef : x C p = (samples p : ℝ) / Real.sqrt (C : ℝ) := rfl
  have hsamples : (samples p : ℝ) = 2 * (p.n : ℝ) + 1 := by
    unfold samples
    push_cast
    ring
  have hsqrtposC : 0 < Real.sqrt (C : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hxeq : x C p * Real.sqrt (C : ℝ) = 2 * (p.n : ℝ) + 1 := by
    rw [hxdef, hsamples]
    field_simp [hsqrtposC.ne']
  have hn_eq : (p.n : ℝ) + 2 = (x C p * Real.sqrt (C : ℝ)) / 2 + 3 / 2 := by
    linarith
  have hprod_log_mul : ((p.n : ℝ) + 2) * Real.log r =
      -Real.sqrt (C : ℝ) * (x C p / 2) * L - (3 / 2) * L := by
    rw [hlogr, hn_eq]
    ring
  have hxpos : 0 < x C p := CD005Gap.x_pos hCpos p
  have hLJ : -Real.sqrt (C : ℝ) * (x C p / 2) * J ≤
      -Real.sqrt (C : ℝ) * (x C p / 2) * L := by
    have hdiff : 0 ≤ J - L := by linarith
    have hprod : 0 ≤ Real.sqrt (C : ℝ) * (x C p / 2) * (J - L) := by positivity
    nlinarith
  have hrhs_ge : -Real.sqrt (C : ℝ) * (J * x C p / 2) + K0 ≤
      Real.log c₀ + ((p.n : ℝ) + 2) * Real.log r + (1 / 2) * Real.log wmin := by
    rw [hprod_log_mul]
    have h1 : -Real.sqrt (C : ℝ) * (J * x C p / 2) =
        -Real.sqrt (C : ℝ) * (x C p / 2) * J := by ring
    have hK0eq : Real.log c₀ - (3 / 2) * L + (1 / 2) * Real.log wmin = K0 := rfl
    linarith [h1, hLJ, hK0eq]
  have hexpand_lower : -Real.sqrt (C : ℝ) * (J * x C p / 2) -
      (η / 2) * Real.sqrt (C : ℝ) ≤
      Real.log c₀ + ((p.n : ℝ) + 2) * Real.log r + (1 / 2) * Real.log wmin := by
    have h1 : -(η / 2) * Real.sqrt (C : ℝ) ≤ K0 := by linarith [hK0ge]
    linarith [hrhs_ge, h1]
  have hlog_ge : -Real.sqrt (C : ℝ) * (J * x C p / 2) -
      (η / 2) * Real.sqrt (C : ℝ) ≤ Real.log (analyticE s p.n p.bits) :=
    hexpand_lower.trans hexpand_le
  have hbranch := branchE_eq_J_mul_half_of_le_branchX (I := I) (J := J) hI hxpos hxle
  rw [hbranch]
  have hstep : (η / 2) * Real.sqrt (C : ℝ) ≤ η * Real.sqrt (C : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith : η / 2 ≤ η) (Real.sqrt_nonneg _)
  have hle : -Real.sqrt (C : ℝ) * (J * x C p / 2) - η * Real.sqrt (C : ℝ) ≤
      -Real.sqrt (C : ℝ) * (J * x C p / 2) - (η / 2) * Real.sqrt (C : ℝ) := by
    linarith [hstep]
  exact hle.trans hlog_ge

#print axioms CD005ScalarEnvelope.legTargetCoeff_eq_sub
#print axioms CD005ScalarEnvelope.approxE_ge_legTargetCoeff
#print axioms CD005ScalarEnvelope.analyticE_ge_legTargetCoeff
#print axioms CD005ScalarEnvelope.small_x_log_analyticE_ge

/-- Small-allocation pole-rate form: the weak-envelope rate is
`(log (1 / poleRz R)) * x / 2`, attained by the unconstrained branch. -/
theorem small_x_log_analyticE_ge_poleRate
    {s I η : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {c₀ : ℝ} (hleg : TargetLegendreLower s c₀)
    (hI : 0 < I) (hη : 0 < η) :
    ∃ C0 : ℕ, 0 < C0 ∧ ∀ C : ℕ, C0 ≤ C → ∀ p : Plan, allowed C p →
      x C p ≤ branchX I →
      -Real.sqrt (C : ℝ) *
          (Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) * x C p / 2) -
        η * Real.sqrt (C : ℝ) ≤ Real.log (analyticE s p.n p.bits) := by
  have hR1 : 1 < CD005Envelope.R s := CD005Envelope.R_gt_one hs0 hs8
  have hrpos : 0 < CD005Envelope.poleRz (CD005Envelope.R s) :=
    CD005Envelope.poleRz_pos hR1
  have hrlt : CD005Envelope.poleRz (CD005Envelope.R s) < 1 :=
    CD005Envelope.poleRz_lt_one hR1
  have hLpos : 0 < Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) := by
    apply Real.log_pos
    rw [one_div]
    exact one_lt_inv_iff₀.mpr ⟨hrpos, hrlt⟩
  obtain ⟨C0, hC0, hmain⟩ :=
    small_x_log_analyticE_ge (J := Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)))
      hs0 hs8 hleg hI hLpos le_rfl hη
  refine ⟨C0, hC0, ?_⟩
  intro C hC p hp hxle
  have hCpos : 0 < C := by
    have h1 : 0 < C0 := hC0
    omega
  have hxpos : 0 < x C p := CD005Gap.x_pos hCpos p
  have h := hmain C hC p hp hxle
  have hbranch := branchE_eq_J_mul_half_of_le_branchX
    (I := I) (J := Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)))
    hI hxpos hxle
  rwa [hbranch] at h

#print axioms CD005ScalarEnvelope.small_x_log_analyticE_ge_poleRate

/-- Radius form matching m6's three-regime `hLowerSmall` slot: small
allocations of an optimal plan satisfy the unconstrained-pole rate. -/
theorem small_x_radius_lower_of_leg
    {s I η : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {c₀ : ℝ} (hleg : TargetLegendreLower s c₀) (hI : 0 < I) (hη : 0 < η) :
    ∃ C0 : ℕ, 0 < C0 ∧ ∀ C : ℕ, C0 ≤ C → ∀ p : Plan, optimal s C p →
      x C p < branchX I →
      0 < radius s p ∧
        -Real.sqrt (C : ℝ) *
            (Real.log (1 / CD005Envelope.poleRz (CD005Envelope.R s)) * x C p / 2) -
          η * Real.sqrt (C : ℝ) ≤ Real.log (radius s p) := by
  obtain ⟨C0, hC0, hmain⟩ :=
    small_x_log_analyticE_ge_poleRate (I := I) hs0 hs8 hleg hI hη
  refine ⟨C0, hC0, ?_⟩
  intro C hC p hp hxlt
  have hB : 1 ≤ p.bits := by
    have h0 : 0 < p.bits := hp.1.1
    omega
  have hAn : 0 < analyticE s p.n p.bits := analyticEPositive hs0 hs8 hB
  have hplan : Plan.mk p.n p.bits = p := by cases p; rfl
  have hge : analyticE s p.n p.bits ≤ radius s p := by
    have h := analyticE_le_radius hs0 hs8 p.n p.bits hB
    rwa [hplan] at h
  have hradpos : 0 < radius s p := lt_of_lt_of_le hAn hge
  have hlog : Real.log (analyticE s p.n p.bits) ≤ Real.log (radius s p) :=
    Real.log_le_log hAn hge
  exact ⟨hradpos, (hmain C hC p hp.1 (le_of_lt hxlt)).trans hlog⟩

#print axioms CD005ScalarEnvelope.small_x_radius_lower_of_leg

end CD005ScalarEnvelope
