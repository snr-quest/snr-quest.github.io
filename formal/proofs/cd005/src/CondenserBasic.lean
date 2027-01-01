import ResearchTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Fourier.AddCircle
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Condenser

/-- Left endpoint of the image of the full cosine interval. -/
def Acoef (s : ℝ) : ℝ :=
  -((1 + Real.cos (π / 8) * Real.cos (π * s)) /
    (Real.sin (π / 8) * Real.sin (π * s)))

/-- Right endpoint of the image of the full cosine interval. -/
def Rcoef (s : ℝ) : ℝ :=
  (1 - Real.cos (π / 8) * Real.cos (π * s)) /
    (Real.sin (π / 8) * Real.sin (π * s))

/-- The quartic with branch points `A < c < -1 < 1`. -/
def Q (A c t : ℝ) : ℝ := (t - A) * (t - c) * (t * t - 1)

/-- The scalar integral `I(c,s)` over the gap `[c,-1]`. -/
def Iint (A c : ℝ) : ℝ :=
  ∫ t in c..(-1), Real.sqrt (t - c) / Real.sqrt ((t - A) * (t * t - 1))

/-- The scalar integral `J(c,s)` over the right exterior gap `[1,R]`. -/
def Jint (A R c : ℝ) : ℝ :=
  ∫ t in (1)..R, Real.sqrt (t - c) / Real.sqrt ((t - A) * (t * t - 1))

/-- The denominator integral `D0 = ∫_c^{-1} Q^{-1/2}`. -/
def D0 (A c : ℝ) : ℝ :=
  ∫ t in c..(-1), 1 / Real.sqrt (Q A c t)

/-- The first-moment integral `D1 = ∫_c^{-1} t Q^{-1/2}`. -/
def D1 (A c : ℝ) : ℝ :=
  ∫ t in c..(-1), t / Real.sqrt (Q A c t)

/-- The mean point `r = D1 / D0`. -/
def rmean (A c : ℝ) : ℝ := D1 A c / D0 A c

/-- The condenser measure density on `K_c = [A,c] ∪ [-1,1]`. -/
def muDens (A c t : ℝ) : ℝ :=
  |t - c| / (π * Real.sqrt (-Q A c t))

/-! ### Elementary trigonometric endpoint bounds for `0 < s < 1/8` -/

lemma lambda_pos : 0 < π / 8 := by positivity

lemma sin_lambda_pos : 0 < Real.sin (π / 8) :=
  Real.sin_pos_of_pos_of_lt_pi lambda_pos (by linarith [Real.pi_pos])

lemma cos_lambda_pos : 0 < Real.cos (π / 8) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

lemma sin_ell_pos {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    0 < Real.sin (π * s) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [Real.pi_pos]

lemma cos_ell_pos {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    0 < Real.cos (π * s) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

lemma ell_lt_lambda {s : ℝ} (hs8 : s < 1 / 8) : π * s < π / 8 := by
  nlinarith [Real.pi_pos]

lemma lambda_sub_ell_pos {s : ℝ} (hs8 : s < 1 / 8) :
    0 < π / 8 - π * s := by linarith [ell_lt_lambda hs8]

lemma lambda_sub_ell_le_pi {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    π / 8 - π * s ≤ π := by
  have hpos : 0 < π * s := mul_pos Real.pi_pos hs0
  have hlt : π * s < π / 8 := ell_lt_lambda hs8
  have h : π / 8 - π * s ≤ π / 8 := by linarith
  linarith [Real.pi_pos]

lemma cos_lambda_sub_ell_lt_one {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    Real.cos (π / 8 - π * s) < 1 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := π / 8 - π * s)
    (le_refl 0) (lambda_sub_ell_le_pi hs0 hs8) (lambda_sub_ell_pos hs8)
  simpa using h

lemma cos_lambda_add_ell_pos {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    0 < Real.cos (π / 8 + π * s) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

/-- For `0 < s < 1/8`, the condenser has `A(s) < -1`. -/
lemma Acoef_lt_neg_one {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    Acoef s < -1 := by
  have hsin := sin_lambda_pos
  have hcos := cos_lambda_pos
  have hsinl := sin_ell_pos hs0 hs8
  have hcosl := cos_ell_pos hs0 hs8
  have hden : 0 < Real.sin (π / 8) * Real.sin (π * s) := mul_pos hsin hsinl
  have hprod : Real.sin (π / 8) * Real.sin (π * s) <
      Real.cos (π / 8) * Real.cos (π * s) := by
    have hcosadd := cos_lambda_add_ell_pos hs0 hs8
    have hid : Real.cos (π / 8 + π * s) =
        Real.cos (π / 8) * Real.cos (π * s) - Real.sin (π / 8) * Real.sin (π * s) := by
      rw [Real.cos_add]
    linarith
  have h1 : 1 < (1 + Real.cos (π / 8) * Real.cos (π * s)) /
      (Real.sin (π / 8) * Real.sin (π * s)) := by
    rw [one_lt_div hden]
    nlinarith only [hprod, hsinl, hcos, hcosl]
  dsimp [Acoef]
  linarith

/-- For `0 < s < 1/8`, the condenser has `1 < R(s)`. -/
lemma one_lt_Rcoef {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    1 < Rcoef s := by
  have hsin := sin_lambda_pos
  have hsinl := sin_ell_pos hs0 hs8
  have hden : 0 < Real.sin (π / 8) * Real.sin (π * s) := mul_pos hsin hsinl
  have hcosdif : Real.cos (π / 8 - π * s) < 1 := cos_lambda_sub_ell_lt_one hs0 hs8
  have hid : Real.cos (π / 8 - π * s) =
      Real.cos (π / 8) * Real.cos (π * s) + Real.sin (π / 8) * Real.sin (π * s) := by
    rw [Real.cos_sub]
  have hprod : Real.cos (π / 8) * Real.cos (π * s) +
      Real.sin (π / 8) * Real.sin (π * s) < 1 := by
    rw [← hid]; exact hcosdif
  have hnum : Real.sin (π / 8) * Real.sin (π * s) <
      1 - Real.cos (π / 8) * Real.cos (π * s) := by linarith
  have h1 : 1 < (1 - Real.cos (π / 8) * Real.cos (π * s)) /
      (Real.sin (π / 8) * Real.sin (π * s)) := by
    rw [one_lt_div hden]
    exact hnum
  dsimp [Rcoef]
  exact h1

lemma Acoef_lt_neg_one_and_one_lt_Rcoef {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) :
    Acoef s < -1 ∧ 1 < Rcoef s :=
  ⟨Acoef_lt_neg_one hs0 hs8, one_lt_Rcoef hs0 hs8⟩

/-! ### Sign table for the quartic `Q` -/

lemma Q_pos_on_gap {A c t : ℝ} (_hAc : A < c) (_hc1 : c < -1)
    (hct : c < t) (ht1 : t < -1) : 0 < Q A c t := by
  have h1 : 0 < t - A := by linarith
  have h2 : 0 < t - c := by linarith
  have h3 : 0 < t * t - 1 := by nlinarith
  dsimp [Q]
  positivity

lemma Q_neg_on_left_plate {A c t : ℝ} (_hAc : A < c) (_hc1 : c < -1)
    (hAt : A < t) (htc : t < c) : Q A c t < 0 := by
  have h1 : 0 < t - A := by linarith
  have h2 : t - c < 0 := by linarith
  have h3 : 0 < t * t - 1 := by nlinarith
  dsimp [Q]
  have h23 : (t - c) * (t * t - 1) < 0 := mul_neg_of_neg_of_pos h2 h3
  nlinarith [mul_pos h1 (neg_pos.mpr h23)]

lemma Q_neg_on_right_plate {A c t : ℝ} (_hAc : A < c) (_hc1 : c < -1)
    (h1lt : -1 < t) (ht1 : t < 1) : Q A c t < 0 := by
  have h1 : 0 < t - A := by linarith
  have h2 : 0 < t - c := by linarith
  have h3 : t * t - 1 < 0 := by nlinarith
  dsimp [Q]
  have h23 : (t - c) * (t * t - 1) < 0 := mul_neg_of_pos_of_neg h2 h3
  nlinarith [mul_pos h1 (neg_pos.mpr h23)]

lemma Q_pos_on_right_exterior {A c t : ℝ} (_hAc : A < c) (_hc1 : c < -1)
    (ht1 : 1 < t) : 0 < Q A c t := by
  have h1 : 0 < t - A := by linarith
  have h2 : 0 < t - c := by linarith
  have h3 : 0 < t * t - 1 := by nlinarith
  dsimp [Q]
  positivity

lemma muDens_pos_left {A c t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hAt : A < t) (htc : t < c) : 0 < muDens A c t := by
  have hQneg : Q A c t < 0 := Q_neg_on_left_plate hAc hc1 hAt htc
  have hnegQ : 0 < -Q A c t := by linarith
  have hsq : 0 < Real.sqrt (-Q A c t) := Real.sqrt_pos.mpr hnegQ
  have hcminus : 0 < c - t := by linarith
  have habs : |t - c| = c - t := by
    rw [abs_of_neg (by linarith)]
    ring
  dsimp [muDens]
  rw [habs]
  positivity

lemma muDens_pos_right {A c t : ℝ} (hAc : A < c) (hc1 : c < -1)
    (h1t : -1 < t) (ht1 : t < 1) : 0 < muDens A c t := by
  have hQneg : Q A c t < 0 := Q_neg_on_right_plate hAc hc1 h1t ht1
  have hnegQ : 0 < -Q A c t := by linarith
  have hsq : 0 < Real.sqrt (-Q A c t) := Real.sqrt_pos.mpr hnegQ
  have htminus : 0 < t - c := by linarith
  have habs : |t - c| = t - c := abs_of_pos htminus
  dsimp [muDens]
  rw [habs]
  positivity

/-! ### Algebraic identities relating the scalar integrals -/

lemma sqrt_Q_eq_sqrt_mul_sqrt {A c t : ℝ} (hAt : 0 ≤ t - A) (htc : 0 ≤ t - c)
    (_ht2 : 0 ≤ t * t - 1) :
    Real.sqrt (Q A c t) =
      Real.sqrt (t - A) * Real.sqrt (t - c) * Real.sqrt (t * t - 1) := by
  dsimp [Q]
  rw [Real.sqrt_mul (mul_nonneg hAt htc)]
  rw [Real.sqrt_mul hAt]

/-- The `I` integral equals `∫ (t-c)/√Q` on the open gap `(c,-1)`. -/
lemma Iint_eq_integral_Q {A c : ℝ} (_hAc : A < c) (_hc1 : c < -1) :
    Iint A c = ∫ t in c..(-1), (t - c) / Real.sqrt (Q A c t) := by
  apply intervalIntegral.integral_congr_uIoo (g := fun t => (t - c) / Real.sqrt (Q A c t))
  intro t ht
  have hc_le : c ≤ -1 := le_of_lt _hc1
  rw [Set.uIoo_of_le hc_le] at ht
  have htc : c < t := ht.1
  have ht1 : t < -1 := ht.2
  have hAt : 0 ≤ t - A := by linarith
  have h1 : 0 ≤ t - c := by linarith
  have h2 : 0 ≤ t * t - 1 := by nlinarith
  have hsA : 0 < Real.sqrt (t - A) := Real.sqrt_pos.mpr (by linarith)
  have hsc : 0 < Real.sqrt (t - c) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt (t * t - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hsqc : Real.sqrt (t - c) * Real.sqrt (t - c) = t - c :=
    Real.mul_self_sqrt h1
  dsimp [Iint]
  rw [sqrt_Q_eq_sqrt_mul_sqrt hAt h1 h2]
  rw [Real.sqrt_mul hAt]
  calc
    Real.sqrt (t - c) / (Real.sqrt (t - A) * Real.sqrt (t * t - 1))
        = (Real.sqrt (t - c) * Real.sqrt (t - c)) /
            (Real.sqrt (t - A) * Real.sqrt (t * t - 1) * Real.sqrt (t - c)) := by
          field_simp [hsA.ne', hsc.ne', hs2.ne']
    _ = (t - c) / (Real.sqrt (t - A) * Real.sqrt (t * t - 1) * Real.sqrt (t - c)) := by
          rw [hsqc]
    _ = (t - c) / (Real.sqrt (t - A) * Real.sqrt (t - c) * Real.sqrt (t * t - 1)) := by
          ring_nf

/-- The decomposition `I = D1 - c D0` (m6 equation (2.2)). -/
lemma Iint_eq_D1_sub_c_mul_D0 {A c : ℝ} (hAc : A < c) (hc1 : c < -1)
    (h0 : IntervalIntegrable (fun t => 1 / Real.sqrt (Q A c t)) volume c (-1))
    (h1 : IntervalIntegrable (fun t => t / Real.sqrt (Q A c t)) volume c (-1)) :
    Iint A c = D1 A c - c * D0 A c := by
  rw [Iint_eq_integral_Q hAc hc1]
  have hsub : (fun t => (t - c) / Real.sqrt (Q A c t)) =
      fun t => t / Real.sqrt (Q A c t) - c * (1 / Real.sqrt (Q A c t)) := by
    funext t; ring
  rw [hsub, intervalIntegral.integral_sub h1 (IntervalIntegrable.const_mul h0 c)]
  rw [intervalIntegral.integral_const_mul]
  rfl

/-- On `[1,R]`, the `J` integrand is `(t-c)/√Q`. -/
lemma Jint_eq_integral_Q {A R c : ℝ} (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R) :
    Jint A R c = ∫ t in (1)..R, (t - c) / Real.sqrt (Q A c t) := by
  apply intervalIntegral.integral_congr_uIoo (g := fun t => (t - c) / Real.sqrt (Q A c t))
  intro t ht
  have h1R : (1 : ℝ) ≤ R := le_of_lt hR1
  rw [Set.uIoo_of_le h1R] at ht
  have h1t : 1 < t := ht.1
  have htR : t < R := ht.2
  have hAt : 0 ≤ t - A := by linarith
  have htc : 0 ≤ t - c := by linarith
  have ht2 : 0 ≤ t * t - 1 := by nlinarith
  have hsA : 0 < Real.sqrt (t - A) := Real.sqrt_pos.mpr (by linarith)
  have hsc : 0 < Real.sqrt (t - c) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt (t * t - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hsqc : Real.sqrt (t - c) * Real.sqrt (t - c) = t - c :=
    Real.mul_self_sqrt htc
  dsimp [Jint]
  rw [sqrt_Q_eq_sqrt_mul_sqrt hAt htc ht2]
  rw [Real.sqrt_mul hAt]
  calc
    Real.sqrt (t - c) / (Real.sqrt (t - A) * Real.sqrt (t * t - 1))
        = (Real.sqrt (t - c) * Real.sqrt (t - c)) /
            (Real.sqrt (t - A) * Real.sqrt (t * t - 1) * Real.sqrt (t - c)) := by
          field_simp [hsA.ne', hsc.ne', hs2.ne']
    _ = (t - c) / (Real.sqrt (t - A) * Real.sqrt (t * t - 1) * Real.sqrt (t - c)) := by
          rw [hsqc]
    _ = (t - c) / (Real.sqrt (t - A) * Real.sqrt (t - c) * Real.sqrt (t * t - 1)) := by
          ring_nf

/-- Uniform decomposition `J = G_r + (r-c) ω` for any `r`. -/
lemma Jint_decomp {A R c r : ℝ} (hAc : A < c) (hc1 : c < -1) (hR1 : 1 < R)
    (hG : IntervalIntegrable (fun t => (t - r) / Real.sqrt (Q A c t)) volume 1 R)
    (hW : IntervalIntegrable (fun t => 1 / Real.sqrt (Q A c t)) volume 1 R) :
    Jint A R c = (∫ t in (1)..R, (t - r) / Real.sqrt (Q A c t)) +
      (r - c) * (∫ t in (1)..R, 1 / Real.sqrt (Q A c t)) := by
  rw [Jint_eq_integral_Q hAc hc1 hR1]
  have hsub : (fun t => (t - c) / Real.sqrt (Q A c t)) =
      fun t => (t - r) / Real.sqrt (Q A c t) +
        (r - c) * (1 / Real.sqrt (Q A c t)) := by
    funext t; ring
  rw [hsub, intervalIntegral.integral_add hG (IntervalIntegrable.const_mul hW (r - c)),
    intervalIntegral.integral_const_mul]

#print axioms CD005Condenser.Acoef_lt_neg_one
#print axioms CD005Condenser.Iint_eq_D1_sub_c_mul_D0
#print axioms CD005Condenser.Jint_decomp

end CD005Condenser
