import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Scalar

lemma hasDerivAt_sub_pow_div (a : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y - a) ^ (k + 1) / ((k : ℝ) + 1)) ((x - a) ^ k) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y - a) ^ (k + 1))
      (((k : ℝ) + 1) * (x - a) ^ k) x := by
    have h := (hasDerivAt_pow (k + 1) (x - a)).comp x ((hasDerivAt_id x).sub_const a)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using h
  have h2 := h1.div_const ((k : ℝ) + 1)
  convert h2 using 1
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma integral_sub_pow {a b : ℝ} (k : ℕ) :
    (∫ x in a..b, (x - a) ^ k) = (b - a) ^ (k + 1) / ((k : ℝ) + 1) := by
  have hderiv : deriv (fun x : ℝ => (x - a) ^ (k + 1) / ((k : ℝ) + 1)) = fun x => (x - a) ^ k := by
    funext x; exact (hasDerivAt_sub_pow_div a k x).deriv
  rw [intervalIntegral.integral_deriv_eq_sub' _ hderiv]
  · simp
  · intro x _; exact (hasDerivAt_sub_pow_div a k x).differentiableAt
  · exact ((continuousOn_id.sub continuousOn_const).pow k)

lemma taylor2_eq (f : ℝ → ℝ) (s : Set ℝ) (a x : ℝ) :
    taylorWithinEval f 2 s a x =
      f a + (x - a) * iteratedDerivWithin 1 f s a +
        (x - a) ^ 2 / 2 * iteratedDerivWithin 2 f s a := by
  rw [taylorWithinEval_succ]
  rw [taylorWithinEval_succ]
  rw [taylor_within_zero_eval]
  simp only [smul_eq_mul]
  ring_nf


/-- Pointwise Taylor remainder bound for order 2. -/
lemma taylor2_remainder_bound {f : ℝ → ℝ} {a b M : ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Icc a b))
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDerivWithin 3 f (Set.Icc a b) y| ≤ M) :
    ∀ x ∈ Set.Icc a b,
      |f x - taylorWithinEval f 2 (Set.Icc a b) a x| ≤ M * (x - a) ^ 3 / 2 := by
  intro x hx
  have hf3 : ContDiffOn ℝ ((2 : ℕ) + 1) f (Set.Icc a b) := hf.of_le (by norm_num)
  have hb := taylor_mean_remainder_bound (f := f) (a := a) (b := b) (C := M) (x := x)
    (n := 2) hf3 hx (fun y hy => hM y hy)
  rw [Real.norm_eq_abs] at hb
  simpa using hb

lemma continuousOn_taylor2 (f : ℝ → ℝ) (s : Set ℝ) (a : ℝ) :
    ContinuousOn (fun x => taylorWithinEval f 2 s a x) s := by
  have hp : Continuous (fun x : ℝ => f a + (x - a) * iteratedDerivWithin 1 f s a +
      (x - a) ^ 2 / 2 * iteratedDerivWithin 2 f s a) := by fun_prop
  refine hp.continuousOn.congr (fun x _ => ?_)
  exact taylor2_eq f s a x

/-- Order-2 Taylor quadrature at the left endpoint: if `f` is `C^3` on `[a,b]`
and `|f'''| ≤ M` there, then
`|∫_a^b f - ((b-a) f a + (b-a)^2/2 f' a + (b-a)^3/6 f'' a)| ≤ M (b-a)^4 / 8`,
with derivatives taken within `[a,b]`. -/
theorem taylor_quad_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Set.Icc a b))
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDerivWithin 3 f (Set.Icc a b) y| ≤ M) :
    |(∫ x in a..b, f x) -
      ((b - a) * f a + (b - a) ^ 2 / 2 * iteratedDerivWithin 1 f (Set.Icc a b) a +
        (b - a) ^ 3 / 6 * iteratedDerivWithin 2 f (Set.Icc a b) a)| ≤
      M * (b - a) ^ 4 / 8 := by
  set s := Set.Icc a b with hs
  have hle : a ≤ b := hab.le
  have hfcont : ContinuousOn f s := hf.continuousOn
  have hTcont : ContinuousOn (fun x => taylorWithinEval f 2 s a x) s :=
    continuousOn_taylor2 f s a
  have hint_f : IntervalIntegrable f volume a b := by
    have h := hfcont.intervalIntegrable_of_Icc (μ := volume) hle
    exact h
  have hint_T : IntervalIntegrable (fun x => taylorWithinEval f 2 s a x) volume a b :=
    hTcont.intervalIntegrable_of_Icc (μ := volume) hle
  have hint_R : IntervalIntegrable (fun x => f x - taylorWithinEval f 2 s a x) volume a b :=
    hint_f.sub hint_T
  have hsub : (∫ x in a..b, f x) - (∫ x in a..b, taylorWithinEval f 2 s a x) =
      ∫ x in a..b, (f x - taylorWithinEval f 2 s a x) := by
    rw [← intervalIntegral.integral_sub hint_f hint_T]
  -- integral of the Taylor polynomial
  have hTint : (∫ x in a..b, taylorWithinEval f 2 s a x) =
      (b - a) * f a + (b - a) ^ 2 / 2 * iteratedDerivWithin 1 f s a +
        (b - a) ^ 3 / 6 * iteratedDerivWithin 2 f s a := by
    have heq : (fun x => taylorWithinEval f 2 s a x) =
        (fun x : ℝ => f a + (x - a) * iteratedDerivWithin 1 f s a +
          (x - a) ^ 2 / 2 * iteratedDerivWithin 2 f s a) := by
      funext x; exact taylor2_eq f s a x
    rw [heq]
    have hi1 : IntervalIntegrable (fun x : ℝ => (x - a)) volume a b :=
      ((continuousOn_id.sub continuousOn_const).intervalIntegrable_of_Icc hle)
    have hi2 : IntervalIntegrable (fun x : ℝ => (x - a) ^ 2) volume a b :=
      (((continuousOn_id.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hle)
    have hi0 : IntervalIntegrable (fun _ : ℝ => f a) volume a b :=
      intervalIntegrable_const
    have hsplit1 : (∫ x in a..b, (f a + (x - a) * iteratedDerivWithin 1 f s a +
        (x - a) ^ 2 / 2 * iteratedDerivWithin 2 f s a)) =
        (∫ x in a..b, f a) + (∫ x in a..b, (x - a) * iteratedDerivWithin 1 f s a) +
          (∫ x in a..b, (x - a) ^ 2 / 2 * iteratedDerivWithin 2 f s a) := by
      rw [intervalIntegral.integral_add (hi0.add (hi1.mul_const _)) (hi2.div_const 2 |>.mul_const _)]
      congr 1
      exact intervalIntegral.integral_add hi0 (hi1.mul_const _)
    rw [hsplit1]
    have hI0 : (∫ x in a..b, f a) = (b - a) * f a := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]
    have hI1 : (∫ x in a..b, (x - a) * iteratedDerivWithin 1 f s a)
        = (∫ x in a..b, (x - a)) * iteratedDerivWithin 1 f s a :=
      intervalIntegral.integral_mul_const _ _
    have hI2 : (∫ x in a..b, (x - a) ^ 2 / 2 * iteratedDerivWithin 2 f s a)
        = (∫ x in a..b, (x - a) ^ 2 / 2) * iteratedDerivWithin 2 f s a :=
      intervalIntegral.integral_mul_const _ _
    rw [hI0, hI1, hI2]
    have h1 : (∫ x in a..b, (x - a)) = ((b - a) ^ 2 / 2) := by
      have h := integral_sub_pow (a := a) (b := b) 1
      have hc : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
      rw [hc] at h
      simpa using h
    rw [h1]
    have h2 : (∫ x in a..b, (x - a) ^ 2 / 2) = ((b - a) ^ 3 / 6) := by
      have he : (fun x : ℝ => (x - a) ^ 2 / 2) = fun x => (1 / 2 : ℝ) * (x - a) ^ 2 := by
        funext x; ring
      rw [he, intervalIntegral.integral_const_mul, integral_sub_pow (a := a) (b := b) 2]
      ring
    rw [h2]
  rw [← hTint, hsub]
  have h1 : |∫ x in a..b, (f x - taylorWithinEval f 2 s a x)| ≤
      ∫ x in a..b, |f x - taylorWithinEval f 2 s a x| :=
    intervalIntegral.abs_integral_le_integral_abs hle
  refine le_trans h1 ?_
  have hint_abs : IntervalIntegrable (fun x => |f x - taylorWithinEval f 2 s a x|) volume a b :=
    ((hfcont.sub hTcont).abs).intervalIntegrable_of_Icc (μ := volume) hle
  have hpoly_int : IntervalIntegrable (fun x : ℝ => (M / 2) * (x - a) ^ 3) volume a b :=
    (((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 3))).intervalIntegrable_of_Icc (μ := volume) hle)
  have hmono : (∫ x in a..b, |f x - taylorWithinEval f 2 s a x|) ≤
      ∫ x in a..b, (M / 2) * (x - a) ^ 3 := by
    refine intervalIntegral.integral_mono_on hle hint_abs hpoly_int ?_
    intro x hx
    have hx' : x ∈ s := hx
    have hr := taylor2_remainder_bound hf hM x hx'
    have he : M * (x - a) ^ 3 / 2 = (M / 2) * (x - a) ^ 3 := by ring
    linarith
  refine le_trans hmono ?_
  rw [intervalIntegral.integral_const_mul]
  rw [integral_sub_pow (a := a) (b := b) 3]
  norm_num
  apply le_of_eq
  ring

end CD005Scalar
