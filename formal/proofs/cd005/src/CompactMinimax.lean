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
open LCD005_SamplingPhaseTransition RT5

namespace CD005CompactMinimax

def epsB (B : ℕ) : ℝ := 1 / ((2 ^ B - 1 : ℕ) : ℝ)

def poly : ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → ℝ → ℝ :=
  fun {n} c w => ∑ k : Fin (n + 1), c k * Real.cos ((k.val : ℝ) * w)
def approxErr : ℝ → ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → ℝ :=
  fun s {_n : ℕ} c => Real.sqrt ((∫ w in band s, (1 - q w * poly c w) ^ 2) / π)
def quantErr : ℝ → ℕ → ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → ℝ :=
  fun s B {n} c => epsB B * gainNorm s * (∑ k : Fin (n + 1), |c k|)
def dualObj : ∀ (_s : ℝ) (p : Plan), (Fin (p.n + 1) → ℝ) → ℝ :=
  fun s p c => approxErr s c + quantErr s p.bits c
def analyticRadius : ℝ → Plan → ℝ := fun s p => sInf (Set.range (dualObj s p))

lemma bp {s w : ℝ} (hs : s < 1 / 8) (hw : w ∈ band s) : 0 < w := by
  have h := mul_pos (sub_pos.mpr hs) pi_pos
  linarith [hw.1]

lemma qc {s : ℝ} (hs : s < 1 / 8) : ContinuousOn q (band s) := by
  unfold q
  have h1 : ContinuousOn (fun w : ℝ => w / 32) (band s) := continuousOn_id.div_const _
  have h2 := continuous_sin.comp_continuousOn' h1
  exact continuousOn_const.sub (h2.div h1 fun w hw => (div_pos (bp hs hw) (by norm_num : (0:ℝ) < 32)).ne')

lemma qp {s w : ℝ} (hs : s < 1 / 8) (hw : w ∈ band s) : 0 < q w := by
  have hx : 0 < w / 32 := div_pos (bp hs hw) (by norm_num)
  rw [q, sub_pos, div_lt_one hx]
  exact sin_lt hx

lemma bl {s : ℝ} (hs : 0 < s) : (1 / 8 - s) * π < (1 / 8 + s) * π := by
  nlinarith [pi_pos]

lemma vb {s : ℝ} (hs : 0 < s) : volume.real (band s) = 2 * s * π := by
  rw [band, volume_real_Icc_of_le (bl hs).le]; ring

lemma sp {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hpos : ∀ x ∈ Set.Icc a b, 0 < f x) : 0 < ∫ x in Set.Icc a b, f x := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] f :=
    (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => (hpos x hx).le)
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnn hf.integrableOn_Icc).2 ?_
  rw [Set.inter_eq_right.mpr (fun x hx => (hpos x hx).ne'), volume_Icc]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)

lemma qq {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 8) : 0 < ∫ w in band s, q w ^ 2 := by
  apply sp (bl hs0) ((qc hs).pow 2); intro w hw
  exact pow_pos (qp hs hw) 2

lemma gp {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 8) : 0 < gainNorm s := by
  rw [gainNorm]
  exact sqrt_pos.2 (div_pos (qq hs0 hs) pi_pos)

lemma dp {B : ℕ} (hB : 1 ≤ B) : (0 : ℝ) < ((2 ^ B - 1 : ℕ) : ℝ) := by
  apply Nat.cast_pos.mpr
  have h := pow_succ 2 (B - 1)
  rw [show (B - 1) + 1 = B by omega] at h
  have hp : 0 < 2 ^ (B - 1) := pow_pos (by norm_num) _
  rw [h]; omega

lemma epsB_pos {B : ℕ} (hB : 1 ≤ B) : 0 < epsB B := one_div_pos.mpr (dp hB)

lemma U6 {s : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (band s)) :
    IntegrableOn g (band s) (μ := volume) := by
  have hg' : ContinuousOn g (Set.Icc ((1 / 8 - s) * π) ((1 / 8 + s) * π)) := by
    simpa [band] using hg
  have h := hg'.integrableOn_Icc (μ := volume)
  simpa [band] using h

lemma U19 (s : ℝ) (j : ℤ) {g : ℝ → ℝ} :
    residual s (fun w => (g w : ℂ)) j =
      (∫ w in band s, q w * (g w * Real.cos ((j : ℝ) * w))) / (π * gainNorm s) := by
  unfold LCD005_SamplingPhaseTransition.residual
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro w hw
  dsimp only
  rw [Complex.exp_ofReal_mul_I, Complex.mul_re]
  have hre : ((Real.cos ((j : ℝ) * w) : ℂ) +
      (Real.sin ((j : ℝ) * w) : ℂ) * Complex.I).re = Real.cos ((j : ℝ) * w) := by
    rw [Complex.add_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
  rw [hre]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma admissible_ofReal {s : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (band s))
    (hint : (∫ w in band s, g w ^ 2) / π ≤ 1) :
    admissible s (fun w => (g w : ℂ)) := by
  have hc : ContinuousOn (fun w : ℝ => (g w : ℂ)) (band s) :=
    Complex.continuous_ofReal.comp_continuousOn hg
  have hcIcc : ContinuousOn (fun w : ℝ => (g w : ℂ))
      (Set.Icc ((1 / 8 - s) * π) ((1 / 8 + s) * π)) := by
    simpa [band] using hc
  have hFint : IntegrableOn (fun w : ℝ => (g w : ℂ)) (band s) (μ := volume) := by
    have h := hcIcc.integrableOn_Icc (μ := volume)
    simpa [band] using h
  have hreal_cont : ContinuousOn (fun w : ℝ => g w ^ 2) (band s) := by
    have h := hg.mul hg
    convert h using 1
    funext w; rw [Pi.mul_apply]; ring
  have heqfun : (fun w : ℝ => ‖(g w : ℂ)‖ ^ 2) = fun w => g w ^ 2 := by
    funext w
    rw [Complex.norm_real, norm_eq_abs, sq_abs]
  have hF2int : IntegrableOn (fun w : ℝ => ‖(g w : ℂ)‖ ^ 2) (band s) (μ := volume) := by
    rw [heqfun]
    exact U6 hreal_cont
  refine ⟨hFint, hF2int, ?_⟩
  rw [div_le_one pi_pos]
  rw [heqfun]
  exact (div_le_one pi_pos).mp hint

lemma admissible_neg {s : ℝ} {F : ℝ → ℂ} (hF : admissible s F) : admissible s (-F) := by
  refine ⟨hF.1.neg, ?_, ?_⟩
  · simpa only [Pi.neg_apply, norm_neg] using hF.2.1
  · simpa only [Pi.neg_apply, norm_neg] using hF.2.2

lemma center_neg {s : ℝ} {F : ℝ → ℂ} (hF : admissible s F) : center s (-F) = -center s F := by
  unfold center
  have h1 : (fun w : ℝ => ((-F) w).re) = fun w => -(F w).re := by
    funext w; simp
  rw [h1]
  have h2 : IntegrableOn (fun w : ℝ => (F w).re) (band s) := hF.1.re
  rw [integral_neg]
  ring

lemma m2 {α : Type} [MeasurableSpace α] {μ : Measure α} {E : Type} [NormedAddCommGroup E]
    {f : α → E} (hf : AEStronglyMeasurable f μ) (h : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    MemLp f 2 μ := by
  rw [← integrable_norm_rpow_iff hf (by norm_num) (by norm_num)]
  norm_num
  exact h

lemma am {s : ℝ} (F : ℝ → ℂ) (hF : admissible s F) :
    MemLp F 2 (volume.restrict (band s)) := m2 hF.1.1 hF.2.1

lemma cs {s : ℝ} {F g : ℝ → ℂ} (hF : admissible s F)
    (hg : MemLp g 2 (volume.restrict (band s))) :
    |(∫ w in band s, (F w * g w).re) / π| ≤ Real.sqrt ((∫ w in band s, ‖g w‖ ^ 2) / π) := by
  let B : ℝ := ∫ w in band s, ‖g w‖ ^ 2
  change |(∫ w in band s, (F w * g w).re) / π| ≤ Real.sqrt (B / π)
  have hFm := am F hF
  have hcs := integral_mul_norm_le_Lp_mul_Lq
    (μ := volume.restrict (band s)) (f := F) (g := g) (p := (2 : ℝ)) (q := (2 : ℝ))
    HolderConjugate.two_two (by simpa using hFm) (by simpa using hg)
  norm_num [sqrt_eq_rpow] at hcs
  have hprod := hFm.integrable_mul hg
  have hle : (∫ w in band s, |(F w * g w).re|) ≤ ∫ w in band s, ‖F w‖ * ‖g w‖ := by
    apply integral_mono
    · simpa only [Pi.mul_apply, RCLike.re_eq_complex_re] using hprod.re.abs
    · simpa only [Pi.mul_apply, norm_mul] using hprod.norm
    · intro w; simpa only [norm_mul] using Complex.abs_re_le_norm (F w * g w)
  have hbound : |(∫ w in band s, (F w * g w).re)| ≤ Real.sqrt π * Real.sqrt B := by
    have hpi : Real.sqrt (∫ w in band s, ‖F w‖ ^ 2) ≤ Real.sqrt π :=
      sqrt_le_sqrt ((div_le_one pi_pos).mp hF.2.2)
    calc |(∫ w in band s, (F w * g w).re)| ≤ ∫ w in band s, |(F w * g w).re| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w in band s, ‖F w‖ * ‖g w‖ := hle
      _ ≤ Real.sqrt (∫ w in band s, ‖F w‖ ^ 2) * Real.sqrt B := by
          have h := hcs
          norm_num [sqrt_eq_rpow, B] at h ⊢
          exact h
      _ ≤ Real.sqrt π * Real.sqrt B := by gcongr
  have hB : 0 ≤ B := integral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
  rw [abs_div, abs_of_pos pi_pos]
  calc |(∫ w in band s, (F w * g w).re)| / π ≤ (Real.sqrt π * Real.sqrt B) / π := by gcongr
    _ = Real.sqrt B / Real.sqrt π := by
        rw [div_eq_div_iff pi_pos.ne' (sqrt_pos.2 pi_pos).ne']
        calc (Real.sqrt π * Real.sqrt B) * Real.sqrt π = Real.sqrt B * (Real.sqrt π * Real.sqrt π) := by ring
          _ = Real.sqrt B * π := by rw [mul_self_sqrt pi_pos.le]
    _ = Real.sqrt (B / π) := by rw [sqrt_div hB]

lemma center_bound {s : ℝ} (hs : 0 < s) {F : ℝ → ℂ} (hF : admissible s F) :
    |center s F| ≤ Real.sqrt (2 * s) := by
  have hmem : Integrable (fun w : ℝ => ‖((1 : ℂ))‖ ^ 2) (volume.restrict (band s)) := by
    have h : ContinuousOn (fun w : ℝ => ‖((1 : ℂ))‖ ^ 2) (band s) := by fun_prop
    exact h.integrableOn_Icc
  have hg : MemLp (fun _ : ℝ => (1 : ℂ)) 2 (volume.restrict (band s)) :=
    m2 ((continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℂ)) (band s)).aestronglyMeasurable
      measurableSet_Icc) hmem
  have h := cs hF hg
  have hvol : (∫ w in band s, ‖((1 : ℂ))‖ ^ 2) = 2 * s * π := by simp [vb hs]
  simp only [mul_one, hvol] at h
  have hc : 2 * s * π / π = 2 * s := by field_simp
  rwa [hc] at h

lemma bc (B : ℕ) (hB : 1 ≤ B) {r : ℝ} (hr : |r| < 1 / ((2 ^ B - 1 : ℕ) : ℝ)) :
    binIndex B r = 2 ^ (B - 1) - 1 := by
  have hLpos : 0 < 2 ^ B - 1 := by
    have h := pow_succ 2 (B - 1)
    rw [show (B - 1) + 1 = B by omega] at h
    have hp : 0 < 2 ^ (B - 1) := pow_pos (by norm_num) _
    omega
  have hLr : (0 : ℝ) < ((2 ^ B - 1 : ℕ) : ℝ) := by exact_mod_cast hLpos
  set L : ℕ := 2 ^ B - 1
  set k0 : ℕ := 2 ^ (B - 1) - 1
  have hpow : 2 ^ B = 2 * 2 ^ (B - 1) := by
    have h := pow_succ 2 (B - 1); rw [show (B - 1) + 1 = B by omega] at h; rw [h]; ring
  have hLeq : L = 2 * k0 + 1 := by dsimp [L, k0]; omega
  have hk0R : (k0 : ℝ) = ((L : ℝ) - 1) / 2 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hLeq; push_cast at h; linarith
  have hrL : |r * (L : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos hLr]
    have h := hr
    have hLeq2 : ((2 ^ B - 1 : ℕ) : ℝ) = (L : ℝ) := by dsimp [L]
    rw [hLeq2] at h
    have hm := mul_lt_mul_of_pos_right h hLr
    rw [one_div, inv_mul_cancel₀ hLr.ne'] at hm
    exact hm
  set y : ℝ := (r + 1) * (L : ℝ) / 2
  have hysub : y - (k0 : ℝ) = (r * (L : ℝ) + 1) / 2 := by
    dsimp [y]; rw [hk0R]; ring
  have hy0 : 0 ≤ y := by
    have hk0 : (0 : ℝ) ≤ k0 := Nat.cast_nonneg _
    have h := (abs_lt.mp hrL).1
    have : 0 < y - (k0 : ℝ) := by rw [hysub]; linarith
    linarith
  have hygt : (k0 : ℝ) < y := by
    rw [← sub_pos, hysub]; have := (abs_lt.mp hrL).1; linarith
  have hylt : y < (k0 : ℝ) + 1 := by
    have h := (abs_lt.mp hrL).2
    have hy : y - (k0 : ℝ) < 1 := by rw [hysub]; linarith
    linarith
  have hf : ⌊y⌋₊ = k0 := by
    rw [Nat.floor_eq_iff hy0]; exact ⟨le_of_lt hygt, by simpa using hylt⟩
  simp only [binIndex]
  change min (L - 1) ⌊y⌋₊ = k0
  rw [hf]
  exact Nat.min_eq_right (by omega)

lemma ri {s:ℝ} (hs:s<1/8) {F:ℝ→ℂ}
    (hF:admissible s F) (j:ℤ):
    IntegrableOn (fun w => q w* (F w*Complex.exp ((((j:ℝ)*w:ℝ):ℂ)*Complex.I)).re) (band s):= by
   let E:ℝ→ℂ:=fun w => Complex.exp ((((j:ℝ)*w:ℝ):ℂ)*Complex.I);have hE:ContinuousOn E (band s):= by fun_prop
   have hFE:IntegrableOn (fun w => F w*E w) (band s):= hF.1.mul_bdd (c:=1) (hE.aestronglyMeasurable measurableSet_Icc)
     (Eventually.of_forall fun w => by dsimp[E];rw[Complex.norm_exp_ofReal_mul_I])
   have hq:AEStronglyMeasurable q (volume.restrict (band s)):= (qc hs).aestronglyMeasurable measurableSet_Icc;have hqb:∀ᵐ w ∂(volume.restrict (band s)),‖q w‖≤1:= by
    filter_upwards[ae_restrict_mem measurableSet_Icc] with w hw
    rw[norm_eq_abs,abs_of_nonneg (qp hs hw).le];have hx:0<w/32:=div_pos (bp hs hw) (by norm_num)
    have hlt:w/32<π:= by
     have h1:w<π/4:= by
      have h:=mul_lt_mul_of_pos_right (show 1/8+s<1/4 by linarith) pi_pos;linarith[hw.2]
     nlinarith[bp hs hw,pi_pos]
    have hsp:=sin_pos_of_pos_of_lt_pi hx hlt;unfold q
    have hdiv:0≤sin (w/32)/(w/32):=(div_pos hsp hx).le;linarith
   simpa only[E,RCLike.re_eq_complex_re,IntegrableOn] using hFE.re.bdd_mul (c:=1) hq hqb

lemma pq {s:ℝ} (hs:0<s) (hs':s<1/8): (∫w in band s,(q w/gainNorm s)^2)=π:= by
   have hG:gainNorm s≠0:=(gp hs hs').ne';have hI:(∫w in band s,q w^2)≠0:=(qq hs hs').ne'
   calc
    (∫w in band s,(q w/gainNorm s)^2)= (∫w in band s,q w^2)/(gainNorm s)^2:= by
     rw[← integral_div]
     apply integral_congr_ae;filter_upwards with w
     ring
    _=π:= by rw[gainNorm,sq_sqrt (div_pos (qq hs hs') pi_pos).le];field_simp[hI,pi_ne_zero]

lemma mc {s:ℝ} {g:ℝ→ℂ} (hg:ContinuousOn g (band s)): MemLp g 2 (volume.restrict (band s)):= m2 (hg.aestronglyMeasurable measurableSet_Icc)
    (hg.norm.pow 2).integrableOn_Icc

lemma radius_le_of_decoder (s : ℝ) (p : Plan) (e : ℝ) (he : 0 ≤ e)
      (D : (Fin (samples p) → ℕ) → ℝ)
      (hD : ∀ F : ℝ → ℂ, admissible s F → |center s F - D (record s p F)| ≤ e) :
      radius s p ≤ e := by
    unfold radius
    refine csInf_le ⟨0, by rintro e ⟨he, _⟩; exact he⟩ ⟨he, D, hD⟩


lemma exp_pair (x : ℝ) :
      (Complex.exp (((-x : ℝ) : ℂ) * Complex.I) + Complex.exp ((x : ℂ) * Complex.I)) / 2 =
        (Real.cos x : ℂ) := by
    simp only [Complex.ofReal_neg]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring


theorem dual_witness_le_radius {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 8)
    {n B : ℕ} (hB : 1 ≤ B) {g : ℝ → ℝ} (hg : ContinuousOn g (band s))
    (hg2 : (∫ w in band s, g w ^ 2) / π ≤ 1)
    (hres : ∀ j : ℤ, |j| ≤ (n : ℤ) →
      |(∫ w in band s, q w * (g w * Real.cos ((j : ℝ) * w))) / π| ≤ epsB B * gainNorm s) :
    |(∫ w in band s, g w) / π| ≤ radius s (Plan.mk n B) := by
  have hG := gp hs0 hs
  have hlam := epsB_pos hB
  let C : ℝ := (∫ w in band s, g w) / π
  let z : ℕ := 2 ^ (B - 1) - 1
  have hdelta : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ e : ℝ, 0 ≤ e →
      (∃ D : (Fin (samples (Plan.mk n B)) → ℕ) → ℝ,
        ∀ F : ℝ → ℂ, admissible s F →
          |center s F - D (record s (Plan.mk n B) F)| ≤ e) →
      (1 - δ) * |C| ≤ e := by
    intro δ hδ0 hδ1 e he hD
    obtain ⟨D, hD⟩ := hD
    let gδ : ℝ → ℝ := fun w => (1 - δ) * g w
    let Fd : ℝ → ℂ := fun w => (gδ w : ℂ)
    let Fn : ℝ → ℂ := fun w => -(Fd w)
    have hgcont : ContinuousOn gδ (band s) := hg.const_mul (1 - δ)
    have hg2δ : (∫ w in band s, gδ w ^ 2) / π ≤ 1 := by
      have hcongr : (∫ w in band s, gδ w ^ 2) =
          (1 - δ) ^ 2 * ∫ w in band s, g w ^ 2 := by
        rw [← MeasureTheory.integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Icc
        intro w hw; dsimp [gδ]; ring
      rw [hcongr]
      have hsq : (1 - δ) ^ 2 ≤ 1 := by nlinarith only [hδ0, hδ1]
      have hnn : 0 ≤ ∫ w in band s, g w ^ 2 :=
        integral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
      have hmul : (1 - δ) ^ 2 * (∫ w in band s, g w ^ 2) ≤ π := by
        have h1 := mul_le_mul hsq ((div_le_one pi_pos).mp hg2) hnn (by norm_num)
        rw [one_mul] at h1
        exact h1
      exact (div_le_one pi_pos).2 hmul
    have hadm : admissible s Fd := admissible_ofReal hgcont hg2δ
    have hadmFn : admissible s Fn := by
      have hneg : Fn = -Fd := by funext w; rfl
      rw [hneg]; exact admissible_neg hadm
    have hres_delta : ∀ j : ℤ, |j| ≤ (n : ℤ) → |residual s Fd j| < epsB B := by
      intro j hj
      have hU := U19 s j (g := gδ)
      have hcongr : (∫ w in band s, q w * (gδ w * Real.cos ((j : ℝ) * w))) =
          (1 - δ) * (∫ w in band s, q w * (g w * Real.cos ((j : ℝ) * w))) := by
        rw [← MeasureTheory.integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Icc
        intro w hw; dsimp [gδ]; ring
      change |residual s (fun w => (gδ w : ℂ)) j| < epsB B
      rw [hU, hcongr]
      have h1 : 0 < 1 - δ := by linarith only [hδ1]
      have heq : ((1 - δ) * (∫ w in band s, q w * (g w * Real.cos ((j : ℝ) * w)))) /
          (π * gainNorm s) =
          (1 - δ) * ((∫ w in band s, q w * (g w * Real.cos ((j : ℝ) * w))) / π) / gainNorm s := by
        field_simp [pi_ne_zero, hG.ne']
      rw [heq, abs_div, abs_mul, abs_of_pos h1, abs_of_pos hG]
      have hmul := mul_le_mul_of_nonneg_left (hres j hj) h1.le
      have h2 : (1 - δ) * |(∫ w in band s, q w * (g w * Real.cos ((j : ℝ) * w))) / π| / gainNorm s ≤
          ((1 - δ) * (epsB B * gainNorm s)) / gainNorm s :=
        div_le_div_of_nonneg_right hmul hG.le
      have h3 : ((1 - δ) * (epsB B * gainNorm s)) / gainNorm s = (1 - δ) * epsB B := by
        field_simp [hG.ne']
      have hlt : (1 - δ) * epsB B < epsB B := by
        have h1 : 1 - δ < 1 := by linarith only [hδ0]
        have := mul_lt_mul_of_pos_right h1 hlam
        linarith only [this]
      linarith only [h2, h3, hlt]
    have hres_neg : ∀ j : ℤ, |j| ≤ (n : ℤ) → |residual s Fn j| < epsB B := by
      intro j hj
      have hrel : residual s Fn j = - residual s Fd j := by
        have hfun : Fn = fun w => ((-gδ w : ℝ) : ℂ) := by funext w; simp [Fn, Fd]
        rw [hfun, U19 s j (g := fun w => -gδ w), U19 s j (g := gδ)]
        have hint : (∫ w in band s, q w * ((-gδ w) * Real.cos ((j : ℝ) * w))) =
            -(∫ w in band s, q w * (gδ w * Real.cos ((j : ℝ) * w))) := by
          rw [← MeasureTheory.integral_neg]
          apply setIntegral_congr_fun measurableSet_Icc
          intro w hw; ring
        rw [hint]; ring
      rw [hrel, abs_neg]
      exact hres_delta j hj
    have hjabs : ∀ i : Fin (samples (Plan.mk n B)), |(i.val : ℤ) - (n : ℤ)| ≤ (n : ℤ) := by
      intro i
      rw [abs_le]
      have hi : i.val < 2 * n + 1 := by simpa [samples] using i.isLt
      constructor <;> omega
    have hrec_d : record s (Plan.mk n B) Fd = fun _ => z := by
      funext i
      unfold record
      apply bc B hB
      exact hres_delta ((i.val : ℤ) - (n : ℤ)) (hjabs i)
    have hrec_n : record s (Plan.mk n B) Fn = fun _ => z := by
      funext i
      unfold record
      apply bc B hB
      exact hres_neg ((i.val : ℤ) - (n : ℤ)) (hjabs i)
    let ρ : Fin (samples (Plan.mk n B)) → ℕ := fun _ => z
    have hDd := hD Fd hadm
    have hDn := hD Fn hadmFn
    rw [hrec_d] at hDd
    rw [hrec_n] at hDn
    have hcentern : center s Fn = -center s Fd := center_neg hadm
    rw [hcentern] at hDn
    have htri : |2 * center s Fd| ≤ 2 * e := by
      have hsub : (center s Fd - D ρ) - (-center s Fd - D ρ) = 2 * center s Fd := by ring
      rw [← hsub]
      calc |(center s Fd - D ρ) - (-center s Fd - D ρ)|
          ≤ |center s Fd - D ρ| + |-center s Fd - D ρ| := abs_sub _ _
        _ ≤ e + e := add_le_add hDd hDn
        _ = 2 * e := by ring
    have hcabs : |center s Fd| ≤ e := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have hcenter_d : center s Fd = (1 - δ) * C := by
      dsimp [Fd, gδ, C]
      unfold center
      have hcongr : (∫ w in band s, ((fun w => (((1 - δ) * g w : ℝ) : ℂ)) w).re) =
          ∫ w in band s, (1 - δ) * g w := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro w hw; simp
      rw [hcongr, MeasureTheory.integral_const_mul]
      have hCeq : (∫ w in band s, g w) = C * π := by
        dsimp [C]
        field_simp [pi_ne_zero]
      rw [hCeq]
      field_simp [pi_ne_zero]
    rw [hcenter_d, abs_mul, abs_of_pos (by linarith only [hδ1])] at hcabs
    exact hcabs
  have key : ∀ e : ℝ, 0 ≤ e →
      (∃ D : (Fin (samples (Plan.mk n B)) → ℕ) → ℝ,
        ∀ F : ℝ → ℂ, admissible s F →
          |center s F - D (record s (Plan.mk n B) F)| ≤ e) → |C| ≤ e := by
    intro e he hD
    by_contra hlt
    have hgt : e < |C| := lt_of_not_ge hlt
    have hCpos : 0 < |C| := lt_of_le_of_lt he hgt
    have hdiv : e / |C| < 1 := (div_lt_one hCpos).mpr hgt
    have hnn : 0 ≤ e / |C| := div_nonneg he hCpos.le
    let δ : ℝ := (1 - e / |C|) / 2
    have hδ0 : 0 < δ := by dsimp [δ]; linarith
    have hδ1 : δ < 1 := by dsimp [δ]; linarith
    have h := hdelta δ hδ0 hδ1 e he hD
    have hval : (1 - δ) * |C| = (|C| + e) / 2 := by
      dsimp [δ]
      field_simp [hCpos.ne']
      ring
    rw [hval] at h
    linarith
  have hne : ({e : ℝ | 0 ≤ e ∧ ∃ D : (Fin (samples (Plan.mk n B)) → ℕ) → ℝ,
      ∀ F : ℝ → ℂ, admissible s F →
        |center s F - D (record s (Plan.mk n B) F)| ≤ e}).Nonempty := by
    refine ⟨Real.sqrt (2 * s), Real.sqrt_nonneg _, fun _ => 0, ?_⟩
    intro F hF
    simpa using center_bound hs0 hF
  unfold radius
  exact le_csInf hne (by rintro e ⟨he, D, hD⟩; exact key e he ⟨D, hD⟩)

lemma U1 (n:ℕ) (c:Fin (n+1)→ℝ) :
    Continuous (fun w:ℝ=>poly c w):=by
  unfold poly
  have h:Continuous (fun w:ℝ=>∑ k:Fin (n+1),c k*Real.cos ((k.val:ℝ)*w)):=by
    apply continuous_finsetSum
    intro k hk
    exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  convert h using 1

lemma U2 (x:ℝ) (hx:x≠0):AnalyticAt ℝ q x:=by
  unfold q
  have hlin:AnalyticAt ℝ (fun w:ℝ=>w/32) x:=by fun_prop
  have hsin:AnalyticAt ℝ (fun w:ℝ=>Real.sin (w/32)) x :=
    Real.analyticAt_sin.comp hlin
  have hdiv:AnalyticAt ℝ (fun w:ℝ=>Real.sin (w/32)/(w/32)) x :=
    hsin.div hlin (by dsimp; exact div_ne_zero hx (by norm_num))
  exact analyticAt_const.sub hdiv

lemma U3 (n:ℕ) (c:Fin (n+1)→ℝ) (x:ℝ) :
    AnalyticAt ℝ (fun w:ℝ=>poly c w) x:=by
  unfold poly
  have h:AnalyticAt ℝ (∑ k:Fin (n+1),fun w:ℝ=>c k*Real.cos ((k.val:ℝ)*w)) x:=by
    apply Finset.analyticAt_sum
    intro k hk
    have hlin:AnalyticAt ℝ (fun w:ℝ=>(k.val:ℝ)*w) x:=by fun_prop
    have hcos:AnalyticAt ℝ (fun w:ℝ=>Real.cos ((k.val:ℝ)*w)) x :=
      Real.analyticAt_cos.comp hlin
    exact (analyticAt_const (v:=c k) (x:=x)).mul hcos
  convert h using 1
  funext w; simp [Finset.sum_apply]

lemma U4 {a b:ℝ} {g:ℝ→ℝ}
    (hcont:ContinuousOn g (Set.Ioo a b))
    (hae:g =ᵐ[volume.restrict (Set.Ioo a b)] 0) :
    Set.EqOn g 0 (Set.Ioo a b):=by
  intro x hx
  by_contra hne
  have hne0:g x≠0:=hne
  have hUopen:IsOpen (Set.Ioo a b):=isOpen_Ioo
  have hcontAt:ContinuousAt g x:=hcont.continuousAt (hUopen.mem_nhds hx)
  have hev:∀ᶠ y in 𝓝 x,g y≠0:=hcontAt.eventually_ne hne0
  obtain ⟨V,hVsub,hVopen,hxV⟩:=eventually_nhds_iff.mp hev
  let W:=V ∩ Set.Ioo a b
  have hWopen:IsOpen W:=hVopen.inter hUopen
  have hWne:W.Nonempty:=⟨x,hxV,hx⟩
  have hWpos:0<volume W:=hWopen.measure_pos volume hWne
  have hWsubU:W ⊆ Set.Ioo a b:=Set.inter_subset_right
  have hWsubT:W ⊆ {y:ℝ | g y≠0}:=fun y hy=>hVsub y hy.1
  have hae':(volume.restrict (Set.Ioo a b)) {y:ℝ | g y≠0}=0:=by
    have hae0:∀ᵐ y ∂(volume.restrict (Set.Ioo a b)),g y=0:=hae
    rw [MeasureTheory.ae_iff] at hae0
    simpa only [Pi.zero_apply,ne_eq] using hae0
  have hpos:0<(volume.restrict (Set.Ioo a b)) {y:ℝ | g y≠0}:=by
    have h1:0<(volume.restrict (Set.Ioo a b)) W:=by
      rw [Measure.restrict_apply hWopen.measurableSet,Set.inter_eq_left.mpr hWsubU]
      exact hWpos
    exact lt_of_lt_of_le h1 (measure_mono hWsubT)
  exact (ne_of_gt hpos) hae'

lemma U5 (s:ℝ) (hs0:0<s) (hs:s<1/8)
    (n:ℕ) (c:Fin (n+1)→ℝ) :
    0<approxErr s c:=by
  set f:ℝ→ℝ:=fun w=>1 - q w*poly c w with hf
  have hf_cont_band:ContinuousOn f (band s):=by
    have hq:ContinuousOn q (band s):=qc hs
    have hp:ContinuousOn (fun w:ℝ=>poly c w) (band s):=(U1 n c).continuousOn
    exact continuousOn_const.sub (hq.mul hp)
  have hf2_int:IntegrableOn (fun w:ℝ=>f w ^ 2) (band s):=by
    have hcontIcc:ContinuousOn (fun w:ℝ=>f w ^ 2) (Set.Icc ((1/8-s)*π) ((1/8+s)*π)):=by
      have hsq:ContinuousOn (fun w:ℝ=>f w*f w) (band s):=hf_cont_band.mul hf_cont_band
      simpa [band,sq,Pi.mul_apply] using hsq
    have hInt:IntegrableOn (fun w:ℝ=>f w ^ 2) (Set.Icc ((1/8-s)*π) ((1/8+s)*π)) (μ:=volume) :=
      hcontIcc.integrableOn_Icc (μ:=volume)
    simpa [band] using hInt
  have hnn:0 ≤ᵐ[volume.restrict (band s)] (fun w:ℝ=>f w ^ 2) :=
    Eventually.of_forall fun w=>sq_nonneg _
  change 0<Real.sqrt ((∫ w in band s,f w ^ 2)/π)
  by_contra hnot
  have hI0:0≤(∫ w in band s,f w ^ 2)/π:=by
    apply div_nonneg ?_ pi_pos.le
    exact integral_nonneg_of_ae (by
      filter_upwards [hnn] with w hw
      simpa using hw)
  have hsqrt0:Real.sqrt ((∫ w in band s,f w ^ 2)/π)=0:=by
    have hle:Real.sqrt ((∫ w in band s,f w ^ 2)/π)≤0:=le_of_not_gt hnot
    exact le_antisymm hle (Real.sqrt_nonneg _)
  have hdiv0:(∫ w in band s,f w ^ 2)/π=0:=(Real.sqrt_eq_zero hI0).mp hsqrt0
  have hint0:(∫ w in band s,f w ^ 2)=0:=by
    have h:=hdiv0
    rw [div_eq_zero_iff] at h
    exact h.resolve_right pi_ne_zero
  have hae2:(fun w:ℝ=>f w ^ 2) =ᵐ[volume.restrict (band s)] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae hnn hf2_int).mp hint0
  have hae:f =ᵐ[volume.restrict (band s)] 0:=by
    filter_upwards [hae2] with w hw
    exact sq_eq_zero_iff.mp hw
  let U0:Set ℝ:=Set.Ioo ((1/8-s)*π) ((1/8+s)*π)
  have hU0sub:U0 ⊆ band s:=Set.Ioo_subset_Icc_self
  have haeU0:f =ᵐ[volume.restrict U0] 0 :=
    MeasureTheory.ae_restrict_of_ae_restrict_of_subset hU0sub hae
  have hfzero:Set.EqOn f 0 U0 :=
    U4 (hf_cont_band.mono hU0sub) haeU0
  let U:Set ℝ:=Set.Ioo (0:ℝ) (π/4)
  have hz0U:(π/8:ℝ)∈U:=by
    dsimp [U]
    constructor <;> nlinarith [pi_pos]
  have han_q:AnalyticOnNhd ℝ q U:=by
    intro x hx
    exact U2 x (ne_of_gt hx.1)
  have han_P:AnalyticOnNhd ℝ (fun w:ℝ=>poly c w) U:=fun x _=>U3 n c x
  have han_prod:AnalyticOnNhd ℝ (fun w:ℝ=>q w*poly c w) U:=han_q.mul han_P
  have han_one:AnalyticOnNhd ℝ (fun _:ℝ=>(1:ℝ)) U:=fun x _=>analyticAt_const
  have hevent:(fun w:ℝ=>q w*poly c w) =ᶠ[𝓝 (π/8)] (fun _:ℝ=>(1:ℝ)):=by
    have hmem:U0∈𝓝 (π/8:ℝ):=by
      dsimp [U0]
      apply Ioo_mem_nhds
      · nlinarith [pi_pos,hs0]
      · nlinarith [pi_pos,hs0]
    filter_upwards [hmem] with w hw
    have hz:=hfzero hw
    dsimp [f] at hz
    linarith
  have heqU:Set.EqOn (fun w:ℝ=>q w*poly c w) (fun _:ℝ=>(1:ℝ)) U :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq han_prod han_one isPreconnected_Ioo hz0U hevent
  have hlimP:Tendsto (fun w:ℝ=>poly c w) (𝓝[>] (0:ℝ)) (𝓝 (poly c 0)) :=
    (U1 n c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlin:Tendsto (fun w:ℝ=>w/32) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℝ)):=by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont:ContinuousAt (fun w:ℝ=>w/32) 0:=by fun_prop
      have hlim0:Tendsto (fun w:ℝ=>w/32) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ)/32)):=hcont.tendsto
      have hz:(0:ℝ)/32=0:=by norm_num
      rw [hz] at hlim0
      exact hlim0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show w/32∈{x:ℝ | x≠0}
      exact div_ne_zero (ne_of_gt hw) (by norm_num)
  have hsinlim:Tendsto (fun w:ℝ=>Real.sin (w/32)/(w/32)) (𝓝[>] (0:ℝ)) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hlin
  have hqlim:Tendsto (fun w:ℝ=>q w) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have h:=(tendsto_const_nhds (x:=(1:ℝ))).sub hsinlim
    have hone:(1:ℝ) - 1=0:=by norm_num
    rw [hone] at h
    simpa [q] using h
  have hprodlim:Tendsto (fun w:ℝ=>q w*poly c w) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have h:=hqlim.mul hlimP
    simpa using h
  have hevent_one:(fun w:ℝ=>q w*poly c w) =ᶠ[𝓝[>] (0:ℝ)] (fun _:ℝ=>(1:ℝ)):=by
    have hlt:∀ᶠ w in 𝓝 (0:ℝ),w<π/4:=eventually_lt_nhds (by positivity)
    have hlt':∀ᶠ w in 𝓝[>] (0:ℝ),w<π/4:=nhdsWithin_le_nhds hlt
    filter_upwards [self_mem_nhdsWithin,hlt'] with w hw1 hw2
    exact heqU ⟨hw1,hw2⟩
  have hlim1:Tendsto (fun w:ℝ=>q w*poly c w) (𝓝[>] (0:ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' hevent_one.symm
  have h01:(0:ℝ)=1:=tendsto_nhds_unique hprodlim hlim1
  norm_num at h01

lemma U7 (s:ℝ) (hs:s<1/8) (k:ℕ) :
    ContinuousOn (fun w:ℝ=>q w*Real.cos ((k:ℝ)*w)) (band s):=by
  have hq:ContinuousOn q (band s):=qc hs
  have hcos:ContinuousOn (fun w:ℝ=>Real.cos ((k:ℝ)*w)) (band s) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  exact hq.mul hcos

lemma U8 (s:ℝ) (hs0:0<s) (hs:s<1/8)
    (n:ℕ) (c:Fin (n+1)→ℝ) :
    (∫ w in band s,(1 - q w*poly c w) ^ 2) =
      π*(2*s)
        - 2*(∑ k:Fin (n+1),c k*(∫ w in band s,q w*Real.cos ((k.val:ℝ)*w)))
       +(∑ j:Fin (n+1),∑ k:Fin (n+1),
            c j*c k*(∫ w in band s,(q w)^2*Real.cos ((j.val:ℝ)*w)*Real.cos ((k.val:ℝ)*w))):=by
  let A:Fin (n+1)→ℝ→ℝ:=fun k w=>q w*Real.cos ((k.val:ℝ)*w)
  have hAcont:∀ k:Fin (n+1),ContinuousOn (A k) (band s):=by
    intro k
    exact U7 s hs k.val
  have hAAcont:∀ j k:Fin (n+1),ContinuousOn (fun w=>A j w*A k w) (band s) :=
    fun j k=>(hAcont j).mul (hAcont k)
  have hlincont:ContinuousOn (fun w:ℝ=>∑ k:Fin (n+1),c k*A k w) (band s):=by
    apply continuousOn_finsetSum
    intro k hk
    exact continuousOn_const.mul (hAcont k)
  have hdblcont:ContinuousOn
      (fun w:ℝ=>∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*(A j w*A k w)) (band s):=by
    apply continuousOn_finsetSum
    intro j hj
    apply continuousOn_finsetSum
    intro k hk
    exact continuousOn_const.mul (hAAcont j k)
  have hlinint:IntegrableOn (fun w:ℝ=>∑ k:Fin (n+1),c k*A k w) (band s) (μ:=volume) :=
    U6 hlincont
  have hdblint:IntegrableOn
      (fun w:ℝ=>∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*(A j w*A k w))
      (band s) (μ:=volume):=U6 hdblcont
  have hconstint:IntegrableOn (fun _:ℝ=>(1:ℝ)) (band s) (μ:=volume) :=
    U6 continuousOn_const
  have h2linint:IntegrableOn (fun w:ℝ=>2*(∑ k:Fin (n+1),c k*A k w))
      (band s) (μ:=volume):=hlinint.const_mul 2
  have hpt:∀ w:ℝ,(1 - q w*poly c w) ^ 2 =
      1 - 2*(∑ k:Fin (n+1),c k*A k w) +
        ∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*(A j w*A k w):=by
    intro w
    have hp:q w*poly c w=∑ k:Fin (n+1),c k*A k w:=by
      unfold poly A
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [hp]
    let T:ℝ:=∑ k:Fin (n+1),c k*A k w
    have hT2:T*T=∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*(A j w*A k w):=by
      dsimp [T]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      ring
    calc (1 - T) ^ 2=1 - 2*T+T*T:=by ring
      _=1 - 2*(∑ k:Fin (n+1),c k*A k w) +
            ∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*(A j w*A k w):=by
            rw [show T=∑ k:Fin (n+1),c k*A k w from rfl,hT2]
  have hstep1:(∫ w in band s,(1 - q w*poly c w) ^ 2) =
      ∫ w in band s,(1 - 2*(∑ k:Fin (n+1),c k*A k w) +
        ∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*(A j w*A k w)):=by
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw
    exact hpt w
  rw [hstep1]
  have hsubint:IntegrableOn (fun w:ℝ=>1 - 2*(∑ k:Fin (n+1),c k*A k w))
      (band s) (μ:=volume):=hconstint.sub h2linint
  rw [integral_add hsubint hdblint]
  rw [integral_sub hconstint h2linint]
  rw [integral_const_mul]
  have hlin_eval:(∫ w in band s,∑ k:Fin (n+1),c k*A k w) =
      ∑ k:Fin (n+1),c k*(∫ w in band s,A k w):=by
    rw [MeasureTheory.integral_finsetSum (Finset.univ)
      (fun k _=>(U6 (hAcont k)).const_mul (c k))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_const_mul]
  have hdbl_eval:(∫ w in band s,∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*(A j w*A k w)) =
      ∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*(∫ w in band s,A j w*A k w):=by
    rw [MeasureTheory.integral_finsetSum (Finset.univ)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [MeasureTheory.integral_finsetSum (Finset.univ)]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [integral_const_mul]
      · intro k hk
        exact (U6 (hAAcont j k)).const_mul (c j*c k)
    · intro j hj
      exact U6 (by
        apply continuousOn_finsetSum
        intro k hk
        exact continuousOn_const.mul (hAAcont j k))
  rw [hlin_eval,hdbl_eval]
  have hone:(∫ w in band s,(1:ℝ))=π*(2*s):=by
    rw [setIntegral_const,smul_eq_mul,mul_one,vb hs0]
    ring
  rw [hone]
  have hAfun:∀ k:Fin (n+1),(∫ w in band s,A k w) =
      (∫ w in band s,q w*Real.cos ((k.val:ℝ)*w)):=by intro k; rfl
  have hAAfun:∀ j k:Fin (n+1),(∫ w in band s,A j w*A k w) =
      (∫ w in band s,(q w)^2*Real.cos ((j.val:ℝ)*w)*Real.cos ((k.val:ℝ)*w)):=by
    intro j k
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw
    dsimp [A]; ring
  simp_rw [hAfun,hAAfun]

lemma U9 (s:ℝ) (hs0:0<s) (hs:s<1/8) (n:ℕ) :
    Continuous (fun c:Fin (n+1)→ℝ=>approxErr s c):=by
  let L:Fin (n+1)→ℝ:=fun k =>
    (∫ w in band s,q w*Real.cos ((k.val:ℝ)*w))/π
  let G:Fin (n+1)→Fin (n+1)→ℝ:=fun j k =>
    (∫ w in band s,(q w)^2*Real.cos ((j.val:ℝ)*w)*Real.cos ((k.val:ℝ)*w))/π
  have hformula:∀ c:Fin (n+1)→ℝ,approxErr s c =
      Real.sqrt (2*s - 2*(∑ k:Fin (n+1),c k*L k) +
        ∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*G j k):=by
    intro c
    unfold approxErr
    have h:=U8 s hs0 hs n c
    let S:ℝ:=∑ k:Fin (n+1),c k*(∫ w in band s,q w*Real.cos ((k.val:ℝ)*w))
    let T:ℝ:=∑ j:Fin (n+1),∑ k:Fin (n+1),
      c j*c k*(∫ w in band s,(q w)^2*Real.cos ((j.val:ℝ)*w)*Real.cos ((k.val:ℝ)*w))
    have hd:(∫ w in band s,(1 - q w*poly c w) ^ 2)=π*(2*s) - 2*S+T:=by
      rw [h]
    have hdiv:(∫ w in band s,(1 - q w*poly c w) ^ 2)/π =
        2*s - 2*(S/π)+T/π:=by
      rw [hd]
      field_simp [pi_ne_zero]
    have hSL:S/π=∑ k:Fin (n+1),c k*L k:=by
      dsimp [S]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [L]
      ring
    have hTG:T/π=∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*G j k:=by
      dsimp [T]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [G]
      ring
    rw [hdiv,hSL,hTG]
  have hlin:Continuous (fun c:Fin (n+1)→ℝ=>∑ k:Fin (n+1),c k*L k):=by
    apply continuous_finsetSum
    intro k hk
    exact (continuous_apply k).mul continuous_const
  have hdbl:Continuous
      (fun c:Fin (n+1)→ℝ=>∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*G j k):=by
    apply continuous_finsetSum
    intro j hj
    apply continuous_finsetSum
    intro k hk
    exact ((continuous_apply j).mul (continuous_apply k)).mul continuous_const
  have hcont:Continuous (fun c:Fin (n+1)→ℝ =>
      2*s - 2*(∑ k:Fin (n+1),c k*L k) +
        ∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*G j k) :=
    (continuous_const.sub (continuous_const.mul hlin)).add hdbl
  have hEq:(fun c:Fin (n+1)→ℝ=>approxErr s c) =
      fun c:Fin (n+1)→ℝ=>Real.sqrt (2*s - 2*(∑ k:Fin (n+1),c k*L k) +
        ∑ j:Fin (n+1),∑ k:Fin (n+1),c j*c k*G j k):=by
    funext c; exact hformula c
  rw [hEq]
  exact Real.continuous_sqrt.comp hcont

lemma U10 (s:ℝ) (hs0:0<s) (hs:s<1/8) (n B:ℕ) :
    Continuous (fun c:Fin (n+1)→ℝ=>dualObj s (Plan.mk n B) c):=by
  unfold dualObj
  refine (U9 s hs0 hs n).add ?_
  dsimp [quantErr]
  have hsum:Continuous (fun c:Fin (n+1)→ℝ=>∑ k:Fin (n+1),|c k|):=by
    apply continuous_finsetSum
    intro k hk
    exact (continuous_apply k).abs
  exact continuous_const.mul hsum

lemma U11 (s:ℝ) (hs0:0<s) (_hs:s<1/8) (n B:ℕ) :
    dualObj s (Plan.mk n B) (fun _:Fin (n+1)=>(0:ℝ))=Real.sqrt (2*s):=by
  unfold dualObj approxErr quantErr poly
  have hpoly:∀ w:ℝ,(∑ k:Fin (n+1),(0:ℝ)*Real.cos ((k.val:ℝ)*w))=0:=by
    intro w; simp
  have hint:(∫ w in band s,(1 - q w*(∑ k:Fin (n+1),(0:ℝ)*Real.cos ((k.val:ℝ)*w))) ^ 2)=2*s*π:=by
    simp_rw [hpoly]
    have h1:(fun w:ℝ=>(1 - q w*(0:ℝ)) ^ 2)=fun _=>(1:ℝ):=by
      funext w; ring
    rw [h1]
    rw [setIntegral_const]
    simp [smul_eq_mul,vb hs0]
  rw [hint]
  have hsum0:(∑ k:Fin (n+1),|(0:ℝ)|)=0:=by simp
  rw [hsum0]
  have hdiv:2*s*π/π=2*s:=by field_simp [pi_ne_zero]
  rw [hdiv]
  ring

lemma U12 (s:ℝ) (hs0:0<s) (hs:s<1/8)
    (n B:ℕ) (hB:1≤B) :
    ∃ c:Fin (n+1)→ℝ,∀ d:Fin (n+1)→ℝ,
      dualObj s (Plan.mk n B) c≤dualObj s (Plan.mk n B) d:=by
  let lam:ℝ:=epsB B*gainNorm s
  have hlam:0<lam:=by
    dsimp [lam]
    exact mul_pos (one_div_pos.mpr (dp hB)) (gp hs0 hs)
  let R:ℝ:=Real.sqrt (2*s)/lam+1
  have hRpos:0<R:=by
    dsimp [R]
    have h1:0≤Real.sqrt (2*s)/lam:=div_nonneg (Real.sqrt_nonneg _) hlam.le
    linarith
  let K:Set (Fin (n+1)→ℝ):=Set.pi Set.univ (fun _=>Set.Icc (-R) R)
  have hKcomp:IsCompact K:=isCompact_univ_pi (fun _=>isCompact_Icc)
  have hKne:K.Nonempty:=by
    refine ⟨fun _=>0,?_⟩
    rw [Set.mem_univ_pi]
    intro k
    exact ⟨by linarith,by linarith⟩
  have hcont:=U10 s hs0 hs n B
  obtain ⟨c0,hc0K,hc0min⟩:=hKcomp.exists_isMinOn hKne hcont.continuousOn
  refine ⟨c0,fun d=>?_⟩
  by_cases hdK:d∈K
  · exact hc0min hdK
  · have hdnot:¬ ∀ k:Fin (n+1),d k∈Set.Icc (-R) R:=by
      intro h; exact hdK (Set.mem_univ_pi.mpr h)
    obtain ⟨k,hk⟩:=not_forall.mp hdnot
    have hkabs:R< |d k|:=by
      rw [Set.mem_Icc] at hk
      by_contra hle
      exact hk (abs_le.mp (le_of_not_gt hle))
    have hdval:dualObj s (Plan.mk n B) c0≤Real.sqrt (2*s):=by
      have h0K:(fun _:Fin (n+1)=>(0:ℝ))∈K:=by
        rw [Set.mem_univ_pi]; intro j; exact ⟨by linarith,by linarith⟩
      have hle0:dualObj s (Plan.mk n B) c0≤dualObj s (Plan.mk n B) (fun _:Fin (n+1)=>(0:ℝ)):=by
        simpa using hc0min h0K
      rw [U11 s hs0 hs n B] at hle0
      exact hle0
    have hdge:lam*|d k|≤dualObj s (Plan.mk n B) d:=by
      have hnonneg:0≤approxErr s d:=Real.sqrt_nonneg _
      have hsumle:|d k|≤∑ j:Fin (n+1),|d j|:=by
        exact Finset.single_le_sum (fun j hj=>abs_nonneg (d j)) (Finset.mem_univ k)
      have hquant:quantErr s B d=lam*(∑ j:Fin (n+1),|d j|):=by
        dsimp [quantErr,lam]
      calc lam*|d k|≤lam*(∑ j:Fin (n+1),|d j|) :=
            mul_le_mul_of_nonneg_left hsumle hlam.le
        _=quantErr s B d:=hquant.symm
        _≤approxErr s d+quantErr s B d:=le_add_of_nonneg_left hnonneg
        _=dualObj s (Plan.mk n B) d:=rfl
    have hdgt:Real.sqrt (2*s)<lam*|d k|:=by
      have h1:lam*R<lam*|d k|:=mul_lt_mul_of_pos_left hkabs hlam
      have h2:Real.sqrt (2*s)<lam*R:=by
        dsimp [R]
        have hsqrt:0≤Real.sqrt (2*s):=Real.sqrt_nonneg _
        have:=mul_div_cancel₀ (Real.sqrt (2*s)) hlam.ne'
        nlinarith
      linarith
    linarith

lemma U13 (s:ℝ) (_hs0:0<s) (_hs:s<1/8)
    {r A:ℝ→ℝ} (hr:ContinuousOn r (band s)) (hA:ContinuousOn A (band s)) (t:ℝ) :
    (∫ w in band s,(r w - t*A w) ^ 2)/π =
      (∫ w in band s,r w ^ 2)/π
        - 2*t*((∫ w in band s,r w*A w)/π)
       +t ^ 2*((∫ w in band s,A w ^ 2)/π):=by
  have hr2c:ContinuousOn (fun w:ℝ=>r w ^ 2) (band s):=by
    have h:=hr.mul hr
    convert h using 1
    funext w; rw [Pi.mul_apply]; ring
  have hA2c:ContinuousOn (fun w:ℝ=>A w ^ 2) (band s):=by
    have h:=hA.mul hA
    convert h using 1
    funext w; rw [Pi.mul_apply]; ring
  have hrAc:ContinuousOn (fun w:ℝ=>r w*A w) (band s):=hr.mul hA
  have hr2i:=U6 hr2c
  have hA2i:=U6 hA2c
  have hrAi:=U6 hrAc
  have hpt:∀ w:ℝ,(r w - t*A w) ^ 2=r w ^ 2 - 2*t*(r w*A w)+t ^ 2*A w ^ 2:=by
    intro w; ring
  have hstep:(∫ w in band s,(r w - t*A w) ^ 2) =
      ∫ w in band s,(r w ^ 2 - 2*t*(r w*A w)+t ^ 2*A w ^ 2):=by
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw; exact hpt w
  rw [hstep]
  have h1:IntegrableOn (fun w:ℝ=>r w ^ 2 - 2*t*(r w*A w)) (band s) (μ:=volume) :=
    hr2i.sub (hrAi.const_mul (2*t))
  have h2:IntegrableOn (fun w:ℝ=>t ^ 2*A w ^ 2) (band s) (μ:=volume) :=
    hA2i.const_mul (t^2)
  rw [integral_add h1 h2]
  rw [integral_sub hr2i (hrAi.const_mul (2*t))]
  rw [integral_const_mul,integral_const_mul]
  field_simp [pi_ne_zero]

lemma U14 (n:ℕ) (c:Fin (n+1)→ℝ) (k:Fin (n+1)) (t:ℝ) :
    (∑ j:Fin (n+1),|(fun j=>if j=k then c k+t else c j) j|) =
      (∑ j:Fin (n+1),|c j|) - |c k|+|c k+t|:=by
  let d:Fin (n+1)→ℝ:=fun j=>if j=k then c k+t else c j
  have hdk:d k=c k+t:=by dsimp [d]; simp
  have hdne:∀ j,j≠k→d j=c j:=by
    intro j hj
    dsimp [d]
    simp [hj]
  have hsum_d:(∑ j:Fin (n+1),|d j|)=|d k|+∑ j∈Finset.univ.erase k,|d j|:=by
    rw [← Finset.add_sum_erase (s:=Finset.univ) (f:=fun j=>|d j|) (a:=k) (Finset.mem_univ k)]
  have hsum_c:(∑ j:Fin (n+1),|c j|)=|c k|+∑ j∈Finset.univ.erase k,|c j|:=by
    rw [← Finset.add_sum_erase (s:=Finset.univ) (f:=fun j=>|c j|) (a:=k) (Finset.mem_univ k)]
  have herase:(∑ j∈Finset.univ.erase k,|d j|) =
      (∑ j∈Finset.univ.erase k,|c j|):=by
    apply Finset.sum_congr rfl
    intro j hj
    have hjk:j≠k:=Finset.ne_of_mem_erase hj
    rw [hdne j hjk]
  show (∑ j:Fin (n+1),|d j|)=_
  rw [hsum_d,hdk,hsum_c,herase]
  ring

lemma U15 (D E δ:ℝ) (hδ:0<δ)
    (h:∀ t:ℝ,0<t→t<δ→0≤D*t+E*t ^ 2):0≤D:=by
  by_contra hneg
  have hD:D<0:=lt_of_not_ge hneg
  let t:ℝ:=min (δ/2) ((-D)/(4*(|E|+1)))
  have htpos:0<t:=by
    dsimp [t]
    apply lt_min
    · linarith
    · apply div_pos
      · linarith
      · positivity
  have htδ:t<δ:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hineq:=h t htpos htδ
  have htbound:t≤(-D)/(4*(|E|+1)):=min_le_right _ _
  have hEt:|E| *t≤(-D)/4:=by
    have hfrac:|E|/(|E|+1)≤1:=by
      rw [div_le_one (by positivity)]
      linarith [abs_nonneg E]
    calc |E| *t≤|E| *((-D)/(4*(|E|+1))) :=
          mul_le_mul_of_nonneg_left htbound (abs_nonneg E)
      _=((-D)/4)*(|E|/(|E|+1)):=by field_simp
      _≤((-D)/4)*1:=mul_le_mul_of_nonneg_left hfrac (by linarith)
      _=(-D)/4:=by ring
  have hEbound:E*t ^ 2≤((-D)/4)*t:=by
    calc E*t ^ 2≤|E| *t ^ 2:=mul_le_mul_of_nonneg_right (le_abs_self E) (sq_nonneg t)
      _=(|E| *t)*t:=by ring
      _≤((-D)/4)*t:=mul_le_mul_of_nonneg_right hEt htpos.le
  have hDval:D*t=-((-D)*t):=by ring
  nlinarith only [hineq,hEbound,htpos,hD]

lemma U16 (D E δ:ℝ) (hδ:0<δ)
    (h:∀ t:ℝ,|t|<δ→0≤D*t+E*t ^ 2):D=0:=by
  have hpos:0≤D:=by
    apply U15 D E δ hδ
    intro t ht0 htδ
    exact h t (abs_lt.mpr ⟨by linarith,htδ⟩)
  have hneg:0≤-D:=by
    apply U15 (-D) E δ hδ
    intro t ht0 htδ
    have hh:=h (-t) (by rw [abs_neg]; exact abs_lt.mpr ⟨by linarith,htδ⟩)
    convert hh using 1
    ring
  linarith

lemma U17 (n:ℕ) (c:Fin (n+1)→ℝ) (k:Fin (n+1)) (t:ℝ) (w:ℝ) :
    poly (fun j=>if j=k then c k+t else c j) w =
      poly c w+t*Real.cos ((k.val:ℝ)*w):=by
  unfold poly
  have hfun:∀ j:Fin (n+1),(if j=k then c k+t else c j) =
      c j+(if j=k then t else 0):=by
    intro j; by_cases h:j=k <;> simp [h]
  simp_rw [hfun,add_mul]
  rw [Finset.sum_add_distrib]
  have hite:(∑ j:Fin (n+1),(if j=k then t else 0)*Real.cos ((j.val:ℝ)*w)) =
      t*Real.cos ((k.val:ℝ)*w):=by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hite]

lemma U18 (s:ℝ) (hs0:0<s) (hs:s<1/8)
    (n B:ℕ) (hB:1≤B) (c:Fin (n+1)→ℝ)
    (hmin:∀ d:Fin (n+1)→ℝ,
      dualObj s (Plan.mk n B) c≤dualObj s (Plan.mk n B) d) :
    ∀ k:Fin (n+1),
      let b:=(∫ w in band s,(1 - q w*poly c w)*(q w*Real.cos ((k.val:ℝ)*w)))/π
      |b|≤approxErr s c*(epsB B*gainNorm s) ∧
      (c k≠0→b=approxErr s c*(epsB B*gainNorm s)*(if 0<c k then (1:ℝ) else -1)):=by
  intro k
  let lam:ℝ:=epsB B*gainNorm s
  have hlam:0<lam:=by
    dsimp [lam]
    exact mul_pos (one_div_pos.mpr (dp hB)) (gp hs0 hs)
  let r:ℝ→ℝ:=fun w=>1 - q w*poly c w
  let A:ℝ→ℝ:=fun w=>q w*Real.cos ((k.val:ℝ)*w)
  let a:ℝ:=approxErr s c
  have ha:0<a:=U5 s hs0 hs n c
  let a2:ℝ:=(∫ w in band s,r w ^ 2)/π
  let b:ℝ:=(∫ w in band s,r w*A w)/π
  let c2:ℝ:=(∫ w in band s,A w ^ 2)/π
  have hr:ContinuousOn r (band s):=by
    have hq:ContinuousOn q (band s):=qc hs
    have hp:ContinuousOn (fun w:ℝ=>poly c w) (band s):=(U1 n c).continuousOn
    exact continuousOn_const.sub (hq.mul hp)
  have hA:ContinuousOn A (band s):=U7 s hs k.val
  have ha2:a ^ 2=a2:=by
    dsimp [a,a2,r,approxErr]
    rw [Real.sq_sqrt]
    apply div_nonneg
    · exact integral_nonneg_of_ae (Eventually.of_forall fun w=>sq_nonneg _)
    · exact pi_pos.le
  let S0:ℝ:=∑ j:Fin (n+1),|c j|
  have hdual_c:dualObj s (Plan.mk n B) c=a+lam*S0:=by
    dsimp [dualObj,quantErr,lam,a,S0]
  have hU0:∀ t:ℝ,0≤a2 - 2*t*b+t ^ 2*c2:=by
    intro t
    have hform:=U13 s hs0 hs hr hA t
    have heq:a2 - 2*t*b+t ^ 2*c2=(∫ w in band s,(r w - t*A w) ^ 2)/π:=by
      dsimp [a2,b,c2]
      linarith
    rw [heq]
    apply div_nonneg
    · exact integral_nonneg_of_ae (Eventually.of_forall fun w=>sq_nonneg _)
    · exact pi_pos.le
  have happrox_d:∀ t:ℝ,
      approxErr s (fun j=>if j=k then c k+t else c j) =
        Real.sqrt (a2 - 2*t*b+t ^ 2*c2):=by
    intro t
    unfold approxErr
    have hpt:∀ w:ℝ,(1 - q w*poly (fun j=>if j=k then c k+t else c j) w) ^ 2 =
        (r w - t*A w) ^ 2:=by
      intro w
      rw [U17]
      dsimp [r,A]
      ring
    have hcongr:(∫ w in band s,(1 - q w*poly (fun j=>if j=k then c k+t else c j) w) ^ 2) =
        ∫ w in band s,(r w - t*A w) ^ 2:=by
      apply setIntegral_congr_fun measurableSet_Icc
      intro w hw; exact hpt w
    rw [hcongr]
    rw [U13 s hs0 hs hr hA t]
  have hquant_d:∀ t:ℝ,
      quantErr s B (fun j=>if j=k then c k+t else c j) =
        lam*(S0 - |c k|+|c k+t|):=by
    intro t
    dsimp [quantErr,lam,S0]
    rw [U14 n c k t]
  have hmin_t:∀ t:ℝ,
      a+lam*S0 ≤
        Real.sqrt (a2 - 2*t*b+t ^ 2*c2)+lam*(S0 - |c k|+|c k+t|):=by
    intro t
    have h:=hmin (fun j=>if j=k then c k+t else c j)
    rw [hdual_c,dualObj,happrox_d t,hquant_d t] at h
    exact h
  have hsqrt_ge:∀ t:ℝ,
      a+lam*(|c k| - |c k+t|)≤Real.sqrt (a2 - 2*t*b+t ^ 2*c2):=by
    intro t
    have h:=hmin_t t
    linarith
  have hsq_ineq:∀ t:ℝ,0≤a+lam*(|c k| - |c k+t|) →
      (a+lam*(|c k| - |c k+t|)) ^ 2≤a2 - 2*t*b+t ^ 2*c2:=by
    intro t hrhs
    have h1:=hsqrt_ge t
    calc (a+lam*(|c k| - |c k+t|)) ^ 2
       ≤(Real.sqrt (a2 - 2*t*b+t ^ 2*c2)) ^ 2 :=
          pow_le_pow_left₀ hrhs h1 2
      _=a2 - 2*t*b+t ^ 2*c2:=Real.sq_sqrt (hU0 t)
  by_cases hck0:c k=0
  · constructor
    · have hble:b≤a*lam:=by
        let D:ℝ:=2*(a*lam - b)
        let E:ℝ:=c2 - lam ^ 2
        let δ:ℝ:=a/(2*lam)
        have hδ:0<δ:=by dsimp [δ]; positivity
        have hcoef:∀ t:ℝ,0<t→t<δ→0≤D*t+E*t ^ 2:=by
          intro t ht0 htδ
          have hrhs:0≤a+lam*(|c k| - |c k+t|):=by
            rw [hck0,abs_zero,zero_add,abs_of_pos ht0]
            have htle:t≤δ:=htδ.le
            have hδval:lam*δ=a/2:=by dsimp [δ]; field_simp [hlam.ne']
            nlinarith
          have hsq:=hsq_ineq t hrhs
          have hrhs_eq:a+lam*(|c k| - |c k+t|)=a - lam*t:=by
            rw [hck0,abs_zero,zero_add,abs_of_pos ht0]; ring
          rw [hrhs_eq,← ha2] at hsq
          dsimp [D,E]
          nlinarith only [hsq]
        have hD:=U15 D E δ hδ hcoef
        dsimp [D] at hD
        linarith
      have hbge:-a*lam≤b:=by
        let D:ℝ:=2*(a*lam+b)
        let E:ℝ:=c2 - lam ^ 2
        let δ:ℝ:=a/(2*lam)
        have hδ:0<δ:=by dsimp [δ]; positivity
        have hcoef:∀ t:ℝ,0<t→t<δ→0≤D*t+E*t ^ 2:=by
          intro t ht0 htδ
          have hrhs:0≤a+lam*(|c k| - |c k+(-t)|):=by
            rw [hck0,abs_zero,zero_add,abs_neg,abs_of_pos ht0]
            have htle:t≤δ:=htδ.le
            have hδval:lam*δ=a/2:=by dsimp [δ]; field_simp [hlam.ne']
            nlinarith
          have hsq:=hsq_ineq (-t) hrhs
          have hrhs_eq:a+lam*(|c k| - |c k+(-t)|)=a - lam*t:=by
            rw [hck0,abs_zero,zero_add,abs_neg,abs_of_pos ht0]; ring
          rw [hrhs_eq,← ha2] at hsq
          dsimp [D,E]
          nlinarith only [hsq]
        have hD:=U15 D E δ hδ hcoef
        dsimp [D] at hD
        linarith
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro hk
      exact absurd hck0 hk
  ·
      let sg:ℝ:=if 0<c k then (1:ℝ) else -1
      have hsg_abs:|sg|=1:=by
        dsimp [sg]; split_ifs <;> norm_num
      have hsg_sq:sg ^ 2=1:=by
        have:=hsg_abs
        calc sg ^ 2=|sg| ^ 2:=(sq_abs sg).symm
          _=1:=by rw [this]; norm_num
      have hlin_abs:∀ t:ℝ,|t|<min (|c k|/2) (a/(2*lam)) →
          |c k+t|=|c k|+sg*t:=by
        intro t ht
        have ht2:|t|< |c k|/2:=lt_of_lt_of_le ht (min_le_left _ _)
        by_cases hpos:0<c k
        · have hckabs:|c k|=c k:=abs_of_pos hpos
          rw [hckabs] at ht2
          have htlo:-c k/2<t:=by linarith [(abs_lt.mp ht2).1]
          have hsum_pos:0<c k+t:=by linarith
          rw [hckabs,abs_of_pos hsum_pos]
          dsimp [sg]
          simp [hpos]
        · have hckneg:c k<0:=lt_of_le_of_ne (le_of_not_gt hpos) hck0
          have hckabs:|c k|=-c k:=abs_of_neg hckneg
          rw [hckabs] at ht2
          have htup:t< -c k/2:=(abs_lt.mp ht2).2
          have hsum_neg:c k+t<0:=by linarith
          rw [hckabs,abs_of_neg hsum_neg]
          dsimp [sg]
          simp [hpos]
          ring
      have hbeq:b=a*lam*sg:=by
        let D:ℝ:=2*(a*lam*sg - b)
        let E:ℝ:=c2 - lam ^ 2
        let δ:ℝ:=min (|c k|/2) (a/(2*lam))
        have hckposabs:0< |c k|:=abs_pos.mpr hck0
        have hδ:0<δ:=by
          dsimp [δ]
          apply lt_min
          · positivity
          · positivity
        have hcoef:∀ t:ℝ,|t|<δ→0≤D*t+E*t ^ 2:=by
          intro t ht
          have hrhs:0≤a+lam*(|c k| - |c k+t|):=by
            rw [hlin_abs t ht]
            have htle:|t|<a/(2*lam):=lt_of_lt_of_le ht (min_le_right _ _)
            have hlamt:lam*|t|<a/2:=by
              have:=mul_lt_mul_of_pos_left htle hlam
              field_simp [hlam.ne'] at this
              linarith
            have hsgt:sg*t≤|t|:=by
              calc sg*t≤|sg*t|:=le_abs_self _
                _=|sg| *|t|:=abs_mul sg t
                _=|t|:=by rw [hsg_abs,one_mul]
            have:lam*(|c k| - (|c k|+sg*t))=- lam*(sg*t):=by ring
            rw [this]
            have hle:lam*(sg*t)<a/2:=by
              calc lam*(sg*t)≤lam*|t|:=mul_le_mul_of_nonneg_left hsgt hlam.le
                _<a/2:=hlamt
            linarith
          have hsq:=hsq_ineq t hrhs
          have hrhs_eq:a+lam*(|c k| - |c k+t|)=a - lam*sg*t:=by
            rw [hlin_abs t ht]; ring
          rw [hrhs_eq,← ha2] at hsq
          dsimp [D,E]
          have hexp:(a - lam*sg*t) ^ 2=a ^ 2 - 2*a*lam*sg*t+lam ^ 2*t ^ 2*sg ^ 2:=by ring
          rw [hexp,hsg_sq] at hsq
          nlinarith only [hsq]
        have hD:=U16 D E δ hδ hcoef
        dsimp [D] at hD
        linarith
      have hb_abs:|b|≤a*lam:=by
        rw [hbeq]
        calc |a*lam*sg|=|a*lam| *|sg|:=abs_mul _ _
          _=(a*lam)*1:=by
                rw [abs_of_nonneg (mul_nonneg ha.le hlam.le),hsg_abs]
          _=a*lam:=by ring
          _≤a*lam:=le_rfl
      refine ⟨hb_abs,?_⟩
      intro _hk
      change b=a*lam*(if 0<c k then 1 else -1)
      rw [hbeq]

lemma U21 (s:ℝ) (hs0:0<s) (hs:s<1/8)
    (n B:ℕ) (hB:1≤B) (c:Fin (n+1)→ℝ)
    (hmin:∀ d:Fin (n+1)→ℝ,
      dualObj s (Plan.mk n B) c≤dualObj s (Plan.mk n B) d) :
    ∃ h:ℝ→ℝ,
      ContinuousOn h (band s) ∧
      (∫ w in band s,h w ^ 2)/π=1 ∧
      (∫ w in band s,h w)/π=dualObj s (Plan.mk n B) c ∧
      (∀ j:ℤ,|j|≤(n:ℤ) →
        |(∫ w in band s,h w*(q w*Real.cos ((j:ℝ)*w)))/π|≤epsB B*gainNorm s):=by
  let a:ℝ:=approxErr s c
  have ha:0<a:=U5 s hs0 hs n c
  let r:ℝ→ℝ:=fun w=>1 - q w*poly c w
  let h:ℝ→ℝ:=fun w=>r w/a
  let lam:ℝ:=epsB B*gainNorm s
  have hlam:0<lam:=by
    dsimp [lam]
    exact mul_pos (one_div_pos.mpr (dp hB)) (gp hs0 hs)
  have hr:ContinuousOn r (band s):=by
    have hq:ContinuousOn q (band s):=qc hs
    have hp:ContinuousOn (fun w:ℝ=>poly c w) (band s):=(U1 n c).continuousOn
    exact continuousOn_const.sub (hq.mul hp)
  have hhcont:ContinuousOn h (band s):=hr.div_const a
  have hpb:=U18 s hs0 hs n B hB c hmin
  let b:Fin (n+1)→ℝ:=fun k =>
    (∫ w in band s,r w*(q w*Real.cos ((k.val:ℝ)*w)))/π
  have hble:∀ k:Fin (n+1),|b k|≤a*lam:=by
    intro k
    exact (hpb k).1
  have hbeq:∀ k:Fin (n+1),c k≠0 →
      b k=a*lam*(if 0<c k then (1:ℝ) else -1):=by
    intro k hk
    exact (hpb k).2 hk
  have ha2:a ^ 2=(∫ w in band s,r w ^ 2)/π:=by
    dsimp [a,r,approxErr]
    rw [Real.sq_sqrt]
    apply div_nonneg
    · exact integral_nonneg_of_ae (Eventually.of_forall fun w=>sq_nonneg _)
    · exact pi_pos.le
  have hh2:(∫ w in band s,h w ^ 2)/π=1:=by
    have hcongr:(∫ w in band s,h w ^ 2) =
        ∫ w in band s,(1/a ^ 2)*r w ^ 2:=by
      apply setIntegral_congr_fun measurableSet_Icc
      intro w hw
      dsimp [h]
      field_simp [ha.ne']
    rw [hcongr,MeasureTheory.integral_const_mul]
    have hI:(∫ w in band s,r w ^ 2)=a ^ 2*π:=by
      rw [ha2]
      field_simp [pi_ne_zero]
    rw [hI]
    field_simp [ha.ne']
  have hsplit_k:∀ k:Fin (n+1),
      (∫ w in band s,h w*(q w*Real.cos ((k.val:ℝ)*w)))/π=b k/a:=by
    intro k
    have hcongr:(∫ w in band s,h w*(q w*Real.cos ((k.val:ℝ)*w))) =
        (1/a)*(∫ w in band s,r w*(q w*Real.cos ((k.val:ℝ)*w))):=by
      rw [← MeasureTheory.integral_const_mul (1/a)
        (fun w=>r w*(q w*Real.cos ((k.val:ℝ)*w)))]
      apply setIntegral_congr_fun measurableSet_Icc
      intro w hw
      dsimp [h]
      ring
    rw [hcongr]
    dsimp [b]
    field_simp [ha.ne']
  have hbounded_k:∀ k:Fin (n+1),
      |(∫ w in band s,h w*(q w*Real.cos ((k.val:ℝ)*w)))/π|≤lam:=by
    intro k
    rw [hsplit_k k,abs_div,abs_of_pos ha]
    have h1:=hble k
    have h2:|b k|/a≤(a*lam)/a:=by
      apply div_le_div_of_nonneg_right h1 ha.le
    have h3:(a*lam)/a=lam:=by field_simp [ha.ne']
    linarith
  have hterm_cont:∀ k:Fin (n+1),
      ContinuousOn (fun w:ℝ=>h w*(q w*Real.cos ((k.val:ℝ)*w))) (band s):=by
    intro k
    exact hhcont.mul (U7 s hs k.val)
  have hcenter:(∫ w in band s,h w)/π=dualObj s (Plan.mk n B) c:=by
    let S0:ℝ:=∑ k:Fin (n+1),|c k|
    have hpoint:∀ w:ℝ,h w=h w*r w +
        ∑ k:Fin (n+1),c k*(h w*(q w*Real.cos ((k.val:ℝ)*w))):=by
      intro w
      have hpoly:q w*poly c w=∑ k:Fin (n+1),c k*(q w*Real.cos ((k.val:ℝ)*w)):=by
        unfold poly
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk; ring
      have h1:r w+q w*poly c w=1:=by dsimp [r]; ring
      calc h w=h w*1:=by ring
        _=h w*(r w+q w*poly c w):=by rw [h1]
        _=h w*r w+h w*(q w*poly c w):=by ring
        _=h w*r w+h w*(∑ k:Fin (n+1),c k*(q w*Real.cos ((k.val:ℝ)*w))):=by rw [hpoly]
        _=h w*r w+∑ k:Fin (n+1),c k*(h w*(q w*Real.cos ((k.val:ℝ)*w))):=by
              rw [Finset.mul_sum]
              congr 1
              apply Finset.sum_congr rfl
              intro k hk; ring
    have hsum_cont:ContinuousOn
        (fun w:ℝ=>∑ k:Fin (n+1),c k*(h w*(q w*Real.cos ((k.val:ℝ)*w)))) (band s):=by
      apply continuousOn_finsetSum
      intro k hk
      exact continuousOn_const.mul (hterm_cont k)
    have hrterm:ContinuousOn (fun w:ℝ=>h w*r w) (band s):=hhcont.mul hr
    have hcongr:(∫ w in band s,h w) =
        ∫ w in band s,(h w*r w +
          ∑ k:Fin (n+1),c k*(h w*(q w*Real.cos ((k.val:ℝ)*w)))):=by
      apply setIntegral_congr_fun measurableSet_Icc
      intro w hw; exact hpoint w
    rw [hcongr,MeasureTheory.integral_add (U6 hrterm) (U6 hsum_cont)]
    have hsum_eval:(∫ w in band s,∑ k:Fin (n+1),c k*(h w*(q w*Real.cos ((k.val:ℝ)*w)))) =
        ∑ k:Fin (n+1),c k*(∫ w in band s,h w*(q w*Real.cos ((k.val:ℝ)*w))):=by
      rw [MeasureTheory.integral_finsetSum (Finset.univ)
        (fun k _=>(U6 (hterm_cont k)).const_mul (c k))]
      apply Finset.sum_congr rfl
      intro k hk
      rw [MeasureTheory.integral_const_mul]
    rw [hsum_eval]
    have hhr:(∫ w in band s,h w*r w)/π=a:=by
      have hcongr2:(∫ w in band s,h w*r w)=(1/a)*(∫ w in band s,r w ^ 2):=by
        rw [← MeasureTheory.integral_const_mul (1/a) (fun w=>r w ^ 2)]
        apply setIntegral_congr_fun measurableSet_Icc
        intro w hw
        dsimp [h]
        field_simp [ha.ne']
      rw [hcongr2]
      have hdiv2:((1/a)*(∫ w in band s,r w ^ 2))/π =
          (1/a)*((∫ w in band s,r w ^ 2)/π):=by
        rw [div_eq_mul_inv,div_eq_mul_inv]
        ring
      rw [hdiv2,← ha2]
      field_simp [ha.ne']
    have hsum_term:∀ k:Fin (n+1),c k*((∫ w in band s,h w*(q w*Real.cos ((k.val:ℝ)*w)))/π) =
        lam*|c k|:=by
      intro k
      rw [hsplit_k k]
      by_cases hk:c k=0
      · rw [hk,abs_zero]; ring
      · have hsign:c k*(if 0<c k then (1:ℝ) else -1)=|c k|:=by
          by_cases hpos:0<c k
          · have hite:(if 0<c k then (1:ℝ) else -1)=1:=by simp [hpos]
            rw [hite,abs_of_pos hpos]; ring
          · have hneg:c k<0:=lt_of_le_of_ne (le_of_not_gt hpos) hk
            have hite:(if 0<c k then (1:ℝ) else -1)=-1:=by simp [hpos]
            rw [hite,abs_of_neg hneg]; ring
        rw [hbeq k hk]
        field_simp [ha.ne']
        exact hsign
    have hdiv_split:((∫ w in band s,h w*r w) +
        ∑ k:Fin (n+1),c k*(∫ w in band s,h w*(q w*Real.cos ((k.val:ℝ)*w))))/π =
        (∫ w in band s,h w*r w)/π +
          ∑ k:Fin (n+1),c k*((∫ w in band s,h w*(q w*Real.cos ((k.val:ℝ)*w)))/π):=by
      rw [add_div,Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk; ring
    rw [hdiv_split,hhr]
    simp_rw [hsum_term]
    rw [← Finset.mul_sum]
    have hdual_c:dualObj s (Plan.mk n B) c=a+lam*S0:=by
      dsimp [dualObj,quantErr,lam,a,S0]
    rw [hdual_c]
  have hres_int:∀ j:ℤ,|j|≤(n:ℤ) →
      |(∫ w in band s,h w*(q w*Real.cos ((j:ℝ)*w)))/π|≤lam:=by
    intro j hj
    have hnat:j.natAbs≤n:=by
      have h1:((j.natAbs:ℤ))≤(n:ℤ):=by
        rw [← Int.abs_eq_natAbs]
        exact hj
      exact_mod_cast h1
    let k:Fin (n+1):=⟨j.natAbs,Nat.lt_succ_of_le hnat⟩
    have hcos:∀ w:ℝ,Real.cos ((j:ℝ)*w)=Real.cos ((k.val:ℝ)*w):=by
      intro w
      have hcase:=Int.natAbs_eq j
      rcases hcase with hpos | hneg
      · have hcast:(j:ℝ)=(j.natAbs:ℝ):=by
          rw [hpos]; simp
        rw [hcast]
      · have hcast:(j:ℝ)=-(j.natAbs:ℝ):=by
          rw [hneg]; simp
        rw [hcast,neg_mul,Real.cos_neg]
    have hcongr:(∫ w in band s,h w*(q w*Real.cos ((j:ℝ)*w))) =
        (∫ w in band s,h w*(q w*Real.cos ((k.val:ℝ)*w))):=by
      apply setIntegral_congr_fun measurableSet_Icc
      intro w hw; dsimp only; rw [hcos w]
    rw [hcongr]
    exact hbounded_k k
  exact ⟨h,hhcont,hh2,hcenter,by simpa [lam] using hres_int⟩


theorem analyticRadius_le_radius {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 8)
    (n B : ℕ) (hB : 1 ≤ B) :
    analyticRadius s (Plan.mk n B) ≤ radius s (Plan.mk n B) := by
  obtain ⟨c, hcmin⟩ := U12 s hs0 hs n B hB
  obtain ⟨h, hhcont, hh2, hcenter, hres⟩ := U21 s hs0 hs n B hB c hcmin
  have hh2le : (∫ w in band s, h w ^ 2) / π ≤ 1 := by rw [hh2]
  have hres' : ∀ j : ℤ, |j| ≤ (n : ℤ) →
      |(∫ w in band s, q w * (h w * Real.cos ((j : ℝ) * w))) / π| ≤ epsB B * gainNorm s := by
    intro j hj
    have h1 := hres j hj
    have hcongr : (∫ w in band s, q w * (h w * Real.cos ((j : ℝ) * w))) =
        ∫ w in band s, h w * (q w * Real.cos ((j : ℝ) * w)) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro w hw; ring
    rw [hcongr]
    exact h1
  have hle := dual_witness_le_radius hs0 hs hB hhcont hh2le hres'
  rw [hcenter] at hle
  have hdual : dualObj s (Plan.mk n B) c ≤ radius s (Plan.mk n B) := by
    have hnn : 0 ≤ dualObj s (Plan.mk n B) c := by
      unfold dualObj
      have h1 : 0 ≤ approxErr s c := Real.sqrt_nonneg _
      have h2 : 0 ≤ quantErr s B c := by
        unfold quantErr
        exact mul_nonneg (mul_nonneg (epsB_pos hB).le (gp hs0 hs).le)
          (Finset.sum_nonneg fun k _ => abs_nonneg _)
      linarith
    rwa [abs_of_nonneg hnn] at hle
  have hbdd : BddBelow (Set.range (dualObj s (Plan.mk n B))) := by
    refine ⟨0, ?_⟩
    rintro y ⟨d, rfl⟩
    unfold dualObj
    have h1 : 0 ≤ approxErr s d := Real.sqrt_nonneg _
    have h2 : 0 ≤ quantErr s B d := by
      unfold quantErr
      exact mul_nonneg (mul_nonneg (epsB_pos hB).le (gp hs0 hs).le)
        (Finset.sum_nonneg fun k _ => abs_nonneg _)
    linarith
  exact le_trans (csInf_le hbdd ⟨c, rfl⟩) hdual

#print axioms dual_witness_le_radius
#print axioms analyticRadius_le_radius


theorem minimaxUpper : ∀ s : ℝ, 0 < s → s < 1 / 8 → ∀ p : Plan, 0 < p.bits →
    radius s p ≤ analyticRadius s p := by
  let decode (B : ℕ) (r : ℝ) : ℝ :=
    2 * (binIndex B r : ℝ) / ((2 ^ B - 1 : ℕ) : ℝ) - 1

  have decode_error (B : ℕ) (hB : 1 ≤ B) {r : ℝ} (hr₁ : -1 ≤ r) (hr₂ : r ≤ 1) :
      0 ≤ r - decode B r ∧ r - decode B r ≤ 2 / ((2 ^ B - 1 : ℕ) : ℝ) := by
    let L : ℕ := 2 ^ B - 1
    let y : ℝ := (r + 1) * (L : ℝ) / 2
    let k : ℕ := min (L - 1) ⌊y⌋₊
    have hpow : 1 < 2 ^ B := by
      simpa using pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) hB
    have hL : 0 < L := by dsimp [L]; omega
    have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hy₀ : 0 ≤ y := by
      dsimp [y]
      exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by norm_num)
    have hyL : y ≤ (L : ℝ) := by
      dsimp [y]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hky : (k : ℝ) ≤ y := by
      have hk : k ≤ ⌊y⌋₊ := by
        dsimp [k]
        exact Nat.min_le_right _ _
      have hkR : (k : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hk
      exact hkR.trans (Nat.floor_le hy₀)
    have hyk : y ≤ (k : ℝ) + 1 := by
      by_cases h : ⌊y⌋₊ ≤ L - 1
      · have hk : k = ⌊y⌋₊ := by
          dsimp [k]
          exact Nat.min_eq_right h
        rw [hk]
        exact (Nat.lt_floor_add_one y).le
      · have hk : k = L - 1 := by
          dsimp [k]
          exact Nat.min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge h))
        have hkR : (k : ℝ) = (L : ℝ) - 1 := by
          rw [hk, Nat.cast_sub (by omega : 1 ≤ L)]
          norm_num
        rw [hkR]
        linarith
    have hdecode : decode B r = 2 * (k : ℝ) / (L : ℝ) - 1 := by
      rfl
    have hdiff : r - decode B r = 2 * (y - (k : ℝ)) / (L : ℝ) := by
      rw [hdecode]
      dsimp [y]
      field_simp [hLR.ne']
      ring
    rw [hdiff]
    change 0 ≤ 2 * (y - (k : ℝ)) / (L : ℝ) ∧
      2 * (y - (k : ℝ)) / (L : ℝ) ≤ 2 / (L : ℝ)
    constructor
    · positivity
    · rw [div_le_iff₀ hLR]
      have htwo : 2 / (L : ℝ) * (L : ℝ) = 2 := by field_simp
      rw [htwo]
      nlinarith

  let decodeIndex (B : ℕ) (k : ℕ) : ℝ :=
    (2 * (k : ℝ) + 1) / ((2 ^ B - 1 : ℕ) : ℝ) - 1

  let weight (s : ℝ) (j : ℤ) (w : ℝ) : ℂ :=
    ((q w / gainNorm s : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * w : ℝ) : ℂ) * Complex.I)

  let approx (s : ℝ) (n : ℕ) (d : Fin (2 * n + 1) → ℝ) (w : ℝ) : ℂ :=
    1 - ∑ i, (d i : ℂ) * weight s ((i.val : ℤ) - (n : ℤ)) w

  let decodeMid (B : ℕ) (r : ℝ) : ℝ :=
    (2 * (binIndex B r : ℝ) + 1) / ((2 ^ B - 1 : ℕ) : ℝ) - 1

  have decodeIndex_bin (B : ℕ) (r : ℝ) :
      decodeIndex B (binIndex B r) = decodeMid B r := by
    rfl

  have decodeMid_error (B : ℕ) (hB : 1 ≤ B) {r : ℝ} (hr₁ : -1 ≤ r) (hr₂ : r ≤ 1) :
      |r - decodeMid B r| ≤ 1 / ((2 ^ B - 1 : ℕ) : ℝ) := by
    have hb := decode_error B hB hr₁ hr₂
    have hmid : decodeMid B r = decode B r + 1 / ((2 ^ B - 1 : ℕ) : ℝ) := by
      dsimp [decodeMid, decode]
      ring
    rw [hmid, abs_le]
    have htwo : 2 / ((2 ^ B - 1 : ℕ) : ℝ) =
        1 / ((2 ^ B - 1 : ℕ) : ℝ) + 1 / ((2 ^ B - 1 : ℕ) : ℝ) := by ring
    constructor <;> linarith [hb.1, hb.2, htwo]

  have residual_eq_integral_weight (s : ℝ) {F : ℝ → ℂ} (j : ℤ) :
      residual s F j = (∫ w in band s, (F w * weight s j w).re) / π := by
    let E : ℝ → ℂ := fun w => Complex.exp ((((j : ℝ) * w : ℝ) : ℂ) * Complex.I)
    change (∫ w in band s, q w * (F w * E w).re) / (π * gainNorm s) = _
    rw [mul_comm π (gainNorm s), ← div_div]
    congr 1
    rw [← integral_div]
    apply setIntegral_congr_fun measurableSet_Icc
    intro w _
    dsimp [weight, E]
    rw [show F w * (((q w / gainNorm s : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * w : ℝ) : ℂ) * Complex.I)) =
      (((q w / gainNorm s : ℝ) : ℂ) * (F w * Complex.exp ((((j : ℝ) * w : ℝ) : ℂ) * Complex.I))) by ring,
      Complex.mul_re]
    simp
    ring

  have continuousOn_weight (s : ℝ) (hs : s < 1 / 8) (j : ℤ) :
      ContinuousOn (weight s j) (band s) := by
    have hq : ContinuousOn (fun w => q w / gainNorm s) (band s) :=
      (qc hs).div_const _
    apply ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hq)
    fun_prop

  have integral_norm_weight (s : ℝ) (hs₀ : 0 < s) (hs : s < 1 / 8) (j : ℤ) :
      (∫ w in band s, ‖weight s j w‖ ^ 2) = π := by
    rw [← pq hs₀ hs]
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw
    have hq0 := (qp hs hw).le
    have hG0 := (gp hs₀ hs).le
    dsimp [weight]
    rw [norm_mul, Complex.norm_real, norm_eq_abs,
      abs_of_nonneg (div_nonneg hq0 hG0), Complex.norm_exp_ofReal_mul_I, mul_one, div_pow]

  have residual_abs_le (s : ℝ) (hs₀ : 0 < s) (hs : s < 1 / 8) {F : ℝ → ℂ}
      (hF : admissible s F) (j : ℤ) : |residual s F j| ≤ 1 := by
    rw [residual_eq_integral_weight]
    have hgmem : MemLp (weight s j) 2 (volume.restrict (band s)) :=
      mc (continuousOn_weight s hs j)
    have h := cs hF hgmem
    rw [integral_norm_weight s hs₀ hs j, div_self pi_pos.ne', sqrt_one] at h
    exact h

  have radius_le_linear_decoder_mid (s : ℝ) (hs₀ : 0 < s) (hs : s < 1 / 8)
      (n B : ℕ) (hB : 1 ≤ B) (d : Fin (2 * n + 1) → ℝ) :
      radius s (Plan.mk n B) ≤
        sqrt ((∫ w in band s, ‖approx s n d w‖ ^ 2) / π) +
          (1 / ((2 ^ B - 1 : ℕ) : ℝ)) * ∑ i, |d i| := by
    let L : ℝ := ((2 ^ B - 1 : ℕ) : ℝ)
    let R : ℝ := sqrt ((∫ w in band s, ‖approx s n d w‖ ^ 2) / π)
    let D : (Fin (2 * n + 1) → ℕ) → ℝ := fun ρ => ∑ i, d i * decodeIndex B (ρ i)
    have hL : 0 < L := by dsimp [L]; exact dp hB
    have hgcont : ContinuousOn (approx s n d) (band s) := by
      have hq : ContinuousOn (fun w => q w / gainNorm s) (band s) :=
        (qc hs).div_const _
      have hw (j : ℤ) : ContinuousOn (weight s j) (band s) := by
        apply ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hq)
        fun_prop
      apply continuousOn_const.sub
      apply continuousOn_finsetSum
      intro i _
      exact (hw _).const_mul _
    have hgmem : MemLp (approx s n d) 2 (volume.restrict (band s)) := mc hgcont
    apply radius_le_of_decoder s (Plan.mk n B) _ (by positivity) D
    intro F hF
    have hres (i : Fin (2 * n + 1)) :
        residual s F ((i.val : ℤ) - (n : ℤ)) =
          (∫ w in band s, (F w * weight s ((i.val : ℤ) - (n : ℤ)) w).re) / π := by
      exact residual_eq_integral_weight s _
    have hFi (i : Fin (2 * n + 1)) :
        IntegrableOn (fun w => (F w * weight s ((i.val : ℤ) - (n : ℤ)) w).re) (band s) := by
      let j : ℤ := (i.val : ℤ) - (n : ℤ)
      let E : ℝ → ℂ := fun w => Complex.exp ((((j : ℝ) * w : ℝ) : ℂ) * Complex.I)
      have h : IntegrableOn (fun w => (1 / gainNorm s) * (q w * (F w * E w).re)) (band s) :=
        (ri hs hF j).const_mul (1 / gainNorm s)
      refine h.congr_fun (fun w _ => ?_) measurableSet_Icc
      change (1 / gainNorm s) * (q w * (F w * E w).re) = (F w * weight s j w).re
      change _ = (F w * (((q w / gainNorm s : ℝ) : ℂ) *
        Complex.exp ((((j : ℝ) * w : ℝ) : ℂ) * Complex.I))).re
      rw [show F w * (((q w / gainNorm s : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * w : ℝ) : ℂ) * Complex.I)) =
        (((q w / gainNorm s : ℝ) : ℂ) * (F w * Complex.exp ((((j : ℝ) * w : ℝ) : ℂ) * Complex.I))) by ring,
        Complex.mul_re]
      simp
      field_simp [(gp hs₀ hs).ne']
      simp [E]
    have hpt : (fun w => (F w * approx s n d w).re) =
        fun w => (F w).re - ∑ i, d i * (F w * weight s ((i.val : ℤ) - (n : ℤ)) w).re := by
      funext w
      have hcomplex : F w * approx s n d w =
          F w - ∑ i, (d i : ℂ) * (F w * weight s ((i.val : ℤ) - (n : ℤ)) w) := by
        dsimp [approx]
        rw [mul_sub, mul_one, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hcomplex, Complex.sub_re, Complex.re_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp [Complex.mul_re]
    have hcenter : center s F - ∑ i, d i * residual s F ((i.val : ℤ) - (n : ℤ)) =
        (∫ w in band s, (F w * approx s n d w).re) / π := by
      rw [hpt]
      have hsum : IntegrableOn
          (fun w => ∑ i, d i * (F w * weight s ((i.val : ℤ) - (n : ℤ)) w).re) (band s) :=
        integrable_finsetSum _ (fun i _ => (hFi i).const_mul (d i))
      have hFre : IntegrableOn (fun w => (F w).re) (band s) := hF.1.re
      rw [integral_sub (μ := volume.restrict (band s)) hFre hsum,
        integral_finsetSum (μ := volume.restrict (band s)) _ (fun i _ => (hFi i).const_mul (d i))]
      simp_rw [hres]
      unfold center
      simp only [integral_const_mul, ← mul_div_assoc]
      rw [← Finset.sum_div]
      ring
    have hquant : |∑ i, d i * (residual s F ((i.val : ℤ) - (n : ℤ)) -
        decodeIndex B (record s (Plan.mk n B) F i))| ≤ (1 / L) * ∑ i, |d i| := by
      calc
        _ ≤ ∑ i, |d i * (residual s F ((i.val : ℤ) - (n : ℤ)) -
            decodeIndex B (record s (Plan.mk n B) F i))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (1 / L) * |d i| := by
          apply Finset.sum_le_sum
          intro i _
          have hr := residual_abs_le s hs₀ hs hF ((i.val : ℤ) - (n : ℤ))
          have hb := decodeMid_error B hB (abs_le.mp hr).1 (abs_le.mp hr).2
          have hrec : decodeIndex B (record s (Plan.mk n B) F i) =
              decodeMid B (residual s F ((i.val : ℤ) - (n : ℤ))) := by
            simpa [record] using
              (decodeIndex_bin B (residual s F ((i.val : ℤ) - (n : ℤ))))
          rw [hrec, abs_mul]
          have hd : |residual s F ((i.val : ℤ) - (n : ℤ)) -
              decodeMid B (residual s F ((i.val : ℤ) - (n : ℤ)))| ≤ 1 / L := by
            dsimp [L]
            exact hb
          calc
            |d i| * |residual s F ((i.val : ℤ) - (n : ℤ)) -
                decodeMid B (residual s F ((i.val : ℤ) - (n : ℤ)))| ≤
                |d i| * (1 / L) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
            _ = (1 / L) * |d i| := by ring
        _ = (1 / L) * ∑ i, |d i| := by rw [Finset.mul_sum]
    have hsplit : center s F - D (record s (Plan.mk n B) F) =
        (center s F - ∑ i, d i * residual s F ((i.val : ℤ) - (n : ℤ))) +
          ∑ i, d i * (residual s F ((i.val : ℤ) - (n : ℤ)) -
            decodeIndex B (record s (Plan.mk n B) F i)) := by
      dsimp [D]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    calc
      _ ≤ |center s F - ∑ i, d i * residual s F ((i.val : ℤ) - (n : ℤ))| +
          |∑ i, d i * (residual s F ((i.val : ℤ) - (n : ℤ)) -
            decodeIndex B (record s (Plan.mk n B) F i))| := abs_add_le _ _
      _ ≤ R + (1 / L) * ∑ i, |d i| := by
        apply add_le_add _ hquant
        rw [hcenter]
        simpa [R] using cs (s := s) hF hgmem
      _ = sqrt ((∫ w in band s, ‖approx s n d w‖ ^ 2) / π) +
          (1 / ((2 ^ B - 1 : ℕ) : ℝ)) * ∑ i, |d i| := by rfl

  let sampleEquiv (n : ℕ) : Fin n ⊕ Fin (n + 1) ≃ Fin (2 * n + 1) :=
    (Equiv.sumCongr (Fin.revPerm (n := n)) (Equiv.refl (Fin (n + 1)))).trans
      (finSumFinEquiv.trans (finCongr (show n + (n + 1) = 2 * n + 1 by omega)))

  let coeff (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) (i : Fin (2 * n + 1)) : ℝ :=
    match (sampleEquiv n).symm i with
    | Sum.inl k => gainNorm s / 2 * c k.succ
    | Sum.inr k => if k = 0 then gainNorm s * c k else gainNorm s / 2 * c k
  have sampleEquiv_inl_val (n : ℕ) (k : Fin n) :
      (sampleEquiv n (Sum.inl k)).val = k.rev.val := by
    simp [sampleEquiv]

  have sampleEquiv_inr_val (n : ℕ) (k : Fin (n + 1)) :
      (sampleEquiv n (Sum.inr k)).val = n + k.val := by
    simp [sampleEquiv]

  have coeff_inl (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) (k : Fin n) :
      coeff s c (sampleEquiv n (Sum.inl k)) = gainNorm s / 2 * c k.succ := by
    simp [coeff]

  have coeff_inr (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
      coeff s c (sampleEquiv n (Sum.inr k)) =
        if k = 0 then gainNorm s * c k else gainNorm s / 2 * c k := by
    simp [coeff]

  have sum_abs_coeff (s : ℝ) (hg : 0 < gainNorm s) {n : ℕ} (c : Fin (n + 1) → ℝ) :
      ∑ i, |coeff s c i| = gainNorm s * ∑ k, |c k| := by
    rw [← Equiv.sum_comp (sampleEquiv n) (fun i => |coeff s c i|), Fintype.sum_sum_type]
    simp only [coeff_inl, coeff_inr]
    rw [Fin.sum_univ_succ (fun k => |if k = 0 then gainNorm s * c k else gainNorm s / 2 * c k|)]
    simp only [↓reduceIte, Fin.succ_ne_zero,
      ↓reduceIte]
    have hleft : (∑ k : Fin n, |gainNorm s / 2 * c k.succ|) =
        ∑ k : Fin n, (gainNorm s / 2) * |c k.succ| := by
      apply Finset.sum_congr rfl
      intro k _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ gainNorm s / 2)]
    rw [hleft]
    rw [abs_mul, abs_of_nonneg hg.le]
    rw [Fin.sum_univ_succ (fun k => |c k|)]
    rw [← Finset.mul_sum]
    ring

  have approx_coeff (s : ℝ) (hg : 0 < gainNorm s) {n : ℕ}
      (c : Fin (n + 1) → ℝ) (w : ℝ) :
      approx s n (coeff s c) w = ((1 - q w * poly c w : ℝ) : ℂ) := by
    dsimp [approx]
    rw [← Equiv.sum_comp (sampleEquiv n)
      (fun i => (coeff s c i : ℂ) * weight s ((i.val : ℤ) - (n : ℤ)) w), Fintype.sum_sum_type]
    simp only [coeff_inl, coeff_inr, sampleEquiv_inl_val, sampleEquiv_inr_val]
    rw [Fin.sum_univ_succ (fun k => ((if k = 0 then gainNorm s * c k else gainNorm s / 2 * c k : ℝ) : ℂ) *
      weight s (((n + k.val : ℕ) : ℤ) - (n : ℤ)) w)]
    simp only [Fin.val_zero, ↓reduceIte, Fin.succ_ne_zero,
      ↓reduceIte]
    have hzero : weight s (((n + 0 : ℕ) : ℤ) - (n : ℤ)) w = ((q w / gainNorm s : ℝ) : ℂ) := by
      simp [weight]
    rw [hzero]
    have hpair (k : Fin n) :
        ((gainNorm s / 2 * c k.succ : ℝ) : ℂ) *
            weight s (((k.rev.val : ℕ) : ℤ) - (n : ℤ)) w +
          ((gainNorm s / 2 * c k.succ : ℝ) : ℂ) *
            weight s (((n + k.succ.val : ℕ) : ℤ) - (n : ℤ)) w =
          (q w : ℂ) * (c k.succ : ℂ) * (Real.cos ((k.succ.val : ℝ) * w) : ℂ) := by
      have hk := k.isLt
      have hkrev : k.rev.val + (k.val + 1) = n := by
        rw [Fin.val_rev]
        omega
      have hleft : (((k.rev.val : ℕ) : ℤ) - (n : ℤ)) = -(k.succ.val : ℤ) := by
        rw [Fin.val_succ]
        push_cast
        omega
      have hright : (((n + k.succ.val : ℕ) : ℤ) - (n : ℤ)) = (k.succ.val : ℤ) := by
        push_cast
        ring
      rw [hleft, hright]
      have hp := exp_pair ((k.succ.val : ℝ) * w)
      simp only [Fin.val_succ] at hp ⊢
      dsimp [weight]
      push_cast at hp ⊢
      simp only [neg_mul] at hp ⊢
      field_simp [hg.ne']
      linear_combination 2 * (q w * (c k.succ : ℝ) : ℂ) * hp
    rw [show (∑ k : Fin n, ((gainNorm s / 2 * c k.succ : ℝ) : ℂ) *
        weight s (((k.rev.val : ℕ) : ℤ) - (n : ℤ)) w) +
        (((gainNorm s * c 0 : ℝ) : ℂ) * ((q w / gainNorm s : ℝ) : ℂ) +
          ∑ k : Fin n, ((gainNorm s / 2 * c k.succ : ℝ) : ℂ) *
            weight s (((n + k.succ.val : ℕ) : ℤ) - (n : ℤ)) w) =
        ((gainNorm s * c 0 : ℝ) : ℂ) * ((q w / gainNorm s : ℝ) : ℂ) +
          ∑ k : Fin n, (((gainNorm s / 2 * c k.succ : ℝ) : ℂ) *
            weight s (((k.rev.val : ℕ) : ℤ) - (n : ℤ)) w +
          ((gainNorm s / 2 * c k.succ : ℝ) : ℂ) *
            weight s (((n + k.succ.val : ℕ) : ℤ) - (n : ℤ)) w) by
      rw [Finset.sum_add_distrib]
      ring]
    simp_rw [hpair]
    dsimp only [poly]
    rw [Fin.sum_univ_succ (fun k => c k * Real.cos ((k.val : ℝ) * w))]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Fin.val_succ]
    push_cast
    have hz : (gainNorm s : ℂ) * (c 0 : ℂ) * ((q w : ℂ) / (gainNorm s : ℂ)) =
        (q w : ℂ) * (c 0 : ℂ) := by
      field_simp [hg.ne']
    have hs : (∑ x : Fin n, (q w : ℂ) * (c x.succ : ℂ) *
        Complex.cos (((x.val : ℂ) + 1) * (w : ℂ))) =
        (q w : ℂ) * ∑ x : Fin n, (c x.succ : ℂ) *
          Complex.cos (((x.val : ℂ) + 1) * (w : ℂ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hz, hs, mul_add]


  have radius_le_dualObj (s : ℝ) (hs₀ : 0 < s) (hs : s < 1 / 8)
      (n B : ℕ) (hB : 1 ≤ B) (c : Fin (n + 1) → ℝ) :
      radius s (Plan.mk n B) ≤ dualObj s (Plan.mk n B) c := by
    have hg : 0 < gainNorm s := gp hs₀ hs
    have hrad := radius_le_linear_decoder_mid s hs₀ hs n B hB (coeff s c)
    have happrox : (fun w => ‖approx s n (coeff s c) w‖ ^ 2) =
        (fun w => (1 - q w * poly c w) ^ 2) := by
      funext w
      rw [approx_coeff s hg c w]
      rw [Complex.norm_real, norm_eq_abs, sq_abs]
    rw [happrox, sum_abs_coeff s hg] at hrad
    dsimp [dualObj]
    convert hrad using 1
    dsimp [approxErr, quantErr, epsB]
    ring

  intro s hs₀ hs p hp
  rcases p with ⟨n, B⟩
  have hB : 1 ≤ B := hp
  refine le_csInf ⟨dualObj s (Plan.mk n B) (fun _ => 0), ⟨fun _ => 0, rfl⟩⟩ ?_
  rintro e ⟨c, rfl⟩
  exact radius_le_dualObj s hs₀ hs n B hB c

#print axioms minimaxUpper


#print axioms dual_witness_le_radius
#print axioms analyticRadius_le_radius
#print axioms minimaxUpper

end CD005CompactMinimax
