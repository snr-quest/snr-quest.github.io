import CD005Discrete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Discrete

namespace CD005Envelope

/-!
# Transport from the cosine-polynomial dual objective to the z-variable
# two-interval polynomial problem (CD-005).

The band `band s = [(1/8-s)π, (1/8+s)π]` is mapped by the affine change of
variable `z = (cos w - xMid s) / zScale s` onto `[-1,1]`, with inverse
`cos w = xMid s + zScale s * z`.  The full cosine variable interval
`w ∈ [0,π]` becomes `z ∈ [A s, R s]`, where `A s` and `R s` are the
condenser endpoints.  The target `1/q(w)` becomes
`target s z = 1 / q (arccos (xOfZ s z))` on `[-1,1]`, and the weighted `L²`
approximation error is equivalent to the unweighted `L²` error of
`target s - Q` for the transformed polynomial
`Q z = chebPoly c (xOfZ s z)`.

The quantisation term is equivalent to the full-interval sup norm on
`[A s, R s]` by the discrete Chebyshev coefficient bound in
`CD005Discrete` (originally m8 of swarm smybn6cbt).
-/

def xMid (s : ℝ) : ℝ := Real.cos (π/8) * Real.cos (π*s)
def zScale (s : ℝ) : ℝ := Real.sin (π/8) * Real.sin (π*s)

def xOfZ (s z : ℝ) : ℝ := xMid s + zScale s * z
def zOfX (s x : ℝ) : ℝ := (x - xMid s) / zScale s

def A (s : ℝ) : ℝ := zOfX s (-1)
def R (s : ℝ) : ℝ := zOfX s 1

def target (s z : ℝ) : ℝ := (q (Real.arccos (xOfZ s z)))⁻¹

/-- Chebyshev expansion evaluation of cosine-polynomial coefficients. -/
def chebPoly {n : ℕ} (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), c k * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval x

def Qfun (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) (z : ℝ) : ℝ :=
  chebPoly c (xOfZ s z)

lemma zScale_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) : 0 < zScale s := by
  have h1 : 0 < Real.sin (π/8) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · nlinarith [Real.pi_pos]
  have h2 : 0 < Real.sin (π*s) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · nlinarith [Real.pi_pos]
  exact mul_pos h1 h2

lemma zScale_ne_zero {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) : zScale s ≠ 0 :=
  (zScale_pos hs0 hs).ne'

lemma xOfZ_zOfX {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) (x : ℝ) :
    xOfZ s (zOfX s x) = x := by
  unfold xOfZ zOfX
  rw [mul_div_cancel₀ _ (zScale_ne_zero hs0 hs)]
  ring

lemma zOfX_xOfZ {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) (z : ℝ) :
    zOfX s (xOfZ s z) = z := by
  unfold xOfZ zOfX
  rw [add_sub_cancel_left]
  field_simp [zScale_ne_zero hs0 hs]

lemma cos_mid_sub (s : ℝ) : xMid s + zScale s = Real.cos (π/8 - π*s) := by
  unfold xMid zScale
  rw [Real.cos_sub]

lemma cos_mid_add (s : ℝ) : xMid s - zScale s = Real.cos (π/8 + π*s) := by
  unfold xMid zScale
  rw [Real.cos_add]

lemma band_endpoints_mem {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    0 < π/8 - π*s ∧ π/8 - π*s < π ∧ 0 < π/8 + π*s ∧ π/8 + π*s < π := by
  have hp := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma band_bounds (s : ℝ) :
    (1/8 - s) * π = π/8 - π*s ∧ (1/8 + s) * π = π/8 + π*s := by
  constructor <;> ring

lemma cos_band_bounds {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) (w : ℝ)
    (hw : w ∈ band s) :
    xMid s - zScale s ≤ Real.cos w ∧ Real.cos w ≤ xMid s + zScale s := by
  unfold band at hw
  obtain ⟨hlo, hhi⟩ := hw
  obtain ⟨hlo', hhi'⟩ := band_bounds s
  rw [hlo'] at hlo
  rw [hhi'] at hhi
  obtain ⟨ha0, ha1, hb0, hb1⟩ := band_endpoints_mem hs0 hs
  have hw0 : 0 ≤ w := by linarith
  have hwp : w ≤ π := by linarith
  have h1 : Real.cos (π/8 + π*s) ≤ Real.cos w := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (x := w) (y := π/8 + π*s)
    · linarith
    · linarith
    · linarith
  have h2 : Real.cos w ≤ Real.cos (π/8 - π*s) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (x := π/8 - π*s) (y := w)
    · linarith
    · linarith
    · linarith
  rw [cos_mid_add, cos_mid_sub]
  exact ⟨h1, h2⟩

lemma zOfX_cos_mem {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {w : ℝ}
    (hw : w ∈ band s) : zOfX s (Real.cos w) ∈ Set.Icc (-1) 1 := by
  have h := cos_band_bounds hs0 hs w hw
  have hz := zScale_pos hs0 hs
  unfold zOfX
  constructor
  · rw [le_div_iff₀ hz]
    nlinarith [h.1]
  · rw [div_le_iff₀ hz]
    nlinarith [h.2]

lemma xOfZ_mem_range {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (-1) 1) : xOfZ s z ∈ Set.Icc (xMid s - zScale s) (xMid s + zScale s) := by
  have hsc := zScale_pos hs0 hs
  obtain ⟨hz1, hz2⟩ := hz
  unfold xOfZ
  constructor <;> nlinarith

lemma arccos_xOfZ_mem_band {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (-1) 1) : Real.arccos (xOfZ s z) ∈ band s := by
  have hmid := xOfZ_mem_range hs0 hs hz
  rw [cos_mid_add, cos_mid_sub] at hmid
  obtain ⟨ha0, ha1, hb0, hb1⟩ := band_endpoints_mem hs0 hs
  have hx1 : -1 ≤ xOfZ s z := by
    -- endpoints lie in (-1,1)
    have hca : -1 < Real.cos (π/8 + π*s) := by
      have hlt : Real.cos π < Real.cos (π/8 + π*s) := by
        apply Real.cos_lt_cos_of_nonneg_of_le_pi
        · exact hb0.le
        · exact le_rfl
        · exact hb1
      simpa using hlt
    linarith [hmid.1]
  have hx2 : xOfZ s z ≤ 1 := by
    have hcb : Real.cos (π/8 - π*s) < 1 := by
      have h0 : 0 < π/8 - π*s := ha0
      have hlt : Real.cos (π/8 - π*s) < Real.cos 0 := by
        apply Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := π/8 - π*s)
        · exact le_rfl
        · exact ha1.le
        · exact ha0
      simpa using hlt
    linarith [hmid.2]
  have hwmem : Real.arccos (xOfZ s z) ∈ Set.Icc (0:ℝ) π :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosw : Real.cos (Real.arccos (xOfZ s z)) = xOfZ s z :=
    Real.cos_arccos hx1 hx2
  unfold band
  obtain ⟨hbb1, hbb2⟩ := band_bounds s
  rw [hbb1, hbb2]
  constructor
  · by_contra hlt
    have hlt' : Real.arccos (xOfZ s z) < π/8 - π*s := lt_of_not_ge hlt
    have hcoslt : Real.cos (π/8 - π*s) < Real.cos (Real.arccos (xOfZ s z)) := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi
      · exact hwmem.1
      · exact ha1.le
      · exact hlt'
    rw [hcosw] at hcoslt
    linarith [hmid.2]
  · by_contra hlt
    have hlt' : π/8 + π*s < Real.arccos (xOfZ s z) := lt_of_not_ge hlt
    have hcoslt : Real.cos (Real.arccos (xOfZ s z)) < Real.cos (π/8 + π*s) := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi
      · exact hb0.le
      · exact hwmem.2
      · exact hlt'
    rw [hcosw] at hcoslt
    linarith [hmid.1]

lemma arccos_xOfZ_cos {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {w : ℝ}
    (hw : w ∈ band s) : Real.arccos (xOfZ s (zOfX s (Real.cos w))) = w := by
  rw [xOfZ_zOfX hs0 hs]
  unfold band at hw
  obtain ⟨hlo, hhi⟩ := hw
  obtain ⟨hlo', hhi'⟩ := band_bounds s
  rw [hlo'] at hlo
  rw [hhi'] at hhi
  obtain ⟨ha0, ha1, hb0, hb1⟩ := band_endpoints_mem hs0 hs
  have hw0 : 0 ≤ w := by linarith
  have hwp : w ≤ π := by linarith
  exact Real.arccos_cos hw0 hwp


/-! ### Local copies of the inlined RT5L4 abbreviations -/

def polyE {n : ℕ} (c : Fin (n + 1) → ℝ) (w : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), c k * Real.cos ((k.val : ℝ) * w)

def epsBE (B : ℕ) : ℝ := 1 / ((2 ^ B - 1 : ℕ) : ℝ)

def approxE (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ :=
  Real.sqrt ((∫ w in band s, (1 - q w * polyE c w) ^ 2) / π)

def quantE (s : ℝ) (B : ℕ) {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ :=
  epsBE B * gainNorm s * (∑ k : Fin (n + 1), |c k|)

lemma polyE_eq_cosPoly {n : ℕ} (c : Fin (n + 1) → ℝ) (w : ℝ) :
    polyE c w = cosPoly (n + 1) c w := rfl

lemma polyE_eq_chebPoly {n : ℕ} (c : Fin (n + 1) → ℝ) (w : ℝ) :
    polyE c w = chebPoly c (Real.cos w) := by
  unfold polyE chebPoly
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.Chebyshev.T_real_cos]
  norm_num

lemma Qfun_eq_polyE (s : ℝ) (hs0 : 0 < s) (hs : s < 1/8) (w : ℝ) {n : ℕ}
    (c : Fin (n + 1) → ℝ) :
    Qfun s c (zOfX s (Real.cos w)) = polyE c w := by
  unfold Qfun
  rw [xOfZ_zOfX hs0 hs, polyE_eq_chebPoly]

lemma zOfX_mem_AR {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {x : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) : zOfX s x ∈ Set.Icc (A s) (R s) := by
  have hz := zScale_pos hs0 hs
  obtain ⟨hx1, hx2⟩ := hx
  unfold A R zOfX
  constructor
  · rw [div_le_div_iff_of_pos_right hz]
    linarith
  · rw [div_le_div_iff_of_pos_right hz]
    linarith

lemma polyE_eq_Qfun {s : ℝ} (_hs0 : 0 < s) (_hs : s < 1/8) {z : ℝ}
    (hz : xOfZ s z ∈ Set.Icc (-1) 1) {n : ℕ} (c : Fin (n + 1) → ℝ) :
    polyE c (Real.arccos (xOfZ s z)) = Qfun s c z := by
  rw [polyE_eq_chebPoly]
  unfold Qfun
  congr 1
  exact Real.cos_arccos hz.1 hz.2

lemma bounded_of_Q_bound {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) {M : ℝ}
    (hQ : ∀ z ∈ Set.Icc (A s) (R s), |Qfun s c z| ≤ M) :
    ∀ w ∈ Set.Icc (0:ℝ) π, |polyE c w| ≤ M := by
  intro w hw
  have hz : zOfX s (Real.cos w) ∈ Set.Icc (A s) (R s) :=
    zOfX_mem_AR hs0 hs ⟨Real.neg_one_le_cos w, Real.cos_le_one w⟩
  have h := hQ _ hz
  rw [Qfun_eq_polyE s hs0 hs w c] at h
  exact h

lemma xOfZ_mem_neg_one_one {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (A s) (R s)) : xOfZ s z ∈ Set.Icc (-1) 1 := by
  have hsc := zScale_pos hs0 hs
  have hA : xOfZ s (A s) = -1 := by
    unfold A
    exact xOfZ_zOfX hs0 hs (-1)
  have hR : xOfZ s (R s) = 1 := by
    unfold R
    exact xOfZ_zOfX hs0 hs 1
  obtain ⟨hz1, hz2⟩ := hz
  constructor
  · rw [← hA]
    unfold xOfZ
    nlinarith
  · rw [← hR]
    unfold xOfZ
    nlinarith

lemma Qfun_bound_of_poly_bound {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) {M : ℝ}
    (hpoly : ∀ w ∈ Set.Icc (0:ℝ) π, |polyE c w| ≤ M) :
    ∀ z ∈ Set.Icc (A s) (R s), |Qfun s c z| ≤ M := by
  intro z hz
  have hx := xOfZ_mem_neg_one_one hs0 hs hz
  have hw : Real.arccos (xOfZ s z) ∈ Set.Icc (0:ℝ) π :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have h := hpoly _ hw
  rw [polyE_eq_Qfun (s := s) hs0 hs (z := z) (by exact hx) c] at h
  exact h

lemma abs_polyE_le_sum_abs {n : ℕ} (c : Fin (n + 1) → ℝ) (w : ℝ) :
    |polyE c w| ≤ ∑ k : Fin (n + 1), |c k| := by
  unfold polyE
  calc
    |∑ k : Fin (n + 1), c k * Real.cos ((k.val : ℝ) * w)|
        ≤ ∑ k : Fin (n + 1), |c k * Real.cos ((k.val : ℝ) * w)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (n + 1), |c k| * |Real.cos ((k.val : ℝ) * w)| := by
          apply Finset.sum_congr rfl; intro k _; rw [abs_mul]
    _ ≤ ∑ k : Fin (n + 1), |c k| * 1 := by
          apply Finset.sum_le_sum; intro k _
          exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = ∑ k : Fin (n + 1), |c k| := by simp

lemma abs_Qfun_le_sum_abs {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) {z : ℝ} (hz : z ∈ Set.Icc (A s) (R s)) :
    |Qfun s c z| ≤ ∑ k : Fin (n + 1), |c k| := by
  have hx := xOfZ_mem_neg_one_one hs0 hs hz
  have hw : Real.arccos (xOfZ s z) ∈ Set.Icc (0:ℝ) π :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have h := abs_polyE_le_sum_abs c (Real.arccos (xOfZ s z))
  rwa [polyE_eq_Qfun hs0 hs hx c] at h

lemma sum_abs_coeff_le_of_Icc_bound {n : ℕ} (c : Fin (n + 1) → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ w ∈ Set.Icc (0:ℝ) π, |polyE c w| ≤ M) :
    (∑ k : Fin (n + 1), |c k|) ≤ 2 * (n + 1 : ℝ) * M := by
  have h := CD005Discrete.sum_abs_coeff_le_two_mul_of_Icc (N := n + 1) (Nat.succ_pos n) c hM
    (by simpa only [polyE_eq_cosPoly] using hbound)
  simpa only [Nat.cast_add, Nat.cast_one] using h

lemma sum_abs_coeff_le_of_Q_bound {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ z ∈ Set.Icc (A s) (R s), |Qfun s c z| ≤ M) :
    (∑ k : Fin (n + 1), |c k|) ≤ 2 * (n + 1 : ℝ) * M :=
  sum_abs_coeff_le_of_Icc_bound c hM (bounded_of_Q_bound hs0 hs c hQ)

lemma quantE_le_of_Q_bound {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n B : ℕ}
    (c : Fin (n + 1) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ z ∈ Set.Icc (A s) (R s), |Qfun s c z| ≤ M)
    (hlam : 0 ≤ epsBE B * gainNorm s) :
    quantE s B c ≤ epsBE B * gainNorm s * (2 * (n + 1 : ℝ) * M) := by
  unfold quantE
  exact mul_le_mul_of_nonneg_left (sum_abs_coeff_le_of_Q_bound hs0 hs c hM hQ) hlam

lemma lower_from_point_Q {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n B : ℕ}
    (c : Fin (n + 1) → ℝ) {z : ℝ} (hz : z ∈ Set.Icc (A s) (R s))
    (hlam : 0 ≤ epsBE B * gainNorm s) :
    epsBE B * gainNorm s * |Qfun s c z| ≤ quantE s B c := by
  unfold quantE
  exact mul_le_mul_of_nonneg_left (abs_Qfun_le_sum_abs hs0 hs c hz) hlam

lemma band_pos {s : ℝ} (_hs0 : 0 < s) (hs : s < 1/8) {w : ℝ} (hw : w ∈ band s) :
    0 < w := by
  unfold band at hw
  obtain ⟨hlo, hhi⟩ := hw
  obtain ⟨h1, h2⟩ := band_bounds s
  rw [h1] at hlo
  have hp := Real.pi_pos
  nlinarith

lemma band_lt_pi {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {w : ℝ} (hw : w ∈ band s) :
    w < π := by
  unfold band at hw
  obtain ⟨hlo, hhi⟩ := hw
  obtain ⟨h1, h2⟩ := band_bounds s
  rw [h2] at hhi
  have hp := Real.pi_pos
  nlinarith

lemma sin_pos_of_mem_band {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {w : ℝ}
    (hw : w ∈ band s) : 0 < Real.sin w :=
  Real.sin_pos_of_pos_of_lt_pi (band_pos hs0 hs hw) (band_lt_pi hs0 hs hw)

lemma q_pos {w : ℝ} (hw : 0 < w) : 0 < q w := by
  unfold q
  have ht : 0 < w / 32 := by positivity
  have hsin : Real.sin (w / 32) < w / 32 := Real.sin_lt ht
  have hdiv : Real.sin (w / 32) / (w / 32) < 1 := (div_lt_one ht).2 hsin
  linarith

lemma q_pos_of_mem_band {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {w : ℝ}
    (hw : w ∈ band s) : 0 < q w :=
  q_pos (band_pos hs0 hs hw)

lemma q_continuousOn_band {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    ContinuousOn q (band s) := by
  unfold q
  have hsin : Continuous (fun w : ℝ => Real.sin (w / 32)) := by fun_prop
  have hden : ContinuousOn (fun w : ℝ => w / 32) (band s) := by fun_prop
  have hdiv : ContinuousOn (fun w : ℝ => Real.sin (w / 32) / (w / 32)) (band s) := by
    apply ContinuousOn.div hsin.continuousOn hden
    intro w hw
    have := band_pos hs0 hs hw
    positivity
  exact continuousOn_const.sub hdiv

lemma xOfZ_mem_Ioo {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (-1) 1) : xOfZ s z ∈ Set.Ioo (-1) 1 := by
  have hmid := xOfZ_mem_range hs0 hs hz
  rw [cos_mid_add, cos_mid_sub] at hmid
  obtain ⟨ha0, ha1, hb0, hb1⟩ := band_endpoints_mem hs0 hs
  have hca : -1 < Real.cos (π/8 + π*s) := by
    have hlt : Real.cos π < Real.cos (π/8 + π*s) := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi
      · exact hb0.le
      · exact le_rfl
      · exact hb1
    simpa using hlt
  have hcb : Real.cos (π/8 - π*s) < 1 := by
    have hlt : Real.cos (π/8 - π*s) < Real.cos 0 := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := π/8 - π*s)
      · exact le_rfl
      · exact ha1.le
      · exact ha0
    simpa using hlt
  exact ⟨hca.trans_le hmid.1, hmid.2.trans_lt hcb⟩

lemma one_minus_xOfZ_sq_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (-1) 1) : 0 < 1 - (xOfZ s z) ^ 2 := by
  have h := xOfZ_mem_Ioo hs0 hs hz
  nlinarith [h.1, h.2]

def weight (s z : ℝ) : ℝ := zScale s / (π * Real.sqrt (1 - (xOfZ s z) ^ 2))

def weightedQ (s z : ℝ) : ℝ :=
  (q (Real.arccos (xOfZ s z))) ^ 2 * weight s z

lemma weight_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (-1) 1) : 0 < weight s z := by
  unfold weight
  have hsc := zScale_pos hs0 hs
  have hsq := one_minus_xOfZ_sq_pos hs0 hs hz
  positivity

lemma weightedQ_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (-1) 1) : 0 < weightedQ s z := by
  unfold weightedQ
  have hq : 0 < q (Real.arccos (xOfZ s z)) :=
    q_pos_of_mem_band hs0 hs (arccos_xOfZ_mem_band hs0 hs hz)
  exact mul_pos (sq_pos_of_pos hq) (weight_pos hs0 hs hz)

lemma continuous_xOfZ (s : ℝ) : Continuous (fun z => xOfZ s z) := by
  unfold xOfZ
  exact continuous_const.add (continuous_const.mul continuous_id)

lemma continuousOn_q_arccos_xOfZ {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    ContinuousOn (fun z => q (Real.arccos (xOfZ s z))) (Set.Icc (-1) 1) := by
  have hx : Continuous (fun z => Real.arccos (xOfZ s z)) :=
    Real.continuous_arccos.comp (continuous_xOfZ s)
  exact (q_continuousOn_band hs0 hs).comp hx.continuousOn
    (by intro z hz; exact arccos_xOfZ_mem_band hs0 hs hz)

lemma continuous_weightedQ {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    ContinuousOn (fun z => weightedQ s z) (Set.Icc (-1) 1) := by
  have hq := continuousOn_q_arccos_xOfZ hs0 hs
  have hq2 : ContinuousOn (fun z => (q (Real.arccos (xOfZ s z))) ^ 2) (Set.Icc (-1) 1) := by
    have hEq : (fun z => (q (Real.arccos (xOfZ s z))) ^ 2) =
        fun z => q (Real.arccos (xOfZ s z)) * q (Real.arccos (xOfZ s z)) := by
      funext z; ring
    rw [hEq]
    exact hq.mul hq
  have hw : ContinuousOn (fun z => weight s z) (Set.Icc (-1) 1) := by
    unfold weight
    have hx : ContinuousOn (fun z => xOfZ s z) (Set.Icc (-1) 1) :=
      (continuous_xOfZ s).continuousOn
    have hsq : ContinuousOn (fun z => 1 - (xOfZ s z) ^ 2) (Set.Icc (-1) 1) := by
      have hEq : (fun z => 1 - (xOfZ s z) ^ 2) =
          fun z => 1 - xOfZ s z * xOfZ s z := by funext z; ring
      rw [hEq]
      exact continuousOn_const.sub (hx.mul hx)
    have hroot : ContinuousOn (fun z => Real.sqrt (1 - (xOfZ s z) ^ 2)) (Set.Icc (-1) 1) :=
      hsq.sqrt
    have hden : ContinuousOn (fun z => π * Real.sqrt (1 - (xOfZ s z) ^ 2)) (Set.Icc (-1) 1) :=
      continuousOn_const.mul hroot
    apply ContinuousOn.div continuousOn_const hden
    intro z hz
    have hpos := one_minus_xOfZ_sq_pos hs0 hs hz
    positivity
  exact hq2.mul hw

lemma xOfZ_one (s : ℝ) : xOfZ s 1 = Real.cos (π/8 - π*s) := by
  rw [← cos_mid_sub]
  unfold xOfZ
  ring

lemma xOfZ_neg_one (s : ℝ) : xOfZ s (-1) = Real.cos (π/8 + π*s) := by
  rw [← cos_mid_add]
  unfold xOfZ
  ring

lemma arccos_xOfZ_one {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    Real.arccos (xOfZ s 1) = π/8 - π*s := by
  obtain ⟨ha0, ha1, hb0, hb1⟩ := band_endpoints_mem hs0 hs
  rw [xOfZ_one, Real.arccos_cos ha0.le ha1.le]

lemma arccos_xOfZ_neg_one {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    Real.arccos (xOfZ s (-1)) = π/8 + π*s := by
  obtain ⟨ha0, ha1, hb0, hb1⟩ := band_endpoints_mem hs0 hs
  rw [xOfZ_neg_one, Real.arccos_cos hb0.le hb1.le]

lemma hasDerivAt_arccos_xOfZ {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (-1:ℝ) 1) :
    HasDerivAt (fun x : ℝ => Real.arccos (xOfZ s x))
      (-(zScale s / Real.sqrt (1 - (xOfZ s z) ^ 2))) z := by
  have hx := xOfZ_mem_Ioo hs0 hs hz
  have hlin : HasDerivAt (fun x : ℝ => xOfZ s x) (zScale s) z := by
    unfold xOfZ
    simpa using ((hasDerivAt_id z).const_mul (zScale s)).const_add (xMid s)
  have harc := Real.hasDerivAt_arccos (ne_of_gt hx.1) (ne_of_lt hx.2)
  have hcomp := harc.comp z hlin
  have hEq : (-(1 / Real.sqrt (1 - (xOfZ s z) ^ 2))) * zScale s =
      -(zScale s / Real.sqrt (1 - (xOfZ s z) ^ 2)) := by ring
  rw [hEq] at hcomp
  have hcomp' : HasDerivAt (fun x : ℝ => Real.arccos (xOfZ s x))
      (-(zScale s / Real.sqrt (1 - (xOfZ s z) ^ 2))) z := hcomp
  exact hcomp'

lemma continuousOn_deriv_arccos_xOfZ {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    ContinuousOn (fun z : ℝ => -(zScale s / Real.sqrt (1 - (xOfZ s z) ^ 2)))
      (Set.Icc (-1:ℝ) 1) := by
  have hx : ContinuousOn (fun z => xOfZ s z) (Set.Icc (-1:ℝ) 1) :=
    (continuous_xOfZ s).continuousOn
  have hsq : ContinuousOn (fun z => 1 - (xOfZ s z) ^ 2) (Set.Icc (-1:ℝ) 1) := by
    have hEq : (fun z => 1 - (xOfZ s z) ^ 2) =
        fun z => 1 - xOfZ s z * xOfZ s z := by funext z; ring
    rw [hEq]
    exact continuousOn_const.sub (hx.mul hx)
  have hroot : ContinuousOn (fun z => Real.sqrt (1 - (xOfZ s z) ^ 2))
      (Set.Icc (-1:ℝ) 1) := hsq.sqrt
  have hquot : ContinuousOn (fun z => zScale s / Real.sqrt (1 - (xOfZ s z) ^ 2))
      (Set.Icc (-1:ℝ) 1) := by
    apply ContinuousOn.div continuousOn_const hroot
    intro z hz
    have hpos := one_minus_xOfZ_sq_pos hs0 hs hz
    exact (Real.sqrt_pos.2 hpos).ne'
  exact hquot.neg

lemma integral_band_eq {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8)
    {F : ℝ → ℝ} (hF : ContinuousOn F (band s)) :
    (∫ w in band s, F w) =
      ∫ z in (-1:ℝ)..1,
        F (Real.arccos (xOfZ s z)) * (zScale s / Real.sqrt (1 - (xOfZ s z) ^ 2)) := by
  let a : ℝ := π/8 - π*s
  let b : ℝ := π/8 + π*s
  have hab : a ≤ b := by dsimp [a, b]; nlinarith [Real.pi_pos]
  have hband : band s = Set.Icc a b := by
    unfold band
    obtain ⟨hb1, hb2⟩ := band_bounds s
    rw [hb1, hb2]
  have hset : (∫ w in band s, F w) = ∫ w in a..b, F w := by
    rw [hband]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hab).symm
  rw [hset]
  let f : ℝ → ℝ := fun z => Real.arccos (xOfZ s z)
  let f' : ℝ → ℝ := fun z => -(zScale s / Real.sqrt (1 - (xOfZ s z) ^ 2))
  have hderivU : ∀ z ∈ Set.uIcc (-1:ℝ) 1, HasDerivAt f (f' z) z := by
    intro z hz
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
    exact hasDerivAt_arccos_xOfZ hs0 hs hz
  have hf'cont : ContinuousOn f' (Set.uIcc (-1:ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact continuousOn_deriv_arccos_xOfZ hs0 hs
  have hgcont : ContinuousOn F (f '' Set.uIcc (-1:ℝ) 1) := by
    apply hF.mono
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
    have hz' : z ∈ Set.Icc (-1:ℝ) 1 := hz
    simpa [f] using arccos_xOfZ_mem_band hs0 hs hz'
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := (-1:ℝ)) (b := 1) (f := f) (f' := f') (g := F) hderivU hf'cont hgcont
  have hfneg : f (-1) = b := by
    dsimp [f, b]
    exact arccos_xOfZ_neg_one hs0 hs
  have hfone : f 1 = a := by
    dsimp [f, a]
    exact arccos_xOfZ_one hs0 hs
  rw [hfneg, hfone] at hsub
  have hcongr : (∫ z in (-1:ℝ)..1, (F ∘ f) z * f' z) =
      -∫ z in (-1:ℝ)..1, F (f z) * (zScale s / Real.sqrt (1 - (xOfZ s z) ^ 2)) := by
    have hEqOn : Set.EqOn (fun z => (F ∘ f) z * f' z)
        (fun z => -(F (f z) * (zScale s / Real.sqrt (1 - (xOfZ s z) ^ 2))))
        (Set.uIcc (-1:ℝ) 1) := by
      intro z _
      simp only [Function.comp_apply, f', f]
      ring
    rw [intervalIntegral.integral_congr hEqOn, intervalIntegral.integral_neg]
  rw [hcongr] at hsub
  have hsymm : (∫ u in b..a, F u) = -∫ u in a..b, F u := intervalIntegral.integral_symm a b
  rw [hsymm] at hsub
  linarith [hsub]

lemma continuous_polyE {n : ℕ} (c : Fin (n + 1) → ℝ) :
    Continuous (fun w : ℝ => polyE c w) := by
  unfold polyE
  exact continuous_finsetSum Finset.univ (fun k _ => by
    apply Continuous.mul continuous_const
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id))

lemma continuous_approxIntegrand {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) :
    ContinuousOn (fun w : ℝ => (1 - q w * polyE c w) ^ 2) (band s) := by
  have h1 : ContinuousOn (fun w : ℝ => 1 - q w * polyE c w) (band s) :=
    continuousOn_const.sub ((q_continuousOn_band hs0 hs).mul (continuous_polyE c).continuousOn)
  have hEq : (fun w : ℝ => (1 - q w * polyE c w) ^ 2) =
      fun w => (1 - q w * polyE c w) * (1 - q w * polyE c w) := by
    funext w; ring
  rw [hEq]
  exact h1.mul h1

lemma approxE_sq_eq {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) :
    approxE s c ^ 2 =
      ∫ z in (-1:ℝ)..1, (target s z - Qfun s c z) ^ 2 * weightedQ s z := by
  unfold approxE
  have hnonneg : 0 ≤ (∫ w in band s, (1 - q w * polyE c w) ^ 2) / π := by
    apply div_nonneg
    · exact integral_nonneg (fun w => sq_nonneg _)
    · exact Real.pi_pos.le
  rw [Real.sq_sqrt hnonneg]
  have hF := continuous_approxIntegrand hs0 hs c
  have hint := integral_band_eq hs0 hs hF
  rw [hint]
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
  dsimp only
  have hxIoo := xOfZ_mem_Ioo hs0 hs hz
  have hx : xOfZ s z ∈ Set.Icc (-1:ℝ) 1 := ⟨hxIoo.1.le, hxIoo.2.le⟩
  have hw : Real.arccos (xOfZ s z) ∈ band s := arccos_xOfZ_mem_band hs0 hs hz
  have hq : q (Real.arccos (xOfZ s z)) ≠ 0 :=
    (q_pos_of_mem_band hs0 hs hw).ne'
  have hpoly : polyE c (Real.arccos (xOfZ s z)) = Qfun s c z :=
    polyE_eq_Qfun hs0 hs hx c
  have htarget : target s z = (q (Real.arccos (xOfZ s z)))⁻¹ := rfl
  unfold weightedQ weight
  rw [hpoly, htarget]
  field_simp [hq]

lemma continuousOn_target {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    ContinuousOn (fun z => target s z) (Set.Icc (-1) 1) := by
  have hq := continuousOn_q_arccos_xOfZ hs0 hs
  have hinv : ContinuousOn (fun z => (q (Real.arccos (xOfZ s z)))⁻¹) (Set.Icc (-1) 1) := by
    apply ContinuousOn.inv₀ hq
    intro z hz
    exact (q_pos_of_mem_band hs0 hs (arccos_xOfZ_mem_band hs0 hs hz)).ne'
  simpa [target] using hinv

lemma continuousOn_Qfun {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) :
    ContinuousOn (fun z => Qfun s c z) (Set.Icc (-1) 1) := by
  have hcomp : Continuous (fun z => Real.arccos (xOfZ s z)) :=
    Real.continuous_arccos.comp (continuous_xOfZ s)
  have hpoly : Continuous (fun z => polyE c (Real.arccos (xOfZ s z))) :=
    (continuous_polyE c).comp hcomp
  apply hpoly.continuousOn.congr
  intro z hz
  have hxIoo := xOfZ_mem_Ioo hs0 hs hz
  have hx : xOfZ s z ∈ Set.Icc (-1:ℝ) 1 := ⟨hxIoo.1.le, hxIoo.2.le⟩
  exact (polyE_eq_Qfun hs0 hs hx c).symm

def l2err (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ :=
  Real.sqrt (∫ z in (-1:ℝ)..1, (target s z - Qfun s c z) ^ 2)

lemma l2err_nonneg (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) : 0 ≤ l2err s c :=
  Real.sqrt_nonneg _

lemma l2err_sq {s : ℝ} {n : ℕ} (c : Fin (n + 1) → ℝ) :
    l2err s c ^ 2 = ∫ z in (-1:ℝ)..1, (target s z - Qfun s c z) ^ 2 := by
  unfold l2err
  apply Real.sq_sqrt
  exact intervalIntegral.integral_nonneg (a := (-1:ℝ)) (b := 1) (by norm_num)
    (fun z _ => sq_nonneg _)

lemma weightedQ_bounds {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ z ∈ Set.Icc (-1:ℝ) 1, m ≤ weightedQ s z ∧ weightedQ s z ≤ M := by
  have hcont := continuous_weightedQ hs0 hs
  have hne : (Set.Icc (-1:ℝ) 1).Nonempty := ⟨-1, by simp⟩
  obtain ⟨zmin, hzmin, hmin⟩ :=
    (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_isMinOn hne hcont
  obtain ⟨zmax, hzmax, hmax⟩ :=
    (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_isMaxOn hne hcont
  refine ⟨weightedQ s zmin, weightedQ s zmax,
    weightedQ_pos hs0 hs hzmin, weightedQ_pos hs0 hs hzmax, ?_⟩
  intro z hz
  exact ⟨hmin hz, hmax hz⟩

lemma intervalIntegrable_sq_diff {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) :
    IntervalIntegrable (fun z : ℝ => (target s z - Qfun s c z) ^ 2) volume (-1) 1 := by
  have hcont : ContinuousOn (fun z : ℝ => (target s z - Qfun s c z) ^ 2)
      (Set.Icc (-1:ℝ) 1) := by
    have hdiff := (continuousOn_target hs0 hs).sub (continuousOn_Qfun hs0 hs c)
    have hEq : (fun z : ℝ => (target s z - Qfun s c z) ^ 2) =
        fun z => (target s z - Qfun s c z) * (target s z - Qfun s c z) := by
      funext z; ring
    rw [hEq]
    exact hdiff.mul hdiff
  have h := hcont.intervalIntegrable (μ := volume) (a := (-1:ℝ)) (b := 1)
  simpa [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using h

lemma intervalIntegrable_sq_diff_weighted {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8)
    {n : ℕ} (c : Fin (n + 1) → ℝ) :
    IntervalIntegrable (fun z : ℝ => (target s z - Qfun s c z) ^ 2 * weightedQ s z)
      volume (-1) 1 := by
  have hdiff : ContinuousOn (fun z : ℝ => (target s z - Qfun s c z) ^ 2)
      (Set.Icc (-1:ℝ) 1) := by
    have hd := (continuousOn_target hs0 hs).sub (continuousOn_Qfun hs0 hs c)
    have hEq : (fun z : ℝ => (target s z - Qfun s c z) ^ 2) =
        fun z => (target s z - Qfun s c z) * (target s z - Qfun s c z) := by
      funext z; ring
    rw [hEq]
    exact hd.mul hd
  have hcont : ContinuousOn (fun z : ℝ => (target s z - Qfun s c z) ^ 2 * weightedQ s z)
      (Set.Icc (-1:ℝ) 1) := hdiff.mul (continuous_weightedQ hs0 hs)
  have h := hcont.intervalIntegrable (μ := volume) (a := (-1:ℝ)) (b := 1)
  simpa [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using h

lemma approxE_sq_weighted_bounds {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) {m M : ℝ} (_hm : 0 < m) (_hM : 0 < M)
    (hw : ∀ z ∈ Set.Icc (-1:ℝ) 1, m ≤ weightedQ s z ∧ weightedQ s z ≤ M) :
    m * l2err s c ^ 2 ≤ approxE s c ^ 2 ∧ approxE s c ^ 2 ≤ M * l2err s c ^ 2 := by
  rw [approxE_sq_eq hs0 hs c, l2err_sq c]
  have hbase := intervalIntegrable_sq_diff hs0 hs c
  have hweighted := intervalIntegrable_sq_diff_weighted hs0 hs c
  have hlower_int : (∫ z in (-1:ℝ)..1, m * (target s z - Qfun s c z) ^ 2) ≤
      ∫ z in (-1:ℝ)..1, (target s z - Qfun s c z) ^ 2 * weightedQ s z := by
    apply intervalIntegral.integral_mono_on (a := (-1:ℝ)) (b := 1) (by norm_num)
      (hbase.const_mul m) hweighted
    intro z hz
    have hsq : 0 ≤ (target s z - Qfun s c z) ^ 2 := sq_nonneg _
    have := (hw z hz).1
    nlinarith [mul_le_mul_of_nonneg_left this hsq]
  have hupper_int : (∫ z in (-1:ℝ)..1, (target s z - Qfun s c z) ^ 2 * weightedQ s z) ≤
      ∫ z in (-1:ℝ)..1, M * (target s z - Qfun s c z) ^ 2 := by
    apply intervalIntegral.integral_mono_on (a := (-1:ℝ)) (b := 1) (by norm_num)
      hweighted (hbase.const_mul M)
    intro z hz
    have hsq : 0 ≤ (target s z - Qfun s c z) ^ 2 := sq_nonneg _
    have := (hw z hz).2
    nlinarith [mul_le_mul_of_nonneg_left this hsq]
  have hlower : m * (∫ z in (-1:ℝ)..1, (target s z - Qfun s c z) ^ 2) ≤
      ∫ z in (-1:ℝ)..1, (target s z - Qfun s c z) ^ 2 * weightedQ s z := by
    simpa [intervalIntegral.integral_const_mul] using hlower_int
  have hupper : (∫ z in (-1:ℝ)..1, (target s z - Qfun s c z) ^ 2 * weightedQ s z) ≤
      M * (∫ z in (-1:ℝ)..1, (target s z - Qfun s c z) ^ 2) := by
    simpa [intervalIntegral.integral_const_mul] using hupper_int
  exact ⟨hlower, hupper⟩

lemma approxE_l2err_bounds {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      Real.sqrt m * l2err s c ≤ approxE s c ∧ approxE s c ≤ Real.sqrt M * l2err s c := by
  obtain ⟨m, M, hm, hM, hw⟩ := weightedQ_bounds hs0 hs
  refine ⟨m, M, hm, hM, ?_, ?_⟩
  · have hsq := (approxE_sq_weighted_bounds hs0 hs c hm hM hw).1
    have hsqrt := Real.sqrt_le_sqrt hsq
    have hleft : Real.sqrt (m * l2err s c ^ 2) = Real.sqrt m * l2err s c := by
      rw [Real.sqrt_mul hm.le]
      congr 1
      exact Real.sqrt_sq (l2err_nonneg s c)
    have hright : Real.sqrt (approxE s c ^ 2) = approxE s c :=
      Real.sqrt_sq (by
        unfold approxE
        exact Real.sqrt_nonneg _)
    rwa [hleft, hright] at hsqrt
  · have hsq := (approxE_sq_weighted_bounds hs0 hs c hm hM hw).2
    have hsqrt := Real.sqrt_le_sqrt hsq
    have hleft : Real.sqrt (approxE s c ^ 2) = approxE s c :=
      Real.sqrt_sq (by
        unfold approxE
        exact Real.sqrt_nonneg _)
    have hright : Real.sqrt (M * l2err s c ^ 2) = Real.sqrt M * l2err s c := by
      rw [Real.sqrt_mul hM.le]
      congr 1
      exact Real.sqrt_sq (l2err_nonneg s c)
    rwa [hleft, hright] at hsqrt


lemma xMid_pos_and_lt_one {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    0 < xMid s ∧ xMid s < 1 := by
  have hp := Real.pi_pos
  have hc1pos : 0 < Real.cos (π/8) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith
  have hcs_mem : π * s ∈ Set.Ioo (-(π/2)) (π/2) := by
    constructor <;> nlinarith
  have hc2pos : 0 < Real.cos (π*s) := Real.cos_pos_of_mem_Ioo hcs_mem
  have hc2lt : Real.cos (π*s) < 1 := by
    have hlt : Real.cos (π*s) < Real.cos 0 := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := π*s)
      · exact le_rfl
      · nlinarith
      · positivity
    simpa using hlt
  constructor
  · unfold xMid
    exact mul_pos hc1pos hc2pos
  · unfold xMid
    calc Real.cos (π/8) * Real.cos (π*s) ≤ 1 * Real.cos (π*s) :=
          mul_le_mul_of_nonneg_right (Real.cos_le_one _) hc2pos.le
      _ = Real.cos (π*s) := one_mul _
      _ < 1 := hc2lt

lemma A_neg_R_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    A s < 0 ∧ 0 < R s := by
  obtain ⟨hx0, hx1⟩ := xMid_pos_and_lt_one hs0 hs
  have hsc := zScale_pos hs0 hs
  constructor
  · unfold A zOfX
    rw [div_lt_iff₀ hsc]
    nlinarith
  · unfold R zOfX
    exact div_pos (by linarith) hsc

lemma A_le_R {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) : A s ≤ R s := by
  have h := A_neg_R_pos hs0 hs
  linarith

def zSup (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ :=
  sSup ((fun z : ℝ => |Qfun s c z|) '' Set.Icc (A s) (R s))

lemma continuousOn_Qfun_AR {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) :
    ContinuousOn (fun z => Qfun s c z) (Set.Icc (A s) (R s)) := by
  have hcomp : Continuous (fun z => polyE c (Real.arccos (xOfZ s z))) :=
    (continuous_polyE c).comp (Real.continuous_arccos.comp (continuous_xOfZ s))
  apply hcomp.continuousOn.congr
  intro z hz
  have hx := xOfZ_mem_neg_one_one hs0 hs hz
  exact (polyE_eq_Qfun hs0 hs hx c).symm

lemma zSup_image_nonempty {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) :
    ((fun z : ℝ => |Qfun s c z|) '' Set.Icc (A s) (R s)).Nonempty := by
  have h := A_neg_R_pos hs0 hs
  refine ⟨|Qfun s c 0|, 0, ⟨?_, ?_⟩, rfl⟩
  · linarith [h.1]
  · linarith [h.2]

lemma zSup_bddAbove {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) :
    BddAbove ((fun z : ℝ => |Qfun s c z|) '' Set.Icc (A s) (R s)) := by
  have hQ := continuousOn_Qfun_AR hs0 hs c
  have hcont : ContinuousOn (fun z : ℝ => |Qfun s c z|) (Set.Icc (A s) (R s)) :=
    continuous_abs.comp_continuousOn hQ
  exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove

lemma abs_Q_le_zSup {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) {z : ℝ} (hz : z ∈ Set.Icc (A s) (R s)) :
    |Qfun s c z| ≤ zSup s c :=
  le_csSup (zSup_bddAbove hs0 hs c) ⟨z, hz, rfl⟩

lemma zSup_le_of_bound {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) {M : ℝ}
    (hM : ∀ z ∈ Set.Icc (A s) (R s), |Qfun s c z| ≤ M) :
    zSup s c ≤ M :=
  csSup_le (zSup_image_nonempty hs0 hs c) (by
    rintro y ⟨z, hz, rfl⟩
    exact hM z hz)

lemma zSup_nonneg {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) : 0 ≤ zSup s c := by
  have h := A_neg_R_pos hs0 hs
  exact (abs_nonneg _).trans (abs_Q_le_zSup hs0 hs c (z := 0) ⟨by linarith [h.1], by linarith [h.2]⟩)

lemma epsBE_nonneg (B : ℕ) : 0 ≤ epsBE B := by
  unfold epsBE
  positivity

lemma gainNorm_nonneg (s : ℝ) : 0 ≤ gainNorm s := by
  unfold gainNorm
  positivity

lemma lambda_nonneg (s : ℝ) (B : ℕ) : 0 ≤ epsBE B * gainNorm s :=
  mul_nonneg (epsBE_nonneg B) (gainNorm_nonneg s)

lemma quantE_ge_zSup {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n B : ℕ}
    (c : Fin (n + 1) → ℝ) :
    epsBE B * gainNorm s * zSup s c ≤ quantE s B c := by
  let lam : ℝ := epsBE B * gainNorm s
  have hlam : 0 ≤ lam := lambda_nonneg s B
  by_contra hnot
  have hlt : quantE s B c < lam * zSup s c := lt_of_not_ge hnot
  have hquant_nonneg : 0 ≤ quantE s B c := by
    unfold quantE
    exact mul_nonneg hlam (Finset.sum_nonneg (fun k _ => abs_nonneg _))
  by_cases hlam0 : lam = 0
  · have hzero : lam * zSup s c = 0 := by rw [hlam0, zero_mul]
    linarith
  · have hlampos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    let delta : ℝ := (lam * zSup s c - quantE s B c) / (2 * lam)
    have hdelta : 0 < delta := by
      dsimp [delta]
      apply div_pos (by linarith) (by positivity)
    have hbase : zSup s c - delta < zSup s c := by linarith
    obtain ⟨y, hy, hylt⟩ :=
      exists_lt_of_lt_csSup (zSup_image_nonempty hs0 hs c) hbase
    rcases hy with ⟨z, hz, rfl⟩
    have hpoint : lam * |Qfun s c z| ≤ quantE s B c := by
      dsimp [lam]
      exact lower_from_point_Q hs0 hs c hz hlam
    have hmul := mul_lt_mul_of_pos_left hylt hlampos
    have hval : lam * (zSup s c - delta) = (lam * zSup s c + quantE s B c) / 2 := by
      dsimp [delta]
      field_simp [hlampos.ne']
      ring
    rw [hval] at hmul
    linarith

lemma quantE_le_two_mul_zSup {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n B : ℕ}
    (c : Fin (n + 1) → ℝ) :
    quantE s B c ≤ epsBE B * gainNorm s * (2 * (n + 1 : ℝ) * zSup s c) := by
  unfold quantE
  apply mul_le_mul_of_nonneg_left _ (lambda_nonneg s B)
  exact sum_abs_coeff_le_of_Q_bound hs0 hs c (zSup_nonneg hs0 hs c)
    (fun z hz => abs_Q_le_zSup hs0 hs c hz)

def dualE (s : ℝ) (B : ℕ) {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ :=
  approxE s c + quantE s B c

lemma dualE_z_bounds {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n B : ℕ}
    (c : Fin (n + 1) → ℝ) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hw : ∀ z ∈ Set.Icc (-1:ℝ) 1, m ≤ weightedQ s z ∧ weightedQ s z ≤ M) :
    Real.sqrt m * l2err s c + epsBE B * gainNorm s * zSup s c ≤ dualE s B c ∧
      dualE s B c ≤ Real.sqrt M * l2err s c +
        epsBE B * gainNorm s * (2 * (n + 1 : ℝ) * zSup s c) := by
  have hsq := approxE_sq_weighted_bounds hs0 hs c hm hM hw
  have hlower_approx : Real.sqrt m * l2err s c ≤ approxE s c := by
    have hsqrt := Real.sqrt_le_sqrt hsq.1
    have hleft : Real.sqrt (m * l2err s c ^ 2) = Real.sqrt m * l2err s c := by
      rw [Real.sqrt_mul hm.le]
      congr 1
      exact Real.sqrt_sq (l2err_nonneg s c)
    have hright : Real.sqrt (approxE s c ^ 2) = approxE s c :=
      Real.sqrt_sq (Real.sqrt_nonneg _)
    rwa [hleft, hright] at hsqrt
  have hupper_approx : approxE s c ≤ Real.sqrt M * l2err s c := by
    have hsqrt := Real.sqrt_le_sqrt hsq.2
    have hleft : Real.sqrt (approxE s c ^ 2) = approxE s c :=
      Real.sqrt_sq (Real.sqrt_nonneg _)
    have hright : Real.sqrt (M * l2err s c ^ 2) = Real.sqrt M * l2err s c := by
      rw [Real.sqrt_mul hM.le]
      congr 1
      exact Real.sqrt_sq (l2err_nonneg s c)
    rwa [hleft, hright] at hsqrt
  unfold dualE
  constructor
  · have hq := quantE_ge_zSup (B := B) hs0 hs c
    linarith
  · have hq := quantE_le_two_mul_zSup (B := B) hs0 hs c
    linarith


def sLo : ℝ := 2650 / 100000
def sHi : ℝ := 2651 / 100000

lemma window_bounds : 0 < sLo ∧ sLo < sHi ∧ sHi < 1/8 := by
  norm_num [sLo, sHi]

lemma continuousAt_q {w : ℝ} (hw : 0 < w) : ContinuousAt q w := by
  unfold q
  have hden : w / 32 ≠ 0 := by positivity
  have hnum : ContinuousAt (fun y : ℝ => Real.sin (y / 32)) w := by fun_prop
  have hdiv : ContinuousAt (fun y : ℝ => y / 32) w := by fun_prop
  exact continuousAt_const.sub (hnum.div hdiv hden)

lemma continuous_xOfZ₂ : Continuous (fun p : ℝ × ℝ => xOfZ p.1 p.2) := by
  unfold xOfZ xMid zScale
  fun_prop

lemma continuousOn_weightedQ_joint :
    ContinuousOn (fun p : ℝ × ℝ => weightedQ p.1 p.2)
      (Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1) := by
  intro p hp
  obtain ⟨hslo, hshi⟩ := hp.1
  have hwin := window_bounds
  have hs0 : 0 < p.1 := lt_of_lt_of_le hwin.1 hslo
  have hs : p.1 < 1/8 := lt_of_le_of_lt hshi hwin.2.2
  have hz : p.2 ∈ Set.Icc (-1:ℝ) 1 := hp.2
  have hxIoo := xOfZ_mem_Ioo hs0 hs hz
  have hxcont : ContinuousAt (fun p : ℝ × ℝ => xOfZ p.1 p.2) p :=
    continuous_xOfZ₂.continuousAt
  have hwcont : ContinuousAt (fun p : ℝ × ℝ => Real.arccos (xOfZ p.1 p.2)) p :=
    Real.continuous_arccos.continuousAt.comp hxcont
  have hwpos : 0 < Real.arccos (xOfZ p.1 p.2) := Real.arccos_pos.mpr hxIoo.2
  have hqcont : ContinuousAt (fun p : ℝ × ℝ => q (Real.arccos (xOfZ p.1 p.2))) p :=
    ContinuousAt.comp (g := q)
      (f := fun p : ℝ × ℝ => Real.arccos (xOfZ p.1 p.2))
      (continuousAt_q hwpos) hwcont
  have hq2 : ContinuousAt (fun p : ℝ × ℝ => (q (Real.arccos (xOfZ p.1 p.2))) ^ 2) p := by
    have hEq : (fun p : ℝ × ℝ => (q (Real.arccos (xOfZ p.1 p.2))) ^ 2) =
        fun p => q (Real.arccos (xOfZ p.1 p.2)) * q (Real.arccos (xOfZ p.1 p.2)) := by
      funext x; ring
    rw [hEq]
    exact hqcont.mul hqcont
  have hsqcont : ContinuousAt (fun p : ℝ × ℝ => 1 - (xOfZ p.1 p.2) ^ 2) p := by
    have hx2 : ContinuousAt (fun p : ℝ × ℝ => (xOfZ p.1 p.2) ^ 2) p := by
      have hEq : (fun p : ℝ × ℝ => (xOfZ p.1 p.2) ^ 2) =
          fun p => xOfZ p.1 p.2 * xOfZ p.1 p.2 := by
        funext x; ring
      rw [hEq]
      exact hxcont.mul hxcont
    exact continuousAt_const.sub hx2
  have hroot : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt (1 - (xOfZ p.1 p.2) ^ 2)) p :=
    continuous_sqrt.continuousAt.comp hsqcont
  have hdencont : ContinuousAt (fun p : ℝ × ℝ => π * Real.sqrt (1 - (xOfZ p.1 p.2) ^ 2)) p :=
    continuousAt_const.mul hroot
  have hdenpos : π * Real.sqrt (1 - (xOfZ p.1 p.2) ^ 2) ≠ 0 := by
    have hpos := one_minus_xOfZ_sq_pos hs0 hs hz
    positivity
  have hzScaleCont : ContinuousAt (fun p : ℝ × ℝ => zScale p.1) p := by
    have hcont : Continuous (fun p : ℝ × ℝ => zScale p.1) := by
      unfold zScale
      exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst))
    exact hcont.continuousAt
  have hweightCont : ContinuousAt (fun p : ℝ × ℝ => weight p.1 p.2) p := by
    unfold weight
    exact hzScaleCont.div hdencont hdenpos
  have hprod : ContinuousAt (fun p : ℝ × ℝ => weightedQ p.1 p.2) p := by
    unfold weightedQ
    exact hq2.mul hweightCont
  exact hprod.continuousWithinAt


lemma uniform_weightedQ_bounds :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ s ∈ Set.Icc sLo sHi, ∀ z ∈ Set.Icc (-1:ℝ) 1,
        m ≤ weightedQ s z ∧ weightedQ s z ≤ M := by
  have hwin := window_bounds
  have hK : IsCompact (Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hKne : (Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1).Nonempty := by
    refine ⟨(sLo, 0), ?_, ?_⟩
    · exact ⟨le_rfl, hwin.2.1.le⟩
    · norm_num
  have hcont := continuousOn_weightedQ_joint
  obtain ⟨pmin, hpmin, hmin⟩ := hK.exists_isMinOn hKne hcont
  obtain ⟨pmax, hpmax, hmax⟩ := hK.exists_isMaxOn hKne hcont
  rw [isMinOn_iff] at hmin
  rw [isMaxOn_iff] at hmax
  have hpmin_pos : 0 < weightedQ pmin.1 pmin.2 := by
    have hs0 : 0 < pmin.1 := lt_of_lt_of_le hwin.1 hpmin.1.1
    have hs : pmin.1 < 1/8 := lt_of_le_of_lt hpmin.1.2 hwin.2.2
    exact weightedQ_pos hs0 hs hpmin.2
  have hpmax_pos : 0 < weightedQ pmax.1 pmax.2 := by
    have hs0 : 0 < pmax.1 := lt_of_lt_of_le hwin.1 hpmax.1.1
    have hs : pmax.1 < 1/8 := lt_of_le_of_lt hpmax.1.2 hwin.2.2
    exact weightedQ_pos hs0 hs hpmax.2
  refine ⟨weightedQ pmin.1 pmin.2, weightedQ pmax.1 pmax.2, hpmin_pos, hpmax_pos, ?_⟩
  intro s hs z hz
  have hp : (s, z) ∈ Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1 := ⟨hs, hz⟩
  exact ⟨hmin (s, z) hp, hmax (s, z) hp⟩


lemma dualE_uniform_z_bounds :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ s ∈ Set.Icc sLo sHi, ∀ {n B : ℕ} (c : Fin (n + 1) → ℝ),
        Real.sqrt m * l2err s c + epsBE B * gainNorm s * zSup s c ≤ dualE s B c ∧
        dualE s B c ≤ Real.sqrt M * l2err s c +
          epsBE B * gainNorm s * (2 * (n + 1 : ℝ) * zSup s c) := by
  obtain ⟨m, M, hm, hM, hw⟩ := uniform_weightedQ_bounds
  refine ⟨m, M, hm, hM, ?_⟩
  intro s hs n B c
  have hwin := window_bounds
  have hs0 : 0 < s := lt_of_lt_of_le hwin.1 hs.1
  have hs18 : s < 1/8 := lt_of_le_of_lt hs.2 hwin.2.2
  exact dualE_z_bounds hs0 hs18 c hm hM (hw s hs)

lemma approxE_uniform_l2err_bounds :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ s ∈ Set.Icc sLo sHi, ∀ {n : ℕ} (c : Fin (n + 1) → ℝ),
        Real.sqrt m * l2err s c ≤ approxE s c ∧ approxE s c ≤ Real.sqrt M * l2err s c := by
  obtain ⟨m, M, hm, hM, hw⟩ := uniform_weightedQ_bounds
  refine ⟨m, M, hm, hM, ?_⟩
  intro s hs n c
  have hwin := window_bounds
  have hs0 : 0 < s := lt_of_lt_of_le hwin.1 hs.1
  have hs18 : s < 1/8 := lt_of_le_of_lt hs.2 hwin.2.2
  have hsq := approxE_sq_weighted_bounds hs0 hs18 c hm hM (hw s hs)
  constructor
  · have hsqrt := Real.sqrt_le_sqrt hsq.1
    have hleft : Real.sqrt (m * l2err s c ^ 2) = Real.sqrt m * l2err s c := by
      rw [Real.sqrt_mul hm.le]
      congr 1
      exact Real.sqrt_sq (l2err_nonneg s c)
    have hright : Real.sqrt (approxE s c ^ 2) = approxE s c :=
      Real.sqrt_sq (Real.sqrt_nonneg _)
    rwa [hleft, hright] at hsqrt
  · have hsqrt := Real.sqrt_le_sqrt hsq.2
    have hleft : Real.sqrt (approxE s c ^ 2) = approxE s c :=
      Real.sqrt_sq (Real.sqrt_nonneg _)
    have hright : Real.sqrt (M * l2err s c ^ 2) = Real.sqrt M * l2err s c := by
      rw [Real.sqrt_mul hM.le]
      congr 1
      exact Real.sqrt_sq (l2err_nonneg s c)
    rwa [hleft, hright] at hsqrt


lemma R_gt_one {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) : 1 < R s := by
  have hsc := zScale_pos hs0 hs
  have hmid := cos_mid_sub s
  obtain ⟨ha0, ha1, hb0, hb1⟩ := band_endpoints_mem hs0 hs
  have hlt : Real.cos (π/8 - π*s) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := π/8 - π*s)
      (le_rfl : (0:ℝ) ≤ 0) ha1.le ha0
    simpa using h
  unfold R zOfX
  rw [lt_div_iff₀ hsc]
  nlinarith [hmid, hlt]

lemma R_sub_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (-1:ℝ) 1) : 0 < R s - z := by
  have hR := R_gt_one hs0 hs
  linarith [hz.2]

lemma target_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (-1:ℝ) 1) : 0 < target s z := by
  unfold target
  apply inv_pos.mpr
  exact q_pos_of_mem_band hs0 hs (arccos_xOfZ_mem_band hs0 hs hz)

/-- The analytic numerator of the actual simple-pole representation
`target s z = hnum s z / (R s - z)` on `[-1,1]`. -/
def hnum (s z : ℝ) : ℝ := (R s - z) * target s z

lemma hnum_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (-1:ℝ) 1) : 0 < hnum s z :=
  mul_pos (R_sub_pos hs0 hs hz) (target_pos hs0 hs hz)

lemma target_eq_hnum_div {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (-1:ℝ) 1) : target s z = hnum s z / (R s - z) := by
  unfold hnum
  field_simp [(R_sub_pos hs0 hs hz).ne']

lemma continuousOn_hnum {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    ContinuousOn (fun z => hnum s z) (Set.Icc (-1:ℝ) 1) := by
  have hlin : ContinuousOn (fun z : ℝ => R s - z) (Set.Icc (-1:ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn
  exact hlin.mul (continuousOn_target hs0 hs)

lemma hnum_bounds {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ z ∈ Set.Icc (-1:ℝ) 1, m ≤ hnum s z ∧ hnum s z ≤ M := by
  have hcont := continuousOn_hnum hs0 hs
  have hne : (Set.Icc (-1:ℝ) 1).Nonempty := ⟨-1, by simp⟩
  obtain ⟨zmin, hzmin, hmin⟩ :=
    (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_isMinOn hne hcont
  obtain ⟨zmax, hzmax, hmax⟩ :=
    (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_isMaxOn hne hcont
  rw [isMinOn_iff] at hmin
  rw [isMaxOn_iff] at hmax
  refine ⟨hnum s zmin, hnum s zmax, hnum_pos hs0 hs hzmin, hnum_pos hs0 hs hzmax, ?_⟩
  intro z hz
  exact ⟨hmin z hz, hmax z hz⟩


lemma A_eq_scalarA (s : ℝ) : A s = -(1 + xMid s) / zScale s := by
  unfold A zOfX
  ring

lemma R_eq_scalarR (s : ℝ) : R s = (1 - xMid s) / zScale s := by
  unfold R zOfX
  ring

lemma band_lt {s : ℝ} (hs0 : 0 < s) : (1/8 - s) * π < (1/8 + s) * π := by
  nlinarith [Real.pi_pos, mul_pos hs0 Real.pi_pos]

lemma q_sq_integral_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    0 < ∫ w in band s, q w ^ 2 := by
  have hband : band s = Set.Icc ((1/8 - s) * π) ((1/8 + s) * π) := rfl
  have hcont : ContinuousOn (fun w : ℝ => q w ^ 2) (band s) := by
    have hq := q_continuousOn_band hs0 hs
    have hEq : (fun w : ℝ => q w ^ 2) = fun w => q w * q w := by funext w; ring
    rw [hEq]
    exact hq.mul hq
  rw [hband]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc ((1/8 - s) * π) ((1/8 + s) * π))]
      (fun w : ℝ => q w ^ 2) := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    exact Eventually.of_forall (fun x hx => sq_nonneg (q x))
  have hpos_support : Function.support (fun w : ℝ => q w ^ 2) ∩
      Set.Icc ((1/8 - s) * π) ((1/8 + s) * π) =
      Set.Icc ((1/8 - s) * π) ((1/8 + s) * π) := by
    apply Set.inter_eq_right.mpr
    intro w hw
    exact (pow_pos (q_pos_of_mem_band hs0 hs (by simpa [band] using hw)) 2).ne'
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hcont.integrableOn_Icc).2 ?_
  rw [hpos_support, Real.volume_Icc]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 (band_lt hs0))

lemma gainNorm_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) : 0 < gainNorm s := by
  unfold gainNorm
  exact Real.sqrt_pos.2 (div_pos (q_sq_integral_pos hs0 hs) Real.pi_pos)

lemma gainNorm_le_one {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) : gainNorm s ≤ 1 := by
  unfold gainNorm
  apply Real.sqrt_le_one.2
  rw [div_le_one Real.pi_pos]
  have hband : band s = Set.Icc ((1/8 - s) * π) ((1/8 + s) * π) := rfl
  have hqcont := q_continuousOn_band hs0 hs
  have hq2cont : ContinuousOn (fun w : ℝ => q w ^ 2) (band s) := by
    have hEq : (fun w : ℝ => q w ^ 2) = fun w => q w * q w := by funext w; ring
    rw [hEq]; exact hqcont.mul hqcont
  have hqle_one : ∀ w ∈ band s, q w ^ 2 ≤ 1 := by
    intro w hw
    have hw0 := band_pos hs0 hs hw
    have hwlt := band_lt_pi hs0 hs hw
    have ht0 : 0 < w / 32 := by positivity
    have htpi : w / 32 ≤ π := by nlinarith [Real.pi_pos]
    have hsin0 : 0 ≤ Real.sin (w / 32) := Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htpi
    have hdiv0 : 0 ≤ Real.sin (w / 32) / (w / 32) := div_nonneg hsin0 ht0.le
    have hqle : q w ≤ 1 := by unfold q; linarith
    have hq0 : 0 ≤ q w := (q_pos_of_mem_band hs0 hs hw).le
    nlinarith [sq_nonneg (q w)]
  have hmono : (∫ w in band s, q w ^ 2) ≤ ∫ _w in band s, (1 : ℝ) := by
    rw [hband]
    apply setIntegral_mono_on
    · exact (hq2cont.mono (by rw [hband])).integrableOn_Icc
    · exact continuousOn_const.integrableOn_Icc
    · exact measurableSet_Icc
    · intro w hw
      exact hqle_one w (by simpa [hband] using hw)
  have hvol : (∫ _w in band s, (1 : ℝ)) = 2 * s * π := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    have hlen : volume.real (band s) = 2 * s * π := by
      rw [hband]
      rw [Real.volume_real_Icc_of_le (band_lt hs0).le]
      ring
    exact hlen
  calc (∫ w in band s, q w ^ 2) ≤ 2 * s * π := hmono.trans_eq hvol
    _ ≤ π := by nlinarith [Real.pi_pos, mul_lt_mul_of_pos_right hs Real.pi_pos]


lemma continuousOn_residual {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n : ℕ}
    (c : Fin (n + 1) → ℝ) :
    ContinuousOn (fun w : ℝ => 1 - q w * polyE c w) (band s) :=
  continuousOn_const.sub ((q_continuousOn_band hs0 hs).mul (continuous_polyE c).continuousOn)

lemma memLp_two_of_continuousOn_band {s : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (band s)) :
    MemLp f 2 (volume.restrict (band s)) := by
  have hae : AEStronglyMeasurable f (volume.restrict (band s)) :=
    hf.aestronglyMeasurable measurableSet_Icc
  rw [memLp_two_iff_integrable_sq hae]
  exact hf.pow 2 |>.integrableOn_Icc

lemma abs_integral_mul_le {s : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (band s)) (hg : ContinuousOn g (band s)) :
    |∫ w in band s, f w * g w| ≤
      Real.sqrt (∫ w in band s, (f w) ^ 2) *
        Real.sqrt (∫ w in band s, (g w) ^ 2) := by
  have hfm : MemLp f 2 (volume.restrict (band s)) := memLp_two_of_continuousOn_band hf
  have hgm : MemLp g 2 (volume.restrict (band s)) := memLp_two_of_continuousOn_band hg
  have hcs := integral_mul_norm_le_Lp_mul_Lq
    (μ := volume.restrict (band s)) (f := f) (g := g) (p := 2) (q := 2)
    HolderConjugate.two_two hfm hgm
  norm_num [Real.sqrt_eq_rpow] at hcs
  have habs : |∫ w in band s, f w * g w| ≤ ∫ w in band s, |f w| * |g w| := by
    calc |∫ w in band s, f w * g w| ≤ ∫ w in band s, |f w * g w| :=
          abs_integral_le_integral_abs
      _ = ∫ w in band s, |f w| * |g w| := by
          apply integral_congr_ae
          filter_upwards with w
          rw [abs_mul]
  exact habs.trans (by simpa [Real.sqrt_eq_rpow] using hcs)

lemma dual_lower_bound {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {n B : ℕ}
    (c : Fin (n + 1) → ℝ) (g : ℝ → ℝ)
    (hg_cont : ContinuousOn g (band s))
    (hg_norm : (∫ w in band s, (g w) ^ 2) / π ≤ 1)
    (hg_dual : ∀ k : Fin (n + 1),
      |(∫ w in band s, g w * (q w * Real.cos ((k.val : ℝ) * w))) / π| ≤
        epsBE B * gainNorm s) :
    (∫ w in band s, g w) / π ≤ dualE s B c := by
  let μ : Measure ℝ := volume.restrict (band s)
  let r : ℝ → ℝ := fun w => 1 - q w * polyE c w
  have hr_cont : ContinuousOn r (band s) := continuousOn_residual hs0 hs c
  have hgr_cont : ContinuousOn (fun w => g w * r w) (band s) := hg_cont.mul hr_cont
  have hgq_cont : ContinuousOn (fun w => g w * (q w * polyE c w)) (band s) :=
    hg_cont.mul ((q_continuousOn_band hs0 hs).mul (continuous_polyE c).continuousOn)
  have hAint : Integrable (fun w => g w * r w) μ := hgr_cont.integrableOn_Icc
  have hBint : Integrable (fun w => g w * (q w * polyE c w)) μ :=
    hgq_cont.integrableOn_Icc
  have hEq : (∫ w in band s, g w) =
      (∫ w in band s, g w * r w) + ∫ w in band s, (g w * (q w * polyE c w)) := by
    rw [show (∫ w in band s, g w) = ∫ w, g w ∂μ from rfl]
    rw [show (∫ w in band s, g w * r w) = ∫ w, g w * r w ∂μ from rfl]
    rw [show (∫ w in band s, g w * (q w * polyE c w)) =
      ∫ w, g w * (q w * polyE c w) ∂μ from rfl]
    rw [← integral_add hAint hBint]
    apply integral_congr_ae
    filter_upwards with w
    dsimp [r]
    ring
  -- residual Cauchy-Schwarz bound
  have hres_abs : |∫ w in band s, g w * r w| / π ≤ approxE s c := by
    have hcs := abs_integral_mul_le hg_cont hr_cont
    have hGnonneg : 0 ≤ ∫ w in band s, (g w) ^ 2 := integral_nonneg (fun w => sq_nonneg _)
    have hRnonneg : 0 ≤ ∫ w in band s, (r w) ^ 2 := integral_nonneg (fun w => sq_nonneg _)
    have hpi := Real.pi_pos
    have hG_eq : Real.sqrt (∫ w in band s, (g w) ^ 2) =
        Real.sqrt ((∫ w in band s, (g w) ^ 2) / π) * Real.sqrt π := by
      have h := Real.sqrt_mul (div_nonneg hGnonneg hpi.le) π
      rwa [div_mul_cancel₀ _ hpi.ne'] at h
    have hR_eq : Real.sqrt (∫ w in band s, (r w) ^ 2) =
        Real.sqrt ((∫ w in band s, (r w) ^ 2) / π) * Real.sqrt π := by
      have h := Real.sqrt_mul (div_nonneg hRnonneg hpi.le) π
      rwa [div_mul_cancel₀ _ hpi.ne'] at h
    have hsqrtpi_sq : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt hpi.le
    have hcs' : |∫ w in band s, g w * r w| ≤
        Real.sqrt ((∫ w in band s, (g w) ^ 2) / π) *
          Real.sqrt ((∫ w in band s, (r w) ^ 2) / π) * π := by
      calc |∫ w in band s, g w * r w|
          ≤ Real.sqrt (∫ w in band s, (g w) ^ 2) *
              Real.sqrt (∫ w in band s, (r w) ^ 2) := hcs
        _ = (Real.sqrt ((∫ w in band s, (g w) ^ 2) / π) *
              Real.sqrt ((∫ w in band s, (r w) ^ 2) / π)) *
              (Real.sqrt π * Real.sqrt π) := by
            rw [hG_eq, hR_eq]; ring
        _ = Real.sqrt ((∫ w in band s, (g w) ^ 2) / π) *
              Real.sqrt ((∫ w in band s, (r w) ^ 2) / π) * π := by
            rw [hsqrtpi_sq]
    have hsqrt_g_le : Real.sqrt ((∫ w in band s, (g w) ^ 2) / π) ≤ 1 := by
      have h := Real.sqrt_le_sqrt hg_norm
      simpa [Real.sqrt_one] using h
    have hr_eq_approx : Real.sqrt ((∫ w in band s, (r w) ^ 2) / π) = approxE s c := rfl
    have hdiv := div_le_div_of_nonneg_right hcs' hpi.le
    have hrhs : Real.sqrt ((∫ w in band s, (g w) ^ 2) / π) *
        Real.sqrt ((∫ w in band s, (r w) ^ 2) / π) * π / π =
        Real.sqrt ((∫ w in band s, (g w) ^ 2) / π) *
          Real.sqrt ((∫ w in band s, (r w) ^ 2) / π) := by
      field_simp [hpi.ne']
    rw [hrhs, hr_eq_approx] at hdiv
    exact hdiv.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hsqrt_g_le)
  -- polynomial part
  have hpoly_abs : |(∫ w in band s, g w * (q w * polyE c w)) / π| ≤
      epsBE B * gainNorm s * (∑ k : Fin (n + 1), |c k|) := by
    let Ik : Fin (n + 1) → ℝ := fun k =>
      ∫ w in band s, g w * (q w * Real.cos ((k.val : ℝ) * w))
    have hpoly_eq : (fun w : ℝ => g w * (q w * polyE c w)) =
        fun w => ∑ k : Fin (n + 1), c k * (g w * (q w * Real.cos ((k.val : ℝ) * w))) := by
      funext w
      unfold polyE
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hintsum : (∫ w in band s, g w * (q w * polyE c w)) =
        ∑ k : Fin (n + 1), c k * Ik k := by
      rw [hpoly_eq]
      rw [show (∫ w in band s,
          ∑ k : Fin (n + 1), c k * (g w * (q w * Real.cos ((k.val : ℝ) * w)))) =
        ∫ w, (∑ k : Fin (n + 1), c k * (g w * (q w * Real.cos ((k.val : ℝ) * w)))) ∂μ from rfl]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro k _
        rw [show (fun w : ℝ => c k * (g w * (q w * Real.cos ((k.val : ℝ) * w)))) =
            fun w => c k * (g w * (q w * Real.cos ((k.val : ℝ) * w))) from rfl]
        rw [integral_const_mul]
      · intro k _
        have hcontk : ContinuousOn
            (fun w : ℝ => c k * (g w * (q w * Real.cos ((k.val : ℝ) * w)))) (band s) := by
          apply ContinuousOn.const_mul
          apply hg_cont.mul
          apply (q_continuousOn_band hs0 hs).mul
          exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
        exact hcontk.integrableOn_Icc
    have hsum_abs : |(∑ k : Fin (n + 1), c k * Ik k) / π| ≤
        ∑ k : Fin (n + 1), |c k| * (epsBE B * gainNorm s) := by
      calc |(∑ k : Fin (n + 1), c k * Ik k) / π|
          = |∑ k : Fin (n + 1), c k * (Ik k / π)| := by
            congr 1
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro k _
            ring
        _ ≤ ∑ k : Fin (n + 1), |c k * (Ik k / π)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin (n + 1), |c k| * |Ik k / π| := by
            apply Finset.sum_congr rfl
            intro k _
            rw [abs_mul]
        _ ≤ ∑ k : Fin (n + 1), |c k| * (epsBE B * gainNorm s) := by
            apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul_of_nonneg_left (hg_dual k) (abs_nonneg _)
    have habs2 : |(∫ w in band s, g w * (q w * polyE c w)) / π| ≤
        epsBE B * gainNorm s * (∑ k : Fin (n + 1), |c k|) := by
      rw [hintsum]
      calc |(∑ k : Fin (n + 1), c k * Ik k) / π|
          ≤ ∑ k : Fin (n + 1), |c k| * (epsBE B * gainNorm s) := hsum_abs
        _ = (∑ k : Fin (n + 1), |c k|) * (epsBE B * gainNorm s) := by
            rw [Finset.sum_mul]
        _ = epsBE B * gainNorm s * (∑ k : Fin (n + 1), |c k|) := by ring
    exact habs2
  unfold dualE
  have hdivEq : (∫ w in band s, g w) / π =
      (∫ w in band s, g w * r w) / π +
        (∫ w in band s, g w * (q w * polyE c w)) / π := by
    rw [hEq, add_div]
  rw [hdivEq]
  have h1 : (∫ w in band s, g w * r w) / π ≤ approxE s c := by
    have ha := le_abs_self ((∫ w in band s, g w * r w) / π)
    rw [abs_div, abs_of_pos Real.pi_pos] at ha
    exact ha.trans hres_abs
  have h2 : (∫ w in band s, g w * (q w * polyE c w)) / π ≤ quantE s B c := by
    have hb := le_abs_self ((∫ w in band s, g w * (q w * polyE c w)) / π)
    exact (hb.trans hpoly_abs)
  linarith

lemma A_eq_scalarA_expanded (s : ℝ) :
    A s = -(1 + Real.cos (π/8) * Real.cos (π*s)) /
      (Real.sin (π/8) * Real.sin (π*s)) := by
  rw [A_eq_scalarA]
  rfl

lemma R_eq_scalarR_expanded (s : ℝ) :
    R s = (1 - Real.cos (π/8) * Real.cos (π*s)) /
      (Real.sin (π/8) * Real.sin (π*s)) := by
  rw [R_eq_scalarR]
  rfl

def zDual (s : ℝ) (B : ℕ) {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ :=
  l2err s c + epsBE B * gainNorm s * zSup s c

lemma dualE_ge_sqrt_m_l2err_add_zSup {m : ℝ} (hm : 0 ≤ m)
    (hw : ∀ s ∈ Set.Icc sLo sHi, ∀ z ∈ Set.Icc (-1:ℝ) 1,
      m ≤ weightedQ s z) :
    ∀ s ∈ Set.Icc sLo sHi, ∀ {n B : ℕ} (c : Fin (n + 1) → ℝ),
      Real.sqrt m * l2err s c + epsBE B * gainNorm s * zSup s c ≤ dualE s B c := by
  intro s hs n B c
  have hwin := window_bounds
  have hs0 : 0 < s := lt_of_lt_of_le hwin.1 hs.1
  have hs18 : s < 1/8 := lt_of_le_of_lt hs.2 hwin.2.2
  -- use the pointwise lower weighted bound directly
  have hsq : m * l2err s c ^ 2 ≤ approxE s c ^ 2 := by
    have hbase : m * l2err s c ^ 2 =
        m * (∫ z in (-1:ℝ)..1, (target s z - Qfun s c z) ^ 2) := by
      rw [l2err_sq]
    rw [hbase, approxE_sq_eq hs0 hs18 c]
    have hbase_int := intervalIntegrable_sq_diff hs0 hs18 c
    have hweighted := intervalIntegrable_sq_diff_weighted hs0 hs18 c
    have hlint : (∫ z in (-1:ℝ)..1, m * (target s z - Qfun s c z) ^ 2) ≤
        ∫ z in (-1:ℝ)..1, (target s z - Qfun s c z) ^ 2 * weightedQ s z := by
      apply intervalIntegral.integral_mono_on (a := (-1:ℝ)) (b := 1) (by norm_num)
        (hbase_int.const_mul m) hweighted
      intro z hz
      have hsqz : 0 ≤ (target s z - Qfun s c z) ^ 2 := sq_nonneg _
      have := (hw s hs z hz)
      nlinarith [mul_le_mul_of_nonneg_left this hsqz]
    simpa [intervalIntegral.integral_const_mul] using hlint
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hlowapprox : Real.sqrt m * l2err s c ≤ approxE s c := by
    have hleft : Real.sqrt (m * l2err s c ^ 2) = Real.sqrt m * l2err s c := by
      rw [Real.sqrt_mul hm]
      congr 1
      exact Real.sqrt_sq (l2err_nonneg s c)
    have hright : Real.sqrt (approxE s c ^ 2) = approxE s c :=
      Real.sqrt_sq (Real.sqrt_nonneg _)
    rwa [hleft, hright] at hsqrt
  have hq := quantE_ge_zSup (B := B) hs0 hs18 c
  unfold dualE
  linarith


lemma continuousOn_q_arccos_joint :
    ContinuousOn (fun p : ℝ × ℝ => q (Real.arccos (xOfZ p.1 p.2)))
      (Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1) := by
  intro p hp
  obtain ⟨hslo, hshi⟩ := hp.1
  have hwin := window_bounds
  have hs0 : 0 < p.1 := lt_of_lt_of_le hwin.1 hslo
  have hs : p.1 < 1/8 := lt_of_le_of_lt hshi hwin.2.2
  have hz : p.2 ∈ Set.Icc (-1:ℝ) 1 := hp.2
  have hxIoo := xOfZ_mem_Ioo hs0 hs hz
  have hxcont : ContinuousAt (fun p : ℝ × ℝ => xOfZ p.1 p.2) p :=
    continuous_xOfZ₂.continuousAt
  have hwcont : ContinuousAt (fun p : ℝ × ℝ => Real.arccos (xOfZ p.1 p.2)) p :=
    Real.continuous_arccos.continuousAt.comp hxcont
  have hwpos : 0 < Real.arccos (xOfZ p.1 p.2) := Real.arccos_pos.mpr hxIoo.2
  exact (ContinuousAt.comp (g := q)
    (f := fun p : ℝ × ℝ => Real.arccos (xOfZ p.1 p.2))
    (continuousAt_q hwpos) hwcont).continuousWithinAt

lemma continuousOn_R_joint :
    ContinuousOn (fun p : ℝ × ℝ => R p.1)
      (Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1) := by
  intro p hp
  obtain ⟨hslo, hshi⟩ := hp.1
  have hwin := window_bounds
  have hs0 : 0 < p.1 := lt_of_lt_of_le hwin.1 hslo
  have hs : p.1 < 1/8 := lt_of_le_of_lt hshi hwin.2.2
  have hden : zScale p.1 ≠ 0 := zScale_ne_zero hs0 hs
  have hmidcont : ContinuousAt (fun p : ℝ × ℝ => xMid p.1) p := by
    have hcont : Continuous (fun p : ℝ × ℝ => xMid p.1) := by
      unfold xMid
      exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))
    exact hcont.continuousAt
  have hzcont : ContinuousAt (fun p : ℝ × ℝ => zScale p.1) p := by
    have hcont : Continuous (fun p : ℝ × ℝ => zScale p.1) := by
      unfold zScale
      exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst))
    exact hcont.continuousAt
  have hRcont : ContinuousAt (fun p : ℝ × ℝ => R p.1) p := by
    have hEq : (fun p : ℝ × ℝ => R p.1) =
        fun p => (1 - xMid p.1) / zScale p.1 := by
      funext q; exact R_eq_scalarR q.1
    rw [hEq]
    exact (continuousAt_const.sub hmidcont).div hzcont hden
  exact hRcont.continuousWithinAt

lemma continuousOn_target_joint :
    ContinuousOn (fun p : ℝ × ℝ => target p.1 p.2)
      (Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1) := by
  have hq := continuousOn_q_arccos_joint
  have hinv : ContinuousOn (fun p : ℝ × ℝ => (q (Real.arccos (xOfZ p.1 p.2)))⁻¹)
      (Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1) := by
    apply ContinuousOn.inv₀ hq
    intro p hp
    obtain ⟨hslo, hshi⟩ := hp.1
    have hwin := window_bounds
    have hs0 : 0 < p.1 := lt_of_lt_of_le hwin.1 hslo
    have hs : p.1 < 1/8 := lt_of_le_of_lt hshi hwin.2.2
    exact (q_pos_of_mem_band hs0 hs (arccos_xOfZ_mem_band hs0 hs hp.2)).ne'
  simpa [target] using hinv

lemma continuousOn_hnum_joint :
    ContinuousOn (fun p : ℝ × ℝ => hnum p.1 p.2)
      (Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1) := by
  have hlin : ContinuousOn (fun p : ℝ × ℝ => R p.1 - p.2)
      (Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1) :=
    continuousOn_R_joint.sub continuous_snd.continuousOn
  have hEq : (fun p : ℝ × ℝ => hnum p.1 p.2) =
      fun p => (R p.1 - p.2) * target p.1 p.2 := by
    funext p; rfl
  rw [hEq]
  exact hlin.mul continuousOn_target_joint

lemma uniform_hnum_bounds :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ s ∈ Set.Icc sLo sHi, ∀ z ∈ Set.Icc (-1:ℝ) 1,
        m ≤ hnum s z ∧ hnum s z ≤ M := by
  have hwin := window_bounds
  have hK : IsCompact (Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hKne : (Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1).Nonempty := by
    refine ⟨(sLo, 0), ?_, ?_⟩
    · exact ⟨le_rfl, hwin.2.1.le⟩
    · norm_num
  have hcont := continuousOn_hnum_joint
  obtain ⟨pmin, hpmin, hmin⟩ := hK.exists_isMinOn hKne hcont
  obtain ⟨pmax, hpmax, hmax⟩ := hK.exists_isMaxOn hKne hcont
  rw [isMinOn_iff] at hmin
  rw [isMaxOn_iff] at hmax
  have hpmin_pos : 0 < hnum pmin.1 pmin.2 := by
    have hs0 : 0 < pmin.1 := lt_of_lt_of_le hwin.1 hpmin.1.1
    have hs : pmin.1 < 1/8 := lt_of_le_of_lt hpmin.1.2 hwin.2.2
    exact hnum_pos hs0 hs hpmin.2
  have hpmax_pos : 0 < hnum pmax.1 pmax.2 := by
    have hs0 : 0 < pmax.1 := lt_of_lt_of_le hwin.1 hpmax.1.1
    have hs : pmax.1 < 1/8 := lt_of_le_of_lt hpmax.1.2 hwin.2.2
    exact hnum_pos hs0 hs hpmax.2
  refine ⟨hnum pmin.1 pmin.2, hnum pmax.1 pmax.2, hpmin_pos, hpmax_pos, ?_⟩
  intro s hs z hz
  have hp : (s, z) ∈ Set.Icc sLo sHi ×ˢ Set.Icc (-1:ℝ) 1 := ⟨hs, hz⟩
  exact ⟨hmin (s, z) hp, hmax (s, z) hp⟩


lemma continuousOn_R_window :
    ContinuousOn (fun s : ℝ => R s) (Set.Icc sLo sHi) := by
  have hEq : (fun s : ℝ => R s) = fun s => (1 - xMid s) / zScale s := by
    funext s; exact R_eq_scalarR s
  rw [hEq]
  have hnum : ContinuousOn (fun s : ℝ => 1 - xMid s) (Set.Icc sLo sHi) := by
    have hc : Continuous (fun s : ℝ => Real.cos (π*s)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    exact continuousOn_const.sub (continuous_const.mul hc).continuousOn
  have hden : ContinuousOn (fun s : ℝ => zScale s) (Set.Icc sLo sHi) := by
    have hs : Continuous (fun s : ℝ => Real.sin (π*s)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact (continuous_const.mul hs).continuousOn
  apply hnum.div hden
  intro s hs
  have hwin := window_bounds
  have hs0 : 0 < s := lt_of_lt_of_le hwin.1 hs.1
  have hs18 : s < 1/8 := lt_of_le_of_lt hs.2 hwin.2.2
  exact zScale_ne_zero hs0 hs18

lemma uniform_R_bounds :
    ∃ rmin rmax : ℝ, 1 < rmin ∧ rmin ≤ rmax ∧
      ∀ s ∈ Set.Icc sLo sHi, rmin ≤ R s ∧ R s ≤ rmax := by
  have hcont := continuousOn_R_window
  have hwin := window_bounds
  have hne : (Set.Icc sLo sHi).Nonempty := ⟨sLo, le_rfl, hwin.2.1.le⟩
  obtain ⟨smin, hsmin, hmin⟩ :=
    (isCompact_Icc (a := sLo) (b := sHi)).exists_isMinOn hne hcont
  obtain ⟨smax, hsmax, hmax⟩ :=
    (isCompact_Icc (a := sLo) (b := sHi)).exists_isMaxOn hne hcont
  rw [isMinOn_iff] at hmin
  rw [isMaxOn_iff] at hmax
  have hwin := window_bounds
  have hsmin0 : 0 < smin := lt_of_lt_of_le hwin.1 hsmin.1
  have hsmin8 : smin < 1/8 := lt_of_le_of_lt hsmin.2 hwin.2.2
  refine ⟨R smin, R smax, R_gt_one hsmin0 hsmin8,
    hmin smax hsmax, ?_⟩
  intro s hs
  exact ⟨hmin s hs, hmax s hs⟩

lemma uniform_target_bounds :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ s ∈ Set.Icc sLo sHi, ∀ z ∈ Set.Icc (-1:ℝ) 1,
        m ≤ target s z ∧ target s z ≤ M := by
  obtain ⟨mh, Mh, hmh, hMh, hh⟩ := uniform_hnum_bounds
  obtain ⟨rmin, rmax, hrmin, hrmax, hR⟩ := uniform_R_bounds
  have hrmaxpos : 0 < rmax + 1 := by linarith
  have hdenpos0 : 0 < rmin - 1 := by linarith
  refine ⟨mh / (rmax + 1), Mh / (rmin - 1), div_pos hmh hrmaxpos,
    div_pos hMh hdenpos0, ?_⟩
  intro s hs z hz
  have hRb := hR s hs
  have hhnum := hh s hs z hz
  have hz1 := hz.1
  have hz2 := hz.2
  have hden_pos : 0 < R s - z := by linarith [hRb.1, hz2]
  have hRsub_le : R s - z ≤ rmax + 1 := by linarith [hRb.2, hz1]
  have hRsub_ge : rmin - 1 ≤ R s - z := by linarith [hRb.1, hz2]
  rw [target_eq_hnum_div (lt_of_lt_of_le window_bounds.1 hs.1)
    (lt_of_le_of_lt hs.2 window_bounds.2.2) hz]
  constructor
  · rw [div_le_div_iff₀ hrmaxpos hden_pos]
    nlinarith [hhnum.1, hRsub_le]
  · rw [div_le_div_iff₀ hden_pos hdenpos0]
    nlinarith [hhnum.2, hRsub_ge]


lemma approxE_nonneg (s : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) : 0 ≤ approxE s c :=
  Real.sqrt_nonneg _

lemma quantE_nonneg (s : ℝ) (B : ℕ) {n : ℕ} (c : Fin (n + 1) → ℝ) :
    0 ≤ quantE s B c := by
  unfold quantE
  exact mul_nonneg (lambda_nonneg s B)
    (Finset.sum_nonneg (fun k _ => abs_nonneg _))

lemma dualE_nonneg (s : ℝ) (B : ℕ) {n : ℕ} (c : Fin (n + 1) → ℝ) :
    0 ≤ dualE s B c :=
  add_nonneg (approxE_nonneg s c) (quantE_nonneg s B c)

def analyticE (s : ℝ) (n B : ℕ) : ℝ :=
  sInf (Set.range (fun c : Fin (n + 1) → ℝ => dualE s B c))

lemma analyticE_le_dualE (s : ℝ) (n B : ℕ) (c : Fin (n + 1) → ℝ) :
    analyticE s n B ≤ dualE s B c := by
  apply csInf_le
  · exact ⟨0, by
      rintro y ⟨d, rfl⟩
      exact dualE_nonneg s B d⟩
  · exact ⟨c, rfl⟩

lemma le_analyticE {s : ℝ} {n B : ℕ} {L : ℝ}
    (h : ∀ c : Fin (n + 1) → ℝ, L ≤ dualE s B c) :
    L ≤ analyticE s n B := by
  apply le_csInf
  · exact ⟨dualE s B 0, ⟨0, rfl⟩⟩
  · rintro y ⟨c, rfl⟩
    exact h c

lemma analyticE_le_of_upper_bound {s : ℝ} {n B : ℕ} {U : ℝ}
    (c : Fin (n + 1) → ℝ) (h : dualE s B c ≤ U) :
    analyticE s n B ≤ U :=
  (analyticE_le_dualE s n B c).trans h


lemma xOfZ_neg_one_eq (s : ℝ) : xOfZ s (-1) = Real.cos (π/8 + π*s) := xOfZ_neg_one s

lemma xOfZ_mem_Ioo_upper {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (A s) 1) : xOfZ s z ∈ Set.Ico (-1) 1 := by
  have hsc := zScale_pos hs0 hs
  have hA : xOfZ s (A s) = -1 := by
    unfold A
    exact xOfZ_zOfX hs0 hs (-1)
  have h1 : xOfZ s 1 < 1 := by
    rw [xOfZ_one]
    obtain ⟨ha0, ha1, hb0, hb1⟩ := band_endpoints_mem hs0 hs
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := π/8 - π*s)
      (le_rfl : (0:ℝ) ≤ 0) ha1.le ha0
    simpa using h
  obtain ⟨hzA, hz1⟩ := hz
  constructor
  · rw [← hA]
    unfold xOfZ
    nlinarith
  · have h1' : xMid s + zScale s < 1 := by simpa [xOfZ] using h1
    unfold xOfZ
    nlinarith [hz1, hsc, h1']

lemma arccos_xOfZ_pos_of_AR {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (A s) 1) : 0 < Real.arccos (xOfZ s z) := by
  apply Real.arccos_pos.mpr
  exact (xOfZ_mem_Ioo_upper hs0 hs hz).2

lemma arccos_xOfZ_le_pi {z : ℝ} : Real.arccos (xOfZ s z) ≤ π := Real.arccos_le_pi _

lemma continuousOn_target_AR {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    ContinuousOn (fun z => target s z) (Set.Icc (A s) 1) := by
  have hxcont : Continuous (fun z : ℝ => xOfZ s z) := continuous_xOfZ s
  have hwcont : Continuous (fun z : ℝ => Real.arccos (xOfZ s z)) :=
    Real.continuous_arccos.comp hxcont
  have hqcont : ContinuousOn (fun z => q (Real.arccos (xOfZ s z))) (Set.Icc (A s) 1) := by
    intro z hz
    have hwpos : 0 < Real.arccos (xOfZ s z) := arccos_xOfZ_pos_of_AR hs0 hs hz
    have hwAt : ContinuousAt (fun z : ℝ => Real.arccos (xOfZ s z)) z := hwcont.continuousAt
    have hqAt : ContinuousAt (fun z : ℝ => q (Real.arccos (xOfZ s z))) z :=
      ContinuousAt.comp (g := q)
        (f := fun z : ℝ => Real.arccos (xOfZ s z))
        (continuousAt_q hwpos) hwAt
    exact hqAt.continuousWithinAt
  have hinv : ContinuousOn (fun z => (q (Real.arccos (xOfZ s z)))⁻¹) (Set.Icc (A s) 1) := by
    apply ContinuousOn.inv₀ hqcont
    intro z hz
    exact (q_pos (arccos_xOfZ_pos_of_AR hs0 hs hz)).ne'
  simpa [target] using hinv

lemma continuousOn_hnum_AR {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    ContinuousOn (fun z => hnum s z) (Set.Icc (A s) 1) := by
  have hlin : ContinuousOn (fun z : ℝ => R s - z) (Set.Icc (A s) 1) :=
    (continuous_const.sub continuous_id).continuousOn
  exact hlin.mul (continuousOn_target_AR hs0 hs)

lemma xOfZ_one_lt_one {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) : xOfZ s 1 < 1 := by
  rw [xOfZ_one]
  obtain ⟨ha0, ha1, hb0, hb1⟩ := band_endpoints_mem hs0 hs
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := π/8 - π*s)
    (le_rfl : (0:ℝ) ≤ 0) ha1.le ha0
  simpa using h

lemma xOfZ_lt_one_of_le_one {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ≤ 1) : xOfZ s z < 1 := by
  have hsc := zScale_pos hs0 hs
  have h1 := xOfZ_one_lt_one hs0 hs
  have h1' : xMid s + zScale s < 1 := by simpa [xOfZ] using h1
  unfold xOfZ
  nlinarith [hsc, hz, h1']

lemma hnum_pos_of_le_one {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ≤ 1) : 0 < hnum s z := by
  unfold hnum target
  apply mul_pos
  · have hR := R_gt_one hs0 hs
    linarith [hR]
  · apply inv_pos.mpr
    apply q_pos
    exact Real.arccos_pos.mpr (xOfZ_lt_one_of_le_one hs0 hs hz)

lemma hnum_pos_AR {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (A s) 1) : 0 < hnum s z := by
  unfold hnum
  apply mul_pos
  · have hR := R_gt_one hs0 hs
    linarith [hR, hz.2]
  · unfold target
    apply inv_pos.mpr
    exact q_pos (arccos_xOfZ_pos_of_AR hs0 hs hz)

lemma hnum_bounds_AR {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ z ∈ Set.Icc (A s) 1, m ≤ hnum s z ∧ hnum s z ≤ M := by
  have hcont := continuousOn_hnum_AR hs0 hs
  have hA := A_neg_R_pos hs0 hs
  have hR := R_gt_one hs0 hs
  have hAle1 : A s ≤ 1 := by linarith [hA.1, hR]
  have hne : (Set.Icc (A s) 1).Nonempty := ⟨1, hAle1, le_rfl⟩
  obtain ⟨zmin, hzmin, hmin⟩ :=
    (isCompact_Icc (a := A s) (b := 1)).exists_isMinOn hne hcont
  obtain ⟨zmax, hzmax, hmax⟩ :=
    (isCompact_Icc (a := A s) (b := 1)).exists_isMaxOn hne hcont
  rw [isMinOn_iff] at hmin
  rw [isMaxOn_iff] at hmax
  refine ⟨hnum s zmin, hnum s zmax, hnum_pos_AR hs0 hs hzmin, hnum_pos_AR hs0 hs hzmax, ?_⟩
  intro z hz
  exact ⟨hmin z hz, hmax z hz⟩


lemma continuousOn_A_window :
    ContinuousOn (fun s : ℝ => A s) (Set.Icc sLo sHi) := by
  have hEq : (fun s : ℝ => A s) = fun s => -(1 + xMid s) / zScale s := by
    funext s; exact A_eq_scalarA s
  rw [hEq]
  have hnum : ContinuousOn (fun s : ℝ => -(1 + xMid s)) (Set.Icc sLo sHi) := by
    have hc : Continuous (fun s : ℝ => Real.cos (π*s)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hmid : ContinuousOn (fun s : ℝ => xMid s) (Set.Icc sLo sHi) :=
      (continuous_const.mul hc).continuousOn
    exact (continuousOn_const.add hmid).neg
  have hden : ContinuousOn (fun s : ℝ => zScale s) (Set.Icc sLo sHi) := by
    have hs : Continuous (fun s : ℝ => Real.sin (π*s)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact (continuous_const.mul hs).continuousOn
  apply hnum.div hden
  intro s hs
  have hwin := window_bounds
  exact zScale_ne_zero (lt_of_lt_of_le hwin.1 hs.1) (lt_of_le_of_lt hs.2 hwin.2.2)

lemma exists_A_lower_bound :
    ∃ Alo : ℝ, ∀ s ∈ Set.Icc sLo sHi, Alo ≤ A s := by
  have hcont := continuousOn_A_window
  have hwin := window_bounds
  have hne : (Set.Icc sLo sHi).Nonempty := ⟨sLo, le_rfl, hwin.2.1.le⟩
  obtain ⟨smin, hsmin, hmin⟩ :=
    (isCompact_Icc (a := sLo) (b := sHi)).exists_isMinOn hne hcont
  rw [isMinOn_iff] at hmin
  exact ⟨A smin, fun s hs => hmin s hs⟩

lemma continuousOn_hnum_joint_rect {Alo : ℝ} :
    ContinuousOn (fun p : ℝ × ℝ => hnum p.1 p.2)
      (Set.Icc sLo sHi ×ˢ Set.Icc Alo 1) := by
  intro p hp
  obtain ⟨hslo, hshi⟩ := hp.1
  obtain ⟨hAlo, hz1⟩ := hp.2
  have hwin := window_bounds
  have hs0 : 0 < p.1 := lt_of_lt_of_le hwin.1 hslo
  have hs : p.1 < 1/8 := lt_of_le_of_lt hshi hwin.2.2
  have hxcont : ContinuousAt (fun p : ℝ × ℝ => xOfZ p.1 p.2) p :=
    continuous_xOfZ₂.continuousAt
  have hwAt : ContinuousAt (fun p : ℝ × ℝ => Real.arccos (xOfZ p.1 p.2)) p :=
    Real.continuous_arccos.continuousAt.comp hxcont
  have hxlt : xOfZ p.1 p.2 < 1 := xOfZ_lt_one_of_le_one hs0 hs hz1
  have hwpos : 0 < Real.arccos (xOfZ p.1 p.2) := Real.arccos_pos.mpr hxlt
  have hqAt : ContinuousAt (fun p : ℝ × ℝ => q (Real.arccos (xOfZ p.1 p.2))) p :=
    ContinuousAt.comp (g := q)
      (f := fun p : ℝ × ℝ => Real.arccos (xOfZ p.1 p.2))
      (continuousAt_q hwpos) hwAt
  have htargetAt : ContinuousAt (fun p : ℝ × ℝ => target p.1 p.2) p := by
    have hinv : ContinuousAt (fun p : ℝ × ℝ => (q (Real.arccos (xOfZ p.1 p.2)))⁻¹) p :=
      hqAt.inv₀ (ne_of_gt (q_pos hwpos))
    simpa [target] using hinv
  have hRcont : ContinuousAt (fun p : ℝ × ℝ => R p.1) p := by
    have hmidcont : ContinuousAt (fun p : ℝ × ℝ => xMid p.1) p := by
      have hc : Continuous (fun p : ℝ × ℝ => Real.cos (π * p.1)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_fst)
      exact (continuous_const.mul hc).continuousAt
    have hzcont : ContinuousAt (fun p : ℝ × ℝ => zScale p.1) p := by
      have hc : Continuous (fun p : ℝ × ℝ => Real.sin (π * p.1)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_fst)
      exact (continuous_const.mul hc).continuousAt
    have hEq : (fun p : ℝ × ℝ => R p.1) =
        fun p => (1 - xMid p.1) / zScale p.1 := by
      funext q; exact R_eq_scalarR q.1
    rw [hEq]
    exact (continuousAt_const.sub hmidcont).div hzcont
      (zScale_ne_zero hs0 hs)
  have hlin : ContinuousAt (fun p : ℝ × ℝ => R p.1 - p.2) p :=
    hRcont.sub continuous_snd.continuousAt
  have hprod : ContinuousAt (fun p : ℝ × ℝ => hnum p.1 p.2) p := by
    have hEq : (fun p : ℝ × ℝ => hnum p.1 p.2) =
        fun p => (R p.1 - p.2) * target p.1 p.2 := by funext q; rfl
    rw [hEq]
    exact hlin.mul htargetAt
  exact hprod.continuousWithinAt

lemma uniform_hnum_bounds_AR :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ s ∈ Set.Icc sLo sHi, ∀ z ∈ Set.Icc (A s) 1,
        m ≤ hnum s z ∧ hnum s z ≤ M := by
  obtain ⟨Alo, hAlo⟩ := exists_A_lower_bound
  have hwin := window_bounds
  have hK : IsCompact (Set.Icc sLo sHi ×ˢ Set.Icc Alo 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hKne : (Set.Icc sLo sHi ×ˢ Set.Icc Alo 1).Nonempty := by
    refine ⟨(sLo, (1:ℝ)), ⟨le_rfl, hwin.2.1.le⟩, ⟨?_, le_rfl⟩⟩
    have hs0 : 0 < sLo := hwin.1
    have hs18 : sLo < 1/8 := lt_trans hwin.2.1 hwin.2.2
    have hAle : A sLo ≤ 1 := by
      have hA := A_neg_R_pos hs0 hs18
      have hR := R_gt_one hs0 hs18
      linarith [hA.1, hR]
    linarith [hAlo sLo ⟨le_rfl, hwin.2.1.le⟩]
  have hcont := continuousOn_hnum_joint_rect (Alo := Alo)
  obtain ⟨pmin, hpmin, hmin⟩ := hK.exists_isMinOn hKne hcont
  obtain ⟨pmax, hpmax, hmax⟩ := hK.exists_isMaxOn hKne hcont
  rw [isMinOn_iff] at hmin
  rw [isMaxOn_iff] at hmax
  have hpmin_pos : 0 < hnum pmin.1 pmin.2 := by
    have hs0 : 0 < pmin.1 := lt_of_lt_of_le hwin.1 hpmin.1.1
    have hs : pmin.1 < 1/8 := lt_of_le_of_lt hpmin.1.2 hwin.2.2
    exact hnum_pos_of_le_one hs0 hs hpmin.2.2
  have hpmax_pos : 0 < hnum pmax.1 pmax.2 := by
    have hs0 : 0 < pmax.1 := lt_of_lt_of_le hwin.1 hpmax.1.1
    have hs : pmax.1 < 1/8 := lt_of_le_of_lt hpmax.1.2 hwin.2.2
    exact hnum_pos_of_le_one hs0 hs hpmax.2.2
  refine ⟨hnum pmin.1 pmin.2, hnum pmax.1 pmax.2, hpmin_pos, hpmax_pos, ?_⟩
  intro s hs z hz
  have hzs : z ∈ Set.Icc Alo 1 := ⟨le_trans (hAlo s hs) hz.1, hz.2⟩
  have hp : (s, z) ∈ Set.Icc sLo sHi ×ˢ Set.Icc Alo 1 := ⟨hs, hzs⟩
  exact ⟨hmin (s, z) hp, hmax (s, z) hp⟩


end CD005Envelope
