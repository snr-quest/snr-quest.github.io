import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Pointwise beam guarantees. Lean 4.36.0, mathlib v4.36.0.
Only the analytical implication is formalized. No data, solver or hardware axioms.
-/
open scoped InnerProductSpace
noncomputable section
namespace RobustFocusing
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local notation "ip" => inner ℂ

def reject (x y : E) := y - ip x y • x

lemma perpendicular {x : E} (hx : ‖x‖ = 1) (y : E) : ip x (reject x y) = 0 := by
  simp [reject, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]

lemma energy_split {x : E} (hx : ‖x‖ = 1) (y : E) :
    ‖reject x y‖ ^ 2 = ‖y‖ ^ 2 - ‖ip x y‖ ^ 2 := by
  have ho : ip (ip x y • x) (reject x y) = 0 := by
    rw [inner_smul_left, perpendicular hx, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  have hs : ip x y • x + reject x y = y := by unfold reject; abel
  rw [hs, norm_smul, hx, mul_one] at h
  linarith

lemma overlap {x : E} (hx : ‖x‖ = 1) (y z : E) :
    ‖ip z x‖ * ‖ip x y‖ ≤ ‖ip z y‖ + ‖reject x z‖ * ‖reject x y‖ := by
  have hid : ip z x * ip x y = ip z y - ip (reject x z) (reject x y) := by
    rw [show ip (reject x z) (reject x y) = ip z (reject x y) by
      unfold reject at *
      rw [inner_sub_left, inner_smul_left, show ip x (y - ip x y • x) = 0 from perpendicular hx y]
      simp]
    rw [reject,inner_sub_right,inner_smul_right]
    ring
  rw [← norm_mul,hid]
  exact (norm_sub_le _ _).trans (add_le_add_right (norm_inner_le_norm _ _) _)

def lower (a r : ℝ) :=
  max 0 (a*r - Real.sqrt (1-a^2) * Real.sqrt (1-r^2))

lemma scalar_bound {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ ≤ 1) :
    lower ‖ip z x‖ ‖ip x y‖ ≤ ‖ip z y‖ := by
  have he := energy_split hx z
  rw [norm_inner_symm (𝕜 := ℂ) x z] at he
  have hr : ‖reject x z‖ ≤ Real.sqrt (1-‖ip z x‖^2) := by
    rw [← Real.sqrt_sq (norm_nonneg (reject x z))]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z])
  have hs : ‖reject x y‖ = Real.sqrt (1-‖ip x y‖^2) := by
    rw [← Real.sqrt_sq (norm_nonneg (reject x y)),energy_split hx,hy,one_pow]
  have h := overlap hx y z
  rw [hs] at h
  exact max_le (norm_nonneg _) (sub_le_iff_le_add.mpr
    (h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)) _)))

variable [CompleteSpace E] [CompleteSpace F]

/-- A single unit receive direction suffices to lower-bound output energy. -/
theorem projected (T : E →L[ℂ] F) (u : F) (hu : ‖u‖ ≤ 1) (y : E) :
    ‖ip (T.adjoint u) y‖ ^ 2 ≤ ‖T y‖ ^ 2 := by
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h : ‖ip u (T y)‖ ≤ ‖T y‖ :=
    (norm_inner_le_norm u (T y)).trans (by simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg (T y)))
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The channel is normalized to operator norm at most one. -/
theorem efficiency (T : E →L[ℂ] F) (ht : ‖T‖ ≤ 1) {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    lower ‖T x‖ ‖ip x y‖ ^ 2 ≤ ‖T y‖ ^ 2 := by
  by_cases hz : T x = 0
  · rw [hz,norm_zero,lower,zero_mul,max_eq_left (by
      exact sub_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))),zero_pow (by decide)]
    exact sq_nonneg _
  let u : F := ((‖T x‖ : ℂ)⁻¹) • T x
  have hpos := norm_pos_iff.mpr hz
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, hpos.ne']
  have hu' : ‖ip (T.adjoint u) x‖ = ‖T x‖ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    unfold u
    rw [inner_smul_left, norm_mul, inner_self_eq_norm_sq_to_K]
    simp [pow_two,hpos.ne']
  have hnorm : ‖T.adjoint u‖ ≤ 1 := by
    refine (T.adjoint.le_opNorm u).trans ?_
    rw [hu, mul_one, ContinuousLinearMap.adjoint.norm_map]
    exact ht
  have h := scalar_bound hx hy hnorm
  rw [hu'] at h
  exact (pow_le_pow_left₀ (le_max_left _ _) h 2).trans (projected T u hu.le y)
/-- Only the scalar projection of the change must be accurate. No norm bound
on the full operator, no nesting assumption, and no orthogonality of the change. -/
theorem partial_update (T : E →L[ℂ] F) (u : F) (hu : ‖u‖ ≤ 1)
    (x y b : E) (c : ℂ) (ε : ℝ)
    (he : ‖ip (T.adjoint u - b) (y - c • x)‖ ≤ ε) :
    max 0 (‖c * ip u (T x) + ip b (y - c • x)‖ - ε) ^ 2 ≤ ‖T y‖ ^ 2 := by
  let s := c * ip u (T x) + ip b (y - c • x)
  have hi : s = ip (T.adjoint u) y - ip (T.adjoint u - b) (y - c • x) := by
    unfold s
    simp only [inner_sub_left, inner_sub_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_left]
    ring
  have h : ‖s‖ ≤ ‖ip (T.adjoint u) y‖ + ε := by
    rw [hi]
    exact (norm_sub_le _ _).trans (add_le_add_right he _)
  exact (pow_le_pow_left₀ (le_max_left _ _) (max_le (norm_nonneg _) (sub_le_iff_le_add.mpr h)) 2).trans
    (projected T u hu y)

/-- One fixed projection, shared by ALL trial beams. The only extra
hypothesis is an upper bound on the operator left after projection. -/
theorem two_sided (T : E →L[ℂ] F) {u : F} (hu : ‖u‖ = 1)
    {g : ℝ} (hg : ∀ v, ‖reject u (T v)‖ ^ 2 ≤ g * ‖v‖ ^ 2)
    {y : E} (hy : ‖y‖ = 1) :
    ‖ip (T.adjoint u) y‖ ^ 2 ≤ ‖T y‖ ^ 2 ∧
    ‖T y‖ ^ 2 ≤ ‖ip (T.adjoint u) y‖ ^ 2 + g := by
  refine ⟨projected T u hu.le y, ?_⟩
  have h := hg y
  rw [energy_split hu, hy, one_pow, mul_one] at h
  rw [ContinuousLinearMap.adjoint_inner_left]
  linarith

/-- Use the common row to get a tighter upper bound when the trial drive is
close to a reference drive whose output belongs to the retained direction. -/
theorem anchored (T : E →L[ℂ] F) {u : F} (hu : ‖u‖ = 1)
    {g : ℝ} (hg : ∀ v, ‖reject u (T v)‖ ^ 2 ≤ g * ‖v‖ ^ 2)
    {x : E} (hx : ‖x‖ = 1) (align : reject u (T x) = 0) (y : E) :
    ‖T y‖ ^ 2 ≤ ‖ip (T.adjoint u) y‖ ^ 2 + g * (‖y‖^2 - ‖ip x y‖^2) := by
  have lin : ∀ (v w : F) (c : ℂ), reject u (v - c • w) = reject u v - c • reject u w := by
    intro v w c
    simp only [reject,inner_sub_right,inner_smul_right,sub_smul,smul_sub,mul_smul]
    abel
  have eq : reject u (T (reject x y)) = reject u (T y) := by
    rw [show reject x y = y - ip x y • x from rfl,map_sub,map_smul,lin,align,smul_zero,sub_zero]
  have h := hg (reject x y)
  rw [eq,energy_split hx y,energy_split hu (T y)] at h
  rw [ContinuousLinearMap.adjoint_inner_left]
  linarith

/-- One reusable row and a residual operator bound give positive and negative
certificates for any family of uncertainty scenarios, including infinite families. -/
theorem robust_test {ι : Type*} (T D : E →L[ℂ] F)
    {u : F} (hu : ‖u‖ = 1) (hd : ∀ z, D z = reject u (T z))
    {x : E} (hx : ‖x‖ = 1) (hn : D x = 0)
    (y : ι → E) (hy : ∀ i, ‖y i‖ = 1) (τ : ℝ) :
    ((∀ i, τ ≤ ‖ip (T.adjoint u) (y i)‖^2) → ∀ i, τ ≤ ‖T (y i)‖^2) ∧
    ((∃ i, ‖ip (T.adjoint u) (y i)‖^2 +
        ‖D‖^2 * (1 - ‖ip x (y i)‖^2) < τ) → ¬ ∀ i, τ ≤ ‖T (y i)‖^2) := by
  constructor
  · exact fun h i => (h i).trans (projected T u hu.le _)
  · rintro ⟨i, hi⟩ hall
    have hg : ∀ z, ‖reject u (T z)‖ ^ 2 ≤ ‖D‖^2 * ‖z‖ ^ 2 := by
      intro z
      rw [← hd, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm z) 2
    have h := anchored T hu hg hx ((hd x).symm.trans hn) (y i)
    rw [hy i, one_pow] at h
    exact (not_lt_of_ge (hall i)) (h.trans_lt hi)

end RobustFocusing
#print axioms RobustFocusing.robust_test
#print axioms RobustFocusing.two_sided
#print axioms RobustFocusing.anchored
#print axioms RobustFocusing.partial_update
#print axioms RobustFocusing.projected
#print axioms RobustFocusing.efficiency
