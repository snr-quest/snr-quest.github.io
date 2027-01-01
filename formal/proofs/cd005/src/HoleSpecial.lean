import HoleBoundaryLimit
import HolePlateLimits
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma tendsto_hole_left {A c z : ℝ} (hAc : A < c) (hc1 : c < -1) (hzc : c < z) :
    Tendsto (fun ε : ℝ => rectB (contourFun A c z) (A - ε) (c + ε) (-ε) ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in A..c,
        2 * π * Complex.I * (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ)))) := by
  apply tendsto_rectB_hole_plate (A := A) (c := c) (z := z) (p := A) (q := c)
    (M := Mleft A c z) hAc hc1 hAc (Or.inl rfl) (Or.inr (Or.inl rfl)) ?_ (Or.inr hzc) ?_
  · intro x hx
    exact Or.inl ⟨hx.1, hx.2⟩
  · exact plate_bound_left hAc hc1 hzc

lemma tendsto_hole_right {A c z : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hzout : z < -1 ∨ 1 < z) :
    Tendsto (fun ε : ℝ => rectB (contourFun A c z) (-1 - ε) (1 + ε) (-ε) ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in (-1)..1,
        2 * π * Complex.I * (muDens A c x : ℂ) / ((x : ℂ) - (z : ℂ)))) := by
  apply tendsto_rectB_hole_plate (A := A) (c := c) (z := z) (p := -1) (q := 1)
    (M := Mright A c z) hAc hc1 (by norm_num) (Or.inr (Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inr rfl))) ?_ hzout ?_
  · intro x hx
    exact Or.inr ⟨hx.1, hx.2⟩
  · exact plate_bound_right hAc hc1 hzout

end CD005Cauchy
