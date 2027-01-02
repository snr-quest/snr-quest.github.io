import OuterLimit
set_option linter.all false

set_option maxHeartbeats 600000

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma Fcomp_conj {A c : ℝ} {w : ℂ} (hw : w.im ≠ 0) :
    Fcomp A c ((starRingEnd ℂ) w) = (starRingEnd ℂ) (Fcomp A c w) := by
  have hY : Y A c ((starRingEnd ℂ) w) = (starRingEnd ℂ) (Y A c w) := by
    dsimp [Y]
    have hA : ((starRingEnd ℂ) w) - (A : ℂ) = (starRingEnd ℂ) (w - (A : ℂ)) := by
      simp [map_sub]
    have hc : ((starRingEnd ℂ) w) - (c : ℂ) = (starRingEnd ℂ) (w - (c : ℂ)) := by
      simp [map_sub]
    have h1 : ((starRingEnd ℂ) w) - (1 : ℂ) = (starRingEnd ℂ) (w - (1 : ℂ)) := by
      simp [map_sub]
    have hm1 : ((starRingEnd ℂ) w) - (-1 : ℂ) = (starRingEnd ℂ) (w - (-1 : ℂ)) := by
      simp
    rw [hA, hc, h1, hm1]
    have himA : (w - (A : ℂ)).im ≠ 0 := by simpa using hw
    have himc : (w - (c : ℂ)).im ≠ 0 := by simpa using hw
    have him1 : (w - (1 : ℂ)).im ≠ 0 := by simpa using hw
    have himm1 : (w - (-1 : ℂ)).im ≠ 0 := by simpa using hw
    rw [sqrt_conj_of_im_ne himA, sqrt_conj_of_im_ne himc,
      sqrt_conj_of_im_ne him1, sqrt_conj_of_im_ne himm1]
    simp [map_mul]
  dsimp [Fcomp]
  have hnum : ((starRingEnd ℂ) w) - (c : ℂ) = (starRingEnd ℂ) (w - (c : ℂ)) := by
    simp [map_sub]
  rw [hnum, hY]
  simp [map_div₀]

lemma Fupper_conj_eq_Flower (A c x : ℝ) :
    (starRingEnd ℂ) (Fupper A c x) = Flower A c x := by
  dsimp [Fupper, Flower]
  have hy : (starRingEnd ℂ) (yUpper A c x) = - yUpper A c x := by
    dsimp [yUpper]
    by_cases h : c < x <;> simp [h, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hnum : (starRingEnd ℂ) ((x - c : ℝ) : ℂ) = ((x - c : ℝ) : ℂ) := by
    simp
  rw [← hnum, ← hy]
  simp [map_div₀]

lemma tendsto_Fcomp_upper {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hpl : (A < x ∧ x < c) ∨ (-1 < x ∧ x < 1)) :
    Tendsto (fun ε : ℝ => Fcomp A c ((x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Fupper A c x)) := by
  have h := tendsto_F_upper hAc hc1 hpl
  simpa [Fcomp] using h

lemma tendsto_Fcomp_lower {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hpl : (A < x ∧ x < c) ∨ (-1 < x ∧ x < 1)) :
    Tendsto (fun ε : ℝ => Fcomp A c ((x : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Flower A c x)) := by
  have hup := tendsto_Fcomp_upper hAc hc1 hpl
  have hconj := (Complex.continuous_conj.tendsto (Fupper A c x)).comp hup
  have heq : (fun ε : ℝ => (starRingEnd ℂ) (Fcomp A c ((x : ℂ) + (ε : ℂ) * Complex.I)))
      =ᶠ[𝓝[>] (0 : ℝ)] (fun ε : ℝ => Fcomp A c ((x : ℂ) - (ε : ℂ) * Complex.I)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := by simpa using hε
    have him : (((x : ℂ) + (ε : ℂ) * Complex.I)).im ≠ 0 := by
      have himval : (((x : ℂ) + (ε : ℂ) * Complex.I)).im = ε := by
        simp [Complex.add_im, Complex.mul_im]
      rw [himval]
      exact ne_of_gt hεpos
    have hc := Fcomp_conj (A := A) (c := c) him
    have harg : (starRingEnd ℂ) ((x : ℂ) + (ε : ℂ) * Complex.I) =
        (x : ℂ) - (ε : ℂ) * Complex.I := by
      simp [map_add, map_mul, Complex.conj_I]
      ring
    rw [harg] at hc
    exact hc.symm
  have hconj' := hconj.congr' heq
  simpa [Fupper_conj_eq_Flower] using hconj' 

lemma boundary_jump_eq (A c x : ℝ) (hAc : A < c) (hc1 : c < -1)
    (hpl : (A < x ∧ x < c) ∨ (-1 < x ∧ x < 1)) :
    Flower A c x - Fupper A c x =
      2 * π * Complex.I * (muDens A c x : ℂ) := by
  have hj := jump_eq_muDens hAc hc1 hpl
  have hF := Fupper_sub_Flower hAc hc1 hpl
  -- Fupper - Flower = -2πi μ, so Flower - Fupper = 2πi μ.
  calc
    Flower A c x - Fupper A c x = - (Fupper A c x - Flower A c x) := by ring
    _ = - (-(2 * π * Complex.I * (muDens A c x : ℂ))) := by
      rw [hj]
      ring
    _ = 2 * π * Complex.I * (muDens A c x : ℂ) := by ring

end CD005Cauchy
