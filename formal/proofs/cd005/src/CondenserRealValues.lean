import HoleSpecial
import CondenserJump
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology

namespace CD005Cauchy
open CD005Condenser CD005Sqrt

lemma sqrt_four_prod {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (_he : 0 ≤ e) :
    Real.sqrt a * Real.sqrt b * Real.sqrt d * Real.sqrt e =
      Real.sqrt (a * b * d * e) := by
  have h1 : Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) := (Real.sqrt_mul ha b).symm
  have h2 : Real.sqrt d * Real.sqrt e = Real.sqrt (d * e) := (Real.sqrt_mul hd e).symm
  have h3 : Real.sqrt (a * b) * Real.sqrt (d * e) =
      Real.sqrt ((a * b) * (d * e)) := (Real.sqrt_mul (mul_nonneg ha hb) (d * e)).symm
  calc
    Real.sqrt a * Real.sqrt b * Real.sqrt d * Real.sqrt e
        = (Real.sqrt a * Real.sqrt b) * (Real.sqrt d * Real.sqrt e) := by ring
    _ = Real.sqrt (a * b) * Real.sqrt (d * e) := by rw [h1, h2]
    _ = Real.sqrt ((a * b) * (d * e)) := h3
    _ = Real.sqrt (a * b * d * e) := by ring_nf

lemma Y_real_gt {A c x : ℝ} (hAc : A < c) (hc1 : c < -1) (hx : 1 < x) :
    Y A c (x : ℂ) = ((Real.sqrt (Q A c x) : ℝ) : ℂ) := by
  have hAc' : A < -1 := lt_trans hAc hc1
  have hA : 0 ≤ x - A := by linarith
  have hc : 0 ≤ x - c := by linarith
  have h1 : 0 ≤ x - 1 := by linarith
  have hm1 : 0 ≤ x + 1 := by linarith
  have hAsub : (x : ℂ) - (A : ℂ) = ((x - A : ℝ) : ℂ) := by push_cast; ring
  have hcsub : (x : ℂ) - (c : ℂ) = ((x - c : ℝ) : ℂ) := by push_cast; ring
  have h1sub : (x : ℂ) - (1 : ℂ) = ((x - 1 : ℝ) : ℂ) := by push_cast; ring
  have hm1sub : (x : ℂ) - (-1 : ℂ) = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
  have hreal : Real.sqrt (x - A) * Real.sqrt (x - c) *
      Real.sqrt (x - 1) * Real.sqrt (x + 1) = Real.sqrt (Q A c x) := by
    rw [sqrt_four_prod hA hc h1 hm1]
    congr 1
    dsimp [Q]
    ring
  have hcomplex : ((Real.sqrt (x - A) : ℝ) : ℂ) * ((Real.sqrt (x - c) : ℝ) : ℂ) *
      ((Real.sqrt (x - 1) : ℝ) : ℂ) * ((Real.sqrt (x + 1) : ℝ) : ℂ) =
      ((Real.sqrt (Q A c x) : ℝ) : ℂ) := by
    exact_mod_cast hreal
  dsimp [Y]
  rw [hAsub, hcsub, h1sub, hm1sub,
    complex_sqrt_ofReal_nonneg hA, complex_sqrt_ofReal_nonneg hc,
    complex_sqrt_ofReal_nonneg h1, complex_sqrt_ofReal_nonneg hm1]
  exact hcomplex

lemma Y_real_gap {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hxc : c < x) (hx1 : x < -1) :
    Y A c (x : ℂ) = -((Real.sqrt (Q A c x) : ℝ) : ℂ) := by
  have hAc' : A < -1 := lt_trans hAc hc1
  have hA : 0 ≤ x - A := by linarith
  have hc : 0 ≤ x - c := by linarith
  have hx1n : 0 ≤ 1 - x := by linarith
  have hm1n : 0 ≤ -1 - x := by linarith
  have hAsub : (x : ℂ) - (A : ℂ) = ((x - A : ℝ) : ℂ) := by push_cast; ring
  have hcsub : (x : ℂ) - (c : ℂ) = ((x - c : ℝ) : ℂ) := by push_cast; ring
  have h1sub : (x : ℂ) - (1 : ℂ) = ((x - 1 : ℝ) : ℂ) := by push_cast; ring
  have hm1sub : (x : ℂ) - (-1 : ℂ) = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
  have hsqrt1 : Complex.sqrt ((x - 1 : ℝ) : ℂ) =
      Complex.I * ((Real.sqrt (1 - x) : ℝ) : ℂ) := by
    have h := complex_sqrt_ofReal_nonpos (d := x - 1) (by linarith : x - 1 ≤ 0)
    have hneg : -(x - 1) = 1 - x := by ring
    rwa [hneg] at h
  have hsqrtm1 : Complex.sqrt ((x + 1 : ℝ) : ℂ) =
      Complex.I * ((Real.sqrt (-1 - x) : ℝ) : ℂ) := by
    have h := complex_sqrt_ofReal_nonpos (d := x + 1) (by linarith : x + 1 ≤ 0)
    have hneg : -(x + 1) = -1 - x := by ring
    rwa [hneg] at h
  have hprod : Real.sqrt (x - A) * Real.sqrt (x - c) *
      Real.sqrt (1 - x) * Real.sqrt (-1 - x) =
      Real.sqrt ((x - A) * (x - c) * (1 - x) * (-1 - x)) :=
    sqrt_four_prod hA hc hx1n hm1n
  have hprodQ : Real.sqrt (x - A) * Real.sqrt (x - c) *
      Real.sqrt (1 - x) * Real.sqrt (-1 - x) = Real.sqrt (Q A c x) := by
    rw [hprod]
    congr 1
    dsimp [Q]
    ring
  have hcomplex : ((Real.sqrt (x - A) : ℝ) : ℂ) * ((Real.sqrt (x - c) : ℝ) : ℂ) *
      ((Real.sqrt (1 - x) : ℝ) : ℂ) * ((Real.sqrt (-1 - x) : ℝ) : ℂ) =
      ((Real.sqrt (Q A c x) : ℝ) : ℂ) := by
    exact_mod_cast hprodQ
  dsimp [Y]
  rw [hAsub, hcsub, h1sub, hm1sub, complex_sqrt_ofReal_nonneg hA,
    complex_sqrt_ofReal_nonneg hc, hsqrt1, hsqrtm1]
  calc
    ((Real.sqrt (x - A) : ℝ) : ℂ) * ((Real.sqrt (x - c) : ℝ) : ℂ) *
        (Complex.I * ((Real.sqrt (1 - x) : ℝ) : ℂ)) *
        (Complex.I * ((Real.sqrt (-1 - x) : ℝ) : ℂ))
        = (Complex.I * Complex.I) *
            (((Real.sqrt (x - A) : ℝ) : ℂ) * ((Real.sqrt (x - c) : ℝ) : ℂ) *
              ((Real.sqrt (1 - x) : ℝ) : ℂ) * ((Real.sqrt (-1 - x) : ℝ) : ℂ)) := by ring
    _ = (-1) * ((Real.sqrt (Q A c x) : ℝ) : ℂ) := by
      rw [Complex.I_mul_I, hcomplex]
    _ = -((Real.sqrt (Q A c x) : ℝ) : ℂ) := by ring

lemma Fcomp_real_gt {A c x : ℝ} (hAc : A < c) (hc1 : c < -1) (hx : 1 < x) :
    Fcomp A c (x : ℂ) = (((x - c) / Real.sqrt (Q A c x) : ℝ) : ℂ) := by
  dsimp [Fcomp]
  rw [Y_real_gt hAc hc1 hx]
  have hnum : (x : ℂ) - (c : ℂ) = ((x - c : ℝ) : ℂ) := by push_cast; ring
  rw [hnum]
  push_cast
  ring

lemma Fcomp_real_gap {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hxc : c < x) (hx1 : x < -1) :
    Fcomp A c (x : ℂ) = (-((x - c) / Real.sqrt (Q A c x)) : ℝ) := by
  dsimp [Fcomp]
  rw [Y_real_gap hAc hc1 hxc hx1]
  have hnum : (x : ℂ) - (c : ℂ) = ((x - c : ℝ) : ℂ) := by push_cast; ring
  rw [hnum]
  push_cast
  ring

end CD005Cauchy
