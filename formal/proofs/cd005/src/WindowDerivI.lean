import WindowDerivS
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CD005Scalar

def dsgIth (c s θ : ℝ) : ℝ :=
  dAbar s * gIth c s θ /
    (2 * ((c + (-1 - c) * Real.sin θ ^ 2) - Abar s))

def dsgJth (c s θ : ℝ) : ℝ :=
  dAbar s * gJth c s θ /
      (2 * ((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s)) +
    dRbar s * (gJth c s θ *
      (1 / (2 * (Rbar s - 1)) +
        Real.sin θ ^ 2 / (2 * (1 + (Rbar s - 1) * Real.sin θ ^ 2 - c)) -
        Real.sin θ ^ 2 / (2 * ((1 + (Rbar s - 1) * Real.sin θ ^ 2) - Abar s)) -
        Real.sin θ ^ 2 / (2 * (2 + (Rbar s - 1) * Real.sin θ ^ 2))))

lemma gJ_deriv_identity (v L D E A' R' y cθ : ℝ)
    (hv : 0 < v) (hL : 0 < L) (hD : 0 < D) (hE : 0 < E) :
    ((2 * cθ * ((R' / (2 * Real.sqrt v)) * Real.sqrt L +
          Real.sqrt v * (R' * y / (2 * Real.sqrt L))) * Real.sqrt (D * E) -
        2 * cθ * (Real.sqrt v * Real.sqrt L) *
          (((R' * y - A') * E + D * (R' * y)) / (2 * Real.sqrt (D * E)))) /
      (Real.sqrt (D * E)) ^ 2)
    = A' * (2 * Real.sqrt v * cθ * Real.sqrt L / Real.sqrt (D * E)) / (2 * D) +
      R' * (2 * Real.sqrt v * cθ * Real.sqrt L / Real.sqrt (D * E)) *
        (1 / (2 * v) + y / (2 * L) - y / (2 * D) - y / (2 * E)) := by
  have hvn : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hLn : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hDEn : Real.sqrt (D * E) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hD hE)).ne'
  have hDEsq : (Real.sqrt (D * E)) ^ 2 = D * E := Real.sq_sqrt (mul_pos hD hE).le
  have hvsq : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv.le
  have hLsq : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL.le
  rw [hDEsq]
  field_simp [hvn, hLn, hDEn, hv.ne', hL.ne', hD.ne', hE.ne']
  ring_nf
  simp only [hDEsq, hvsq, hLsq]
  ring

lemma hasDerivAt_gIth_s (c s θ : ℝ) (hs : s ∈ Icc sLo sHi)
    (hA : Abar s < c) (hc : c < -1) :
    HasDerivAt (fun z : ℝ => gIth c z θ) (dsgIth c s θ) s := by
  set u : ℝ := -1 - c with hu
  set y : ℝ := Real.sin θ ^ 2 with hy
  set t : ℝ := c + u * y with ht
  set k : ℝ := 2 + u * Real.cos θ ^ 2 with hk
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hkpos : 0 < k := by rw [hk]; nlinarith [sq_nonneg (Real.cos θ)]
  have htApos : 0 < t - Abar s := by
    have hy0 : 0 ≤ u * y := by positivity
    rw [ht]; linarith
  have hQpos : 0 < (t - Abar s) * k := mul_pos htApos hkpos
  have hAder : HasDerivAt (fun z : ℝ => Abar z) (dAbar s) s := hasDerivAt_Abar_window hs
  have hlin : HasDerivAt (fun z : ℝ => (t - Abar z) * k) (dAbar s * (-k)) s := by
    have h := (((hAder.neg).const_add t).mul_const k)
    convert h using 1
    ring
  have hsqrt : HasDerivAt (fun z : ℝ => Real.sqrt ((t - Abar z) * k))
      ((-(dAbar s) * k) / (2 * Real.sqrt ((t - Abar s) * k))) s := by
    have h := hlin.sqrt (ne_of_gt hQpos)
    convert h using 1
    ring
  have hsqrtne : Real.sqrt ((t - Abar s) * k) ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
  have hinv : HasDerivAt (fun z : ℝ => (Real.sqrt ((t - Abar z) * k))⁻¹)
      (-((-(dAbar s) * k) / (2 * Real.sqrt ((t - Abar s) * k))) /
        (Real.sqrt ((t - Abar s) * k)) ^ 2) s :=
    hsqrt.inv hsqrtne
  have hconst := hinv.const_mul (2 * u * y)
  have hfun : (fun z : ℝ => gIth c z θ) =
      fun z : ℝ => (2 * u * y) * (Real.sqrt ((t - Abar z) * k))⁻¹ := by
    funext z
    unfold gIth
    rw [← hu]
    have harg : (t - Abar z) * k =
        ((c + u * Real.sin θ ^ 2) - Abar z) * (2 + u * Real.cos θ ^ 2) := by
      rw [ht, hk, hy]
    rw [harg]
    field_simp
    rw [hy]
  rw [hfun]
  convert hconst using 1
  unfold dsgIth
  have hgI : gIth c s θ = (2 * u * y) / Real.sqrt ((t - Abar s) * k) := by
    have := congrFun hfun s
    simpa [div_eq_mul_inv] using this
  rw [hgI]
  have hsq : (Real.sqrt ((t - Abar s) * k)) ^ 2 = (t - Abar s) * k :=
    Real.sq_sqrt hQpos.le
  rw [hsq]
  have hkne : k ≠ 0 := ne_of_gt hkpos
  have htAne : t - Abar s ≠ 0 := ne_of_gt htApos
  have hdenI : c + (-1 - c) * Real.sin θ ^ 2 - Abar s = t - Abar s := by
    rw [ht, hu, hy]
  rw [hdenI]
  field_simp [hsqrtne, hkne, htAne]

lemma hasDerivAt_gJth_s (c s θ : ℝ) (hs : s ∈ Icc sLo sHi)
    (hA : Abar s < c) (hc : c < -1) (hR : 1 < Rbar s) :
    HasDerivAt (fun z : ℝ => gJth c z θ) (dsgJth c s θ) s := by
  set y : ℝ := Real.sin θ ^ 2 with hy
  -- functions of the parameter z
  let vf : ℝ → ℝ := fun z => Rbar z - 1
  let Lf : ℝ → ℝ := fun z => 1 + (Rbar z - 1) * y - c
  let Df : ℝ → ℝ := fun z => 1 + (Rbar z - 1) * y - Abar z
  let Ef : ℝ → ℝ := fun z => 2 + (Rbar z - 1) * y
  have hRv : HasDerivAt Rbar (dRbar s) s := hasDerivAt_Rbar_window hs
  have hAv : HasDerivAt Abar (dAbar s) s := hasDerivAt_Abar_window hs
  have hvpos : 0 < Rbar s - 1 := by linarith
  have hLpos : 0 < Lf s := by
    dsimp [Lf]
    have hy0 : 0 ≤ (Rbar s - 1) * y := by positivity
    linarith
  have hDpos : 0 < Df s := by
    dsimp [Df]
    have hy0 : 0 ≤ (Rbar s - 1) * y := by positivity
    linarith
  have hEpos : 0 < Ef s := by
    dsimp [Ef]
    have hy0 : 0 ≤ (Rbar s - 1) * y := by positivity
    linarith
  have hde_pos : 0 < Df s * Ef s := mul_pos hDpos hEpos
  have hsqrtw : HasDerivAt (fun z => Real.sqrt (vf z))
      (dRbar s / (2 * Real.sqrt (vf s))) s := by
    have h := (hRv.sub_const 1).sqrt (ne_of_gt hvpos)
    simpa [vf] using h
  have hsqrtL : HasDerivAt (fun z => Real.sqrt (Lf z))
      ((dRbar s * y) / (2 * Real.sqrt (Lf s))) s := by
    have hL : HasDerivAt Lf (dRbar s * y) s := by
      have h : HasDerivAt (fun z => 1 + (Rbar z - 1) * y - c) (dRbar s * y) s := by
        have h1 := ((hRv.sub_const 1).mul_const y).const_add 1
        have h2 := h1.sub_const c
        convert h2 using 1
      simpa [Lf] using h
    have h := hL.sqrt (ne_of_gt hLpos)
    convert h using 1
  have hsqrtDE : HasDerivAt (fun z => Real.sqrt (Df z * Ef z))
      (((dRbar s * y - dAbar s) * Ef s + Df s * (dRbar s * y)) /
        (2 * Real.sqrt (Df s * Ef s))) s := by
    have hD : HasDerivAt Df (dRbar s * y - dAbar s) s := by
      have h1 := ((hRv.sub_const 1).mul_const y).const_add 1
      have h2 := h1.sub hAv
      convert h2 using 1 <;> try (funext z; dsimp [Df]; ring)
    have hE : HasDerivAt Ef (dRbar s * y) s := by
      have h1 := ((hRv.sub_const 1).mul_const y).const_add 2
      convert h1 using 1 <;> try (funext z; dsimp [Ef]; ring)
    have h := (hD.mul hE).sqrt (ne_of_gt hde_pos)
    convert h using 1
  -- build gJth as a product
  have hprod := by
    have h1 := hsqrtw.mul hsqrtL
    have h2 := h1.const_mul (2 * Real.cos θ)
    have h := h2.div hsqrtDE (ne_of_gt (Real.sqrt_pos.mpr hde_pos))
    convert h using 1
  have hfun : (fun z : ℝ => gJth c z θ) =
      fun z : ℝ => 2 * Real.cos θ * (Real.sqrt (vf z) * Real.sqrt (Lf z)) /
        Real.sqrt (Df z * Ef z) := by
    funext z
    unfold gJth
    dsimp [vf, Lf, Df, Ef]
    rw [← hy]
    ring_nf
  change HasDerivAt (fun z : ℝ => 2 * Real.cos θ * (Real.sqrt (vf z) * Real.sqrt (Lf z)) /
    Real.sqrt (Df z * Ef z)) _ s at hprod
  simp only [Pi.mul_apply] at hprod
  rw [← hfun] at hprod
  refine hprod.congr_deriv ?_
  have hid := gJ_deriv_identity (v := Rbar s - 1)
    (L := 1 + (Rbar s - 1) * y - c) (D := 1 + (Rbar s - 1) * y - Abar s)
    (E := 2 + (Rbar s - 1) * y) (A' := dAbar s) (R' := dRbar s) (y := y)
    (cθ := Real.cos θ) hvpos hLpos hDpos hEpos
  simp only [dsgJth, gJth, vf, Lf, Df, Ef, hy] at hid ⊢
  rw [hid]
  ring_nf

end CD005Scalar
