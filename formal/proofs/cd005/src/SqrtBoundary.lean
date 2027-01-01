import SqrtComplex
import CondenserJump
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Sqrt
open CD005Condenser

/-- Upper half-plane boundary limit of the principal complex square root at any
real point `d`: approaching `d` vertically from `Im > 0` gives the principal
value `Complex.sqrt (d : ℂ)` (including the `+i√|d|` branch at `d < 0`). -/
lemma tendsto_complex_sqrt_upper (d : ℝ) :
    Tendsto (fun ε : ℝ => Complex.sqrt ((d : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.sqrt (d : ℂ))) := by
  let w : ℝ → ℂ := fun ε => (d : ℂ) + (ε : ℂ) * Complex.I
  have hwcont : Continuous w := by
    dsimp [w]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (d : ℂ)) := by
    have h0 : Tendsto w (𝓝 (0 : ℝ)) (𝓝 (d : ℂ)) := by
      have := hwcont.continuousAt (x := (0 : ℝ))
      simpa [w] using this.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hnorm : Tendsto (fun ε : ℝ => ‖w ε‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖(d : ℂ)‖) :=
    hw.norm
  have hnormR : Tendsto (fun ε : ℝ => ‖w ε‖) (𝓝[>] (0 : ℝ)) (𝓝 |d|) := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm
  have ha : Tendsto (fun ε : ℝ => (‖w ε‖ + d) / 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((|d| + d) / 2)) := by
    simpa using (hnormR.add tendsto_const_nhds).div_const 2
  have hb : Tendsto (fun ε : ℝ => (‖w ε‖ - d) / 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((|d| - d) / 2)) := by
    simpa using (hnormR.sub tendsto_const_nhds).div_const 2
  have hsa : Tendsto (fun ε : ℝ => Real.sqrt ((‖w ε‖ + d) / 2)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt ((|d| + d) / 2))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp ha
  have hsb : Tendsto (fun ε : ℝ => Real.sqrt ((‖w ε‖ - d) / 2)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt ((|d| - d) / 2))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hb
  have hsaC : Tendsto (fun ε : ℝ => ((Real.sqrt ((‖w ε‖ + d) / 2) : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.sqrt ((|d| + d) / 2) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hsa)
  have hsbC : Tendsto (fun ε : ℝ => ((Real.sqrt ((‖w ε‖ - d) / 2) : ℝ) : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.sqrt ((|d| - d) / 2) : ℝ) : ℂ) * Complex.I)) :=
    hsbC_aux hsb
  have hlim : Tendsto (fun ε : ℝ =>
      ((Real.sqrt ((‖w ε‖ + d) / 2) : ℝ) : ℂ) +
        ((Real.sqrt ((‖w ε‖ - d) / 2) : ℝ) : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.sqrt ((|d| + d) / 2) : ℝ) : ℂ) +
        ((Real.sqrt ((|d| - d) / 2) : ℝ) : ℂ) * Complex.I)) :=
    hsaC.add hsbC
  -- Rewrite `Complex.sqrt (w ε)` using the explicit formula and `w.im = ε > 0`.
  have hsqrt_event : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Complex.sqrt (w ε) =
        ((Real.sqrt ((‖w ε‖ + d) / 2) : ℝ) : ℂ) +
          ((Real.sqrt ((‖w ε‖ - d) / 2) : ℝ) : ℂ) * Complex.I := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hre : (w ε).re = d := by simp [w]
    have him : (w ε).im = ε := by simp [w]
    have hpos : 0 ≤ (w ε).im := by rw [him]; exact hε.le
    rw [Complex.sqrt_eq_real_add_ite]
    simp only [hre]
    rw [ite_eq_left hpos]
    norm_num
  have htarget : Complex.sqrt (d : ℂ) =
      ((Real.sqrt ((|d| + d) / 2) : ℝ) : ℂ) +
        ((Real.sqrt ((|d| - d) / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sqrt_eq_real_add_ite]
    have hnormd : ‖(d : ℂ)‖ = |d| := by simp [Complex.norm_real, Real.norm_eq_abs]
    have him0 : (d : ℂ).im = 0 := by simp
    have hre0 : (d : ℂ).re = d := by simp
    rw [hnormd, hre0, him0]
    simp
  rw [htarget]
  exact hlim.congr' (Filter.EventuallyEq.symm hsqrt_event)
where
  hsbC_aux {f : ℝ → ℝ} {L : ℝ}
      (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L)) :
      Tendsto (fun ε : ℝ => ((f ε : ℝ) : ℂ) * Complex.I)
        (𝓝[>] (0 : ℝ)) (𝓝 (((L : ℝ) : ℂ) * Complex.I)) := by
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hf).mul tendsto_const_nhds


/-- Principal square root of a nonnegative real is the real square root. -/
lemma complex_sqrt_ofReal_nonneg {d : ℝ} (hd : 0 ≤ d) :
    Complex.sqrt (d : ℂ) = ((Real.sqrt d : ℝ) : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  have hnorm : ‖(d : ℂ)‖ = d := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
  have hre : (d : ℂ).re = d := by simp
  have him : (d : ℂ).im = 0 := by simp
  rw [hnorm, hre, him]
  have h1 : (d + d) / 2 = d := by ring
  have h2 : (d - d) / 2 = 0 := by ring
  rw [h1, h2]
  simp

/-- Principal square root of a nonpositive real is `+i` times the real square
root of its negative. -/
lemma complex_sqrt_ofReal_nonpos {d : ℝ} (hd : d ≤ 0) :
    Complex.sqrt (d : ℂ) = Complex.I * ((Real.sqrt (-d) : ℝ) : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  have hnorm : ‖(d : ℂ)‖ = -d := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hd]
  have hre : (d : ℂ).re = d := by simp
  have him : (d : ℂ).im = 0 := by simp
  rw [hnorm, hre, him]
  have h1 : (-d + d) / 2 = 0 := by ring
  have h2 : (-d - d) / 2 = -d := by ring
  rw [h1, h2]
  simp
  ring

/-- Principal (`Im ≥ 0`) boundary value of `Y` on the real axis. -/
def Yplus (A c x : ℝ) : ℂ :=
  Complex.sqrt ((x - A : ℝ) : ℂ) * Complex.sqrt ((x - c : ℝ) : ℂ) *
    Complex.sqrt ((x - 1 : ℝ) : ℂ) * Complex.sqrt ((x + 1 : ℝ) : ℂ)

lemma tendsto_Y_upper (A c x : ℝ) :
    Tendsto (fun ε : ℝ => Y A c ((x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Yplus A c x)) := by
  let fA : ℝ → ℂ := fun ε => Complex.sqrt (((x - A : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
  let fc : ℝ → ℂ := fun ε => Complex.sqrt (((x - c : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
  let f1 : ℝ → ℂ := fun ε => Complex.sqrt (((x - 1 : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
  let fm1 : ℝ → ℂ := fun ε => Complex.sqrt (((x + 1 : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
  have hA' : Tendsto fA (𝓝[>] (0 : ℝ)) (𝓝 (Complex.sqrt (((x - A : ℝ) : ℂ)))) :=
    tendsto_complex_sqrt_upper (x - A)
  have hc' : Tendsto fc (𝓝[>] (0 : ℝ)) (𝓝 (Complex.sqrt (((x - c : ℝ) : ℂ)))) :=
    tendsto_complex_sqrt_upper (x - c)
  have h1' : Tendsto f1 (𝓝[>] (0 : ℝ)) (𝓝 (Complex.sqrt (((x - 1 : ℝ) : ℂ)))) :=
    tendsto_complex_sqrt_upper (x - 1)
  have hm1' : Tendsto fm1 (𝓝[>] (0 : ℝ)) (𝓝 (Complex.sqrt (((x + 1 : ℝ) : ℂ)))) :=
    tendsto_complex_sqrt_upper (x + 1)
  have hprod : Tendsto (fun ε : ℝ => fA ε * fc ε * f1 ε * fm1 ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (Yplus A c x)) := by
    dsimp [Yplus]
    exact ((hA'.mul hc').mul h1').mul hm1'
  -- Identify `Y A c (x + ε i)` with the four-factor expression.
  have heq : ∀ ε : ℝ, Y A c ((x : ℂ) + (ε : ℂ) * Complex.I) =
      fA ε * fc ε * f1 ε * fm1 ε := by
    intro ε
    have hAe : ((x : ℂ) + (ε : ℂ) * Complex.I) - (A : ℂ) =
        (((x - A : ℝ) : ℂ) + (ε : ℂ) * Complex.I) := by push_cast; ring
    have hce : ((x : ℂ) + (ε : ℂ) * Complex.I) - (c : ℂ) =
        (((x - c : ℝ) : ℂ) + (ε : ℂ) * Complex.I) := by push_cast; ring
    have h1e : ((x : ℂ) + (ε : ℂ) * Complex.I) - (1 : ℂ) =
        (((x - 1 : ℝ) : ℂ) + (ε : ℂ) * Complex.I) := by push_cast; ring
    have hm1e : ((x : ℂ) + (ε : ℂ) * Complex.I) - (-1 : ℂ) =
        (((x + 1 : ℝ) : ℂ) + (ε : ℂ) * Complex.I) := by push_cast; ring
    dsimp [Y, fA, fc, f1, fm1]
    rw [hAe, hce, h1e, hm1e]
  exact hprod.congr' (Filter.Eventually.of_forall (fun ε => (heq ε).symm))

/-- On the two plates, the principal boundary value `Yplus` is exactly the
algebraic `yUpper` used in the Plemelj jump formula. -/
theorem Yplus_eq_yUpper_on_plates {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hpl : (A < x ∧ x < c) ∨ (-1 < x ∧ x < 1)) :
    Yplus A c x = yUpper A c x := by
  rcases hpl with ⟨hAx, hxc⟩ | ⟨h1x, hx1⟩
  · -- left plate [A,c]: three negative factors
    have hxA : 0 ≤ x - A := by linarith
    have hcx : 0 ≤ c - x := by linarith
    have hx1' : 0 ≤ 1 - x := by linarith
    have hmx1 : 0 ≤ -1 - x := by linarith
    have h1 : x - c ≤ 0 := by linarith
    have h2 : x - 1 ≤ 0 := by linarith
    have h3 : x + 1 ≤ 0 := by linarith
    have hAeq : Complex.sqrt ((x - A : ℝ) : ℂ) = ((Real.sqrt (x - A) : ℝ) : ℂ) :=
      complex_sqrt_ofReal_nonneg hxA
    have hceq : Complex.sqrt ((x - c : ℝ) : ℂ) =
        Complex.I * ((Real.sqrt (c - x) : ℝ) : ℂ) := by
      have := complex_sqrt_ofReal_nonpos h1
      have hsub : -(x - c) = c - x := by ring
      simpa [hsub] using this
    have h1eq : Complex.sqrt ((x - 1 : ℝ) : ℂ) =
        Complex.I * ((Real.sqrt (1 - x) : ℝ) : ℂ) := by
      have := complex_sqrt_ofReal_nonpos h2
      have hsub : -(x - 1) = 1 - x := by ring
      simpa [hsub] using this
    have h3eq : Complex.sqrt ((x + 1 : ℝ) : ℂ) =
        Complex.I * ((Real.sqrt (-1 - x) : ℝ) : ℂ) := by
      have := complex_sqrt_ofReal_nonpos h3
      have hsub : -(x + 1) = -1 - x := by ring
      simpa [hsub] using this
    have hQneg : Q A c x < 0 := Q_neg_on_left_plate hAc hc1 hAx hxc
    have hnegQ : 0 < -Q A c x := by linarith
    have hprod : Real.sqrt (x - A) * Real.sqrt (c - x) *
        Real.sqrt (1 - x) * Real.sqrt (-1 - x) = Real.sqrt (-Q A c x) := by
      have hnon : 0 ≤ (x - A) * (c - x) * (1 - x) * (-1 - x) := by positivity
      rw [show -Q A c x = (x - A) * (c - x) * (1 - x) * (-1 - x) by
        dsimp [Q]; ring]
      rw [Real.sqrt_mul (by positivity)]
      rw [Real.sqrt_mul (by positivity)]
      rw [Real.sqrt_mul hxA]
    have hsign : ¬ c < x := by linarith
    dsimp [Yplus, yUpper]
    simp only [hsign, ite_false]
    rw [hAeq, hceq, h1eq, h3eq]
    have hI3 : Complex.I * Complex.I * Complex.I = -Complex.I := by
      rw [show Complex.I * Complex.I = -1 by exact Complex.I_mul_I]; ring
    calc
      ((Real.sqrt (x - A) : ℝ) : ℂ) *
            (Complex.I * ((Real.sqrt (c - x) : ℝ) : ℂ)) *
            (Complex.I * ((Real.sqrt (1 - x) : ℝ) : ℂ)) *
            (Complex.I * ((Real.sqrt (-1 - x) : ℝ) : ℂ))
          = (Complex.I * Complex.I * Complex.I) *
              ((((Real.sqrt (x - A) * Real.sqrt (c - x)) *
                Real.sqrt (1 - x)) * Real.sqrt (-1 - x) : ℝ) : ℂ) := by
            push_cast; ring
      _ = (-Complex.I) * ((Real.sqrt (-Q A c x) : ℝ) : ℂ) := by
            rw [hprod, hI3]
      _ = -1 * Complex.I * ((Real.sqrt (-Q A c x) : ℝ) : ℂ) := by ring
  · -- right plate [-1,1]: exactly one negative factor (x-1)
    have hxA : 0 ≤ x - A := by linarith
    have hxc' : 0 ≤ x - c := by linarith
    have hx1' : 0 ≤ 1 - x := by linarith
    have hm : 0 ≤ x + 1 := by linarith
    have h1 : x - 1 ≤ 0 := by linarith
    have hAeq : Complex.sqrt ((x - A : ℝ) : ℂ) = ((Real.sqrt (x - A) : ℝ) : ℂ) :=
      complex_sqrt_ofReal_nonneg hxA
    have hceq : Complex.sqrt ((x - c : ℝ) : ℂ) = ((Real.sqrt (x - c) : ℝ) : ℂ) :=
      complex_sqrt_ofReal_nonneg hxc'
    have h1eq : Complex.sqrt ((x - 1 : ℝ) : ℂ) =
        Complex.I * ((Real.sqrt (1 - x) : ℝ) : ℂ) := by
      have := complex_sqrt_ofReal_nonpos h1
      have hsub : -(x - 1) = 1 - x := by ring
      simpa [hsub] using this
    have hm1eq : Complex.sqrt ((x + 1 : ℝ) : ℂ) = ((Real.sqrt (x + 1) : ℝ) : ℂ) :=
      complex_sqrt_ofReal_nonneg hm
    have hQneg : Q A c x < 0 := Q_neg_on_right_plate hAc hc1 h1x hx1
    have hnegQ : 0 < -Q A c x := by linarith
    have hprod : Real.sqrt (x - A) * Real.sqrt (x - c) *
        Real.sqrt (1 - x) * Real.sqrt (x + 1) = Real.sqrt (-Q A c x) := by
      have hnon : 0 ≤ (x - A) * (x - c) * (1 - x) * (x + 1) := by positivity
      rw [show -Q A c x = (x - A) * (x - c) * (1 - x) * (x + 1) by
        dsimp [Q]; ring]
      rw [Real.sqrt_mul (by positivity)]
      rw [Real.sqrt_mul (by positivity)]
      rw [Real.sqrt_mul hxA]
    have hsign : c < x := by linarith
    dsimp [Yplus, yUpper]
    simp only [hsign, ite_true]
    rw [hAeq, hceq, h1eq, hm1eq, ← hprod]
    push_cast
    ring


/-- Boundary limit of the algebraic Cauchy kernel `F(z)=(z-c)/Y(z)` from the
upper half-plane on the two plates. -/
theorem tendsto_F_upper {A c x : ℝ} (hAc : A < c) (hc1 : c < -1)
    (hpl : (A < x ∧ x < c) ∨ (-1 < x ∧ x < 1)) :
    Tendsto (fun ε : ℝ =>
        (((x : ℂ) + (ε : ℂ) * Complex.I) - (c : ℂ)) /
          Y A c ((x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Fupper A c x)) := by
  have hnum : Tendsto (fun ε : ℝ =>
      ((x : ℂ) + (ε : ℂ) * Complex.I) - (c : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (((x - c : ℝ) : ℂ))) := by
    have hcont : Continuous (fun ε : ℝ => ((x : ℂ) + (ε : ℂ) * Complex.I) - (c : ℂ)) := by
      exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const
    have h0 : Tendsto (fun ε : ℝ => ((x : ℂ) + (ε : ℂ) * Complex.I) - (c : ℂ))
        (𝓝 (0 : ℝ)) (𝓝 (((x : ℂ) - (c : ℂ)))) := by
      simpa using hcont.tendsto 0
    have hEq : ((x : ℂ) - (c : ℂ)) = (((x - c : ℝ) : ℂ)) := by push_cast; ring
    rw [hEq] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun ε : ℝ => Y A c ((x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (yUpper A c x)) := by
    have hY := tendsto_Y_upper A c x
    rw [Yplus_eq_yUpper_on_plates hAc hc1 hpl] at hY
    exact hY
  have hne : yUpper A c x ≠ 0 := yUpper_ne_zero hAc hc1 hpl
  have hdiv := hnum.div hden hne
  have hlim : ((x - c : ℝ) : ℂ) / yUpper A c x = Fupper A c x := rfl
  rwa [hlim] at hdiv


end CD005Sqrt

#print axioms CD005Sqrt.tendsto_complex_sqrt_upper
#print axioms CD005Sqrt.tendsto_Y_upper
#print axioms CD005Sqrt.Yplus_eq_yUpper_on_plates
#print axioms CD005Sqrt.tendsto_F_upper
