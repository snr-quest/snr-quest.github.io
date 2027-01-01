import Probe3l
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory Complex
open scoped Topology NNReal ENNReal
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

def HfunC (y : ℂ) : ℂ := Ffun (gfun y)

lemma gfun_ofReal_eq {y : ℝ} (hy : |y| < 2) : gfun (y : ℂ) = ((gReal y) : ℂ) := by
  have hnorm : ‖(y : ℂ)‖ < 2 := by simpa [Complex.norm_real] using hy
  rw [gfun_apply hnorm]
  rw [gReal, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp [gC, Complex.ofReal_pow, Complex.ofReal_mul]

lemma QserC_ofReal (u : ℝ) : QserC (u : ℂ) = ((Qser u) : ℂ) := by
  calc QserC (u : ℂ) = ∑' j : ℕ, (qCoeff j : ℂ) * (u : ℂ) ^ j :=
        (QserC_hasSum (u : ℂ)).tsum_eq.symm
    _ = ∑' j : ℕ, ((qCoeff j * u ^ j : ℝ) : ℂ) := by
        apply tsum_congr; intro j; push_cast; ring
    _ = ((∑' j : ℕ, qCoeff j * u ^ j : ℝ) : ℂ) := (Complex.ofReal_tsum _).symm
    _ = ((Qser u) : ℂ) := rfl

def aReal (u : ℝ) : ℝ := ∑' k : ℕ, aR k * u ^ k

lemma Afun_ofReal (u : ℝ) : Afun (u : ℂ) = ((aReal u) : ℂ) := by
  calc Afun (u : ℂ) = ∑' k : ℕ, aCoef k * (u : ℂ) ^ k :=
        (Afun_hasSum (u : ℂ)).tsum_eq.symm
    _ = ∑' k : ℕ, ((aR k * u ^ k : ℝ) : ℂ) := by
        apply tsum_congr; intro k; simp [aCoef, Complex.ofReal_pow, Complex.ofReal_mul]
    _ = ((∑' k : ℕ, aR k * u ^ k : ℝ) : ℂ) := (Complex.ofReal_tsum _).symm
    _ = ((aReal u) : ℂ) := rfl

lemma aReal_eq {w : ℝ} (hw : w ≠ 0) : aReal (w ^ 2) = (1 - Real.cos w) / w ^ 2 := by
  have hcos := Real.hasSum_cos w
  have hsplit := (hasSum_nat_add_iff' (f := fun n : ℕ =>
      (-1 : ℝ) ^ n * w ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) (g := Real.cos w) 1).mpr hcos
  have hsum1 : ∑ i ∈ Finset.range 1,
      (-1 : ℝ) ^ i * w ^ (2 * i) / (Nat.factorial (2 * i) : ℝ) = 1 := by
    norm_num [Nat.factorial]
  rw [hsum1] at hsplit
  have hneg : HasSum (fun n : ℕ => -((-1 : ℝ) ^ (n + 1) * w ^ (2 * (n + 1)) /
      (Nat.factorial (2 * (n + 1)) : ℝ))) (1 - Real.cos w) := by
    have h := hsplit.neg
    have h1 : -(Real.cos w - 1) = 1 - Real.cos w := by ring
    rw [h1] at h
    exact h
  have hmul := hneg.mul_right ((w ^ 2)⁻¹)
  have hterm : (fun n : ℕ => -((-1 : ℝ) ^ (n + 1) * w ^ (2 * (n + 1)) /
      (Nat.factorial (2 * (n + 1)) : ℝ)) * (w ^ 2)⁻¹) =
      fun n : ℕ => aR n * (w ^ 2) ^ n := by
    ext n
    unfold aR
    have hsign : -((-1 : ℝ) ^ (n + 1)) = (-1 : ℝ) ^ n := by
      rw [pow_succ]; ring
    have hpow : w ^ (2 * (n + 1)) = w ^ 2 * (w ^ 2) ^ n := by
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add, pow_mul]
    rw [hpow]
    field_simp [hw]
    ring
  have hsumval : (1 - Real.cos w) * (w ^ 2)⁻¹ =
      (1 - Real.cos w) / w ^ 2 := by rw [div_eq_mul_inv]
  -- hmul has sum (1-cos w)*inv
  have hmul' : HasSum (fun n : ℕ => aR n * (w ^ 2) ^ n) ((1 - Real.cos w) / w ^ 2) := by
    rw [← hsumval, ← hterm]
    exact hmul
  unfold aReal
  exact hmul'.tsum_eq

lemma Ffun_arccos {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    Ffun (gfun (y : ℂ)) = ((y / q (Real.arccos (1 - y))) : ℂ) := by
  have hyabs : |y| < 2 := by rw [abs_of_pos hy0]; linarith
  have hg : gfun (y : ℂ) = (((Real.arccos (1 - y)) ^ 2 : ℝ) : ℂ) := by
    rw [gfun_ofReal_eq hyabs]
    congr 1
    rw [gReal_eq_phi hy0 hy2]
    rfl
  rw [hg]
  set w : ℝ := Real.arccos (1 - y) with hwdef
  have hwpos : 0 < w := Real.arccos_pos.mpr (by linarith)
  have hwne : w ≠ 0 := hwpos.ne'
  have hule : |w ^ 2| ≤ 20 := by
    rw [abs_of_nonneg (sq_nonneg w)]
    have hwle : w ≤ π := Real.arccos_le_pi _
    have hp4 : π ≤ 4 := Real.pi_le_four
    nlinarith [Real.pi_pos, sq_nonneg w]
  have hcosw : Real.cos w = 1 - y := by
    simp only [w]
    exact Real.cos_arccos (by linarith [hy2]) (by linarith [hy0])
  have hqne : q w ≠ 0 := (q_pos hwpos).ne'
  have hqserne : Qser (w ^ 2) ≠ 0 := (Qser_pos hule).ne'
  change Afun ((w ^ 2 : ℝ) : ℂ) / QserC ((w ^ 2 : ℝ) : ℂ) = ((y / q w) : ℂ)
  rw [Afun_ofReal (w ^ 2), QserC_ofReal (w ^ 2), ← Complex.ofReal_div, ← Complex.ofReal_div]
  have hreal : aReal (w ^ 2) / Qser (w ^ 2) = y / q w := by
    rw [aReal_eq hwne, q_eq_sq_mul_Qser hwne]
    have hycos : y = 1 - Real.cos w := by linarith
    rw [hycos]
    have hw2ne : w ^ 2 ≠ 0 := pow_ne_zero 2 hwne
    field_simp [hwne, hw2ne, hqserne]
  rw [hreal]

end CD005Envelope
