import EnvelopeTransport
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope

namespace CD005Envelope

/-!
# Series factorization of the actual cosine target

The kernel `q w = 1 - sin(w/32)/(w/32)` has the exact even factorization
`q w = w^2 * Q(w^2)` with `Q(u) = ∑ (-1)^j u^j / (32^(2j+2) (2j+3)!)`.
On the compact range `|u| ≤ 20` the series for `Q` is absolutely and
uniformly dominated by a geometric series, `Q` is positive with explicit
rational bounds, and the cover numerator `H(w) = (1 - cos w)/q w` extends
continuously to `w = 0` with the value `3072` and satisfies explicit global
bounds.
-/

/-- Coefficients of the even power series `Q` with `q w = w^2 Q(w^2)`. -/
def qCoeff (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j /
    ((32 : ℝ) ^ (2 * j + 2) * (Nat.factorial (2 * j + 3) : ℝ))

/-- The entire function `Q(u) = q(w)/w^2` evaluated at `u = w^2`. -/
def Qser (u : ℝ) : ℝ := ∑' j : ℕ, qCoeff j * u ^ j

lemma abs_qCoeff_le (j : ℕ) : |qCoeff j| ≤ (1 / 1024 : ℝ) ^ (j + 1) := by
  unfold qCoeff
  have hfac : (1 : ℝ) ≤ (Nat.factorial (2 * j + 3) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * j + 3)
  have hpow : (32 : ℝ) ^ (2 * j + 2) = 1024 ^ (j + 1) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]
    norm_num
  have hnum : |((-1 : ℝ) ^ j)| = 1 := by simp
  rw [abs_div, hnum, abs_of_pos (by positivity : (0 : ℝ) <
      (32 : ℝ) ^ (2 * j + 2) * (Nat.factorial (2 * j + 3) : ℝ)), hpow]
  have hden1 : (0 : ℝ) < (1024 : ℝ) ^ (j + 1) := by positivity
  have hden2 : (0 : ℝ) < (1024 : ℝ) ^ (j + 1) *
      (Nat.factorial (2 * j + 3) : ℝ) := mul_pos hden1 (by linarith)
  calc (1 : ℝ) / ((1024 : ℝ) ^ (j + 1) * (Nat.factorial (2 * j + 3) : ℝ))
      ≤ 1 / (1024 : ℝ) ^ (j + 1) := by
        apply one_div_le_one_div_of_le hden1
        exact le_mul_of_one_le_right hden1.le hfac
    _ = (1 / 1024 : ℝ) ^ (j + 1) := by rw [one_div_pow]

lemma summable_abs_qTerm {u : ℝ} (hu : |u| ≤ 20) :
    Summable (fun j : ℕ => |qCoeff j * u ^ j|) := by
  have hgeom : Summable (fun j : ℕ => (1 / 1024 : ℝ) * (|u| / 1024) ^ j) := by
    have hr : |u| / 1024 < 1 := by nlinarith [abs_nonneg u]
    exact (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  apply Summable.of_nonneg_of_le (fun j => abs_nonneg _) ?_ hgeom
  intro j
  rw [abs_mul, abs_pow]
  calc |qCoeff j| * |u| ^ j ≤ (1 / 1024 : ℝ) ^ (j + 1) * |u| ^ j := by
        exact mul_le_mul_of_nonneg_right (abs_qCoeff_le j) (pow_nonneg (abs_nonneg u) j)
    _ = (1 / 1024 : ℝ) * (|u| / 1024) ^ j := by
        rw [pow_succ, div_pow, div_pow]
        simp only [one_pow, one_div]
        field_simp

lemma hasSum_Qser {u : ℝ} (hu : |u| ≤ 20) :
    HasSum (fun j : ℕ => qCoeff j * u ^ j) (Qser u) :=
  (Summable.of_abs (summable_abs_qTerm hu)).hasSum

lemma geom_majorant_step (u : ℝ) (j : ℕ) :
    (1 / 1024 : ℝ) ^ (j + 1) * |u| ^ j =
      (1 / 1024 : ℝ) * (|u| / 1024) ^ j := by
  rw [pow_succ, div_pow, div_pow]
  simp only [one_pow, one_div]
  field_simp

lemma geom_shift (u : ℝ) (j N : ℕ) :
    (1 / 1024 : ℝ) * (|u| / 1024) ^ (j + N) =
      ((1 / 1024 : ℝ) * (|u| / 1024) ^ N) * (|u| / 1024) ^ j := by
  rw [pow_add]
  ring

lemma Qser_abs_tail_le (N : ℕ) {u : ℝ} (hu : |u| ≤ 20) :
    |Qser u - ∑ j ∈ Finset.range N, qCoeff j * u ^ j| ≤
      (1 / 1024 : ℝ) * (|u| / 1024) ^ N / (1 - |u| / 1024) := by
  have hru : |u| / 1024 < 1 := by nlinarith [abs_nonneg u]
  have hsum := hasSum_Qser hu
  have hsplit : HasSum (fun j : ℕ => qCoeff (j + N) * u ^ (j + N))
      (Qser u - ∑ j ∈ Finset.range N, qCoeff j * u ^ j) := by
    have h' := (hasSum_nat_add_iff' (f := fun j => qCoeff j * u ^ j)
      (g := Qser u) N).mpr hsum
    simpa using h'
  have hgeom0 : Summable (fun j : ℕ => (|u| / 1024) ^ j) :=
    summable_geometric_of_lt_one (by positivity) hru
  have hgeom : Summable (fun j : ℕ => (1 / 1024 : ℝ) * (|u| / 1024) ^ (j + N)) := by
    have h2 := hgeom0.mul_left ((1 / 1024 : ℝ) * (|u| / 1024) ^ N)
    convert h2 using 1
    ext j
    exact geom_shift u j N
  have hbound : ∀ j : ℕ, |qCoeff (j + N) * u ^ (j + N)| ≤
      (1 / 1024 : ℝ) * (|u| / 1024) ^ (j + N) := by
    intro j
    rw [abs_mul, abs_pow]
    calc |qCoeff (j + N)| * |u| ^ (j + N)
        ≤ (1 / 1024 : ℝ) ^ (j + N + 1) * |u| ^ (j + N) :=
          mul_le_mul_of_nonneg_right (abs_qCoeff_le _) (pow_nonneg (abs_nonneg u) _)
      _ = (1 / 1024 : ℝ) * (|u| / 1024) ^ (j + N) := geom_majorant_step u (j + N)
  have habs_sum : Summable (fun j : ℕ => |qCoeff (j + N) * u ^ (j + N)|) := by
    exact Summable.of_nonneg_of_le (fun j => abs_nonneg _) hbound hgeom
  have hnorm : |Qser u - ∑ j ∈ Finset.range N, qCoeff j * u ^ j| ≤
      ∑' j : ℕ, |qCoeff (j + N) * u ^ (j + N)| := by
    have hpartial : ∀ n : ℕ,
        |∑ j ∈ Finset.range n, qCoeff (j + N) * u ^ (j + N)| ≤
          ∑' j : ℕ, |qCoeff (j + N) * u ^ (j + N)| := by
      intro n
      calc |∑ j ∈ Finset.range n, qCoeff (j + N) * u ^ (j + N)|
          ≤ ∑ j ∈ Finset.range n, |qCoeff (j + N) * u ^ (j + N)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑' j : ℕ, |qCoeff (j + N) * u ^ (j + N)| :=
            habs_sum.sum_le_tsum (Finset.range n) (fun j _ => abs_nonneg _)
    have htend := (hsplit.tendsto_sum_nat).abs
    exact le_of_tendsto htend (Filter.Eventually.of_forall hpartial)
  have htsum_le : ∑' j : ℕ, |qCoeff (j + N) * u ^ (j + N)| ≤
      ∑' j : ℕ, (1 / 1024 : ℝ) * (|u| / 1024) ^ (j + N) :=
    habs_sum.tsum_le_tsum hbound hgeom
  have htsum_eq : ∑' j : ℕ, (1 / 1024 : ℝ) * (|u| / 1024) ^ (j + N) =
      (1 / 1024 : ℝ) * (|u| / 1024) ^ N / (1 - |u| / 1024) := by
    have hcongr : (fun j : ℕ => (1 / 1024 : ℝ) * (|u| / 1024) ^ (j + N)) =
        fun j : ℕ => ((1 / 1024 : ℝ) * (|u| / 1024) ^ N) * (|u| / 1024) ^ j := by
      ext j
      exact geom_shift u j N
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hru]
    rw [div_eq_mul_inv]
    ring
  exact hnorm.trans (htsum_le.trans htsum_eq.le)

lemma Qser_tail_aux {u : ℝ} (hu : |u| ≤ 20) :
    (1 / 1024 : ℝ) * (|u| / 1024) / (1 - |u| / 1024) ≤ 5 / 257024 := by
  have hr20 : |u| / 1024 ≤ 20 / 1024 := by nlinarith [abs_nonneg u]
  have hden : 0 < 1 - |u| / 1024 := by nlinarith [abs_nonneg u]
  rw [div_le_iff₀ hden]
  nlinarith [abs_nonneg u]

lemma Qser_sub_const_le {u : ℝ} (hu : |u| ≤ 20) :
    |Qser u - 1 / 6144| ≤ 5 / 257024 := by
  have h := Qser_abs_tail_le 1 hu
  have hq0 : qCoeff 0 = 1 / 6144 := by
    norm_num [qCoeff, Nat.factorial]
  have hsum1 : ∑ j ∈ Finset.range 1, qCoeff j * u ^ j = 1 / 6144 := by
    simp [hq0]
  rw [hsum1] at h
  rw [show (1 / 1024 : ℝ) * (|u| / 1024) ^ 1 / (1 - |u| / 1024) =
      (1 / 1024 : ℝ) * (|u| / 1024) / (1 - |u| / 1024) by rw [pow_one]] at h
  exact h.trans (Qser_tail_aux hu)

lemma Qser_bounds {u : ℝ} (hu : |u| ≤ 20) :
    1 / 7000 ≤ Qser u ∧ Qser u ≤ 1 / 5000 := by
  have h := Qser_sub_const_le hu
  rw [abs_le] at h
  constructor <;> linarith

lemma Qser_pos {u : ℝ} (hu : |u| ≤ 20) : 0 < Qser u :=
  lt_of_lt_of_le (by norm_num) (Qser_bounds hu).1

/-- Exact even factorization of the kernel: `q w = w^2 * Qser (w^2)` for `w ≠ 0`. -/
lemma q_eq_sq_mul_Qser {w : ℝ} (hw : w ≠ 0) :
    q w = w ^ 2 * Qser (w ^ 2) := by
  have hw32 : w / 32 ≠ 0 := div_ne_zero hw (by norm_num)
  have hdiv : HasSum (fun n : ℕ =>
      (-1 : ℝ) ^ n * (w / 32) ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ))
      (Real.sin (w / 32) / (w / 32)) := by
    have h := (Real.hasSum_sin (w / 32)).mul_right (32 / w)
    have h1 : Real.sin (w / 32) * (32 / w) = Real.sin (w / 32) / (w / 32) := by
      field_simp [hw]
    rw [h1] at h
    convert h using 1
    ext n
    have hp : (w / 32) ^ (2 * n + 1) * (32 / w) = (w / 32) ^ (2 * n) := by
      rw [pow_succ]
      field_simp [hw]
    calc (-1 : ℝ) ^ n * (w / 32) ^ (2 * n) /
          (Nat.factorial (2 * n + 1) : ℝ)
        = (-1 : ℝ) ^ n * ((w / 32) ^ (2 * n + 1) * (32 / w)) /
            (Nat.factorial (2 * n + 1) : ℝ) := by rw [hp]
      _ = (-1 : ℝ) ^ n * (w / 32) ^ (2 * n + 1) /
            (Nat.factorial (2 * n + 1) : ℝ) * (32 / w) := by ring
  have hconst : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := by
    simpa [eq_comm] using (hasSum_ite_eq (b := (0 : ℕ)) (a := (1 : ℝ)))
  have hqsum := hconst.sub hdiv
  let F : ℕ → ℝ := fun n =>
    if n = 0 then 0 else (-1 : ℝ) ^ (n + 1) * (w / 32) ^ (2 * n) /
      (Nat.factorial (2 * n + 1) : ℝ)
  have hFcongr : (fun n : ℕ => (if n = 0 then (1 : ℝ) else 0) -
      (-1 : ℝ) ^ n * (w / 32) ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ)) = F := by
    ext n
    by_cases hn : n = 0
    · subst n; norm_num [F]
    · simp only [F, hn, ↓reduceIte]
      rw [pow_succ]
      ring
  rw [hFcongr] at hqsum
  have hF : HasSum F (q w) := by
    simpa [q] using hqsum
  have hF0 : F 0 = 0 := by simp [F]
  have hshift : HasSum (fun j : ℕ => F (j + 1)) (q w) := by
    have h := (hasSum_nat_add_iff' (f := F) (g := q w) 1).mpr hF
    simpa [F] using h
  have hterm : ∀ j : ℕ, F (j + 1) * (1 / w ^ 2) = qCoeff j * (w ^ 2) ^ j := by
    intro j
    have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
    simp only [F, hne, ↓reduceIte]
    have hindex : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
    have hpow1 : (w / 32) ^ (2 * (j + 1)) = w ^ (2 * j + 2) / 32 ^ (2 * j + 2) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, div_pow]
    have hsign : (-1 : ℝ) ^ (j + 1 + 1) = (-1 : ℝ) ^ j := by
      rw [show j + 1 + 1 = j + 2 by omega, pow_add]
      norm_num
    have hwpow : w ^ (2 * j + 2) / w ^ 2 = w ^ (2 * j) := by
      rw [pow_add w (2 * j) 2]
      field_simp [hw]
    have hw2 : (w ^ 2) ^ j = w ^ (2 * j) := by
      rw [pow_mul]
    rw [hindex, hpow1, hsign, hw2, qCoeff]
    field_simp [hw]
    rw [pow_add w (2 * j) 2]
    ring
  have hsumv : HasSum (fun j : ℕ => qCoeff j * (w ^ 2) ^ j) (q w / w ^ 2) := by
    have h2 := hshift.mul_right (1 / w ^ 2)
    have hcongr : (fun j : ℕ => F (j + 1) * (1 / w ^ 2)) =
        fun j : ℕ => qCoeff j * (w ^ 2) ^ j := by
      ext j
      exact hterm j
    rw [hcongr] at h2
    have hrew : q w * (1 / w ^ 2) = q w / w ^ 2 := by
      field_simp
    rwa [hrew] at h2
  have htsum := hsumv.tsum_eq
  have hQ : Qser (w ^ 2) = q w / w ^ 2 := by
    simpa [Qser] using htsum
  field_simp [hw] at hQ
  linarith

/-- The cover numerator `(1 - cos w)/q w`. -/
def Hcov (w : ℝ) : ℝ := (1 - Real.cos w) / q w

lemma Hcov_eq_hnum {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) {z : ℝ}
    (hz : z ∈ Set.Icc (A s) (R s)) :
    hnum s z = Hcov (Real.arccos (xOfZ s z)) / zScale s := by
  set w : ℝ := Real.arccos (xOfZ s z)
  have hx : xOfZ s z ∈ Set.Icc (-1 : ℝ) 1 := xOfZ_mem_neg_one_one hs0 hs hz
  have hcos : Real.cos w = xOfZ s z := Real.cos_arccos hx.1 hx.2
  have hq : q w ≠ 0 := by
    rcases (Real.arccos_nonneg (xOfZ s z)).eq_or_lt with hw | hw
    · have hw' : w = 0 := hw.symm
      rw [hw']
      simp [q]
    · have hw' : 0 < w := hw
      exact (q_pos hw').ne'
  have hR : zScale s * R s = 1 - xMid s := by
    rw [R_eq_scalarR]
    field_simp [zScale_ne_zero hs0 hs]
  have hlin : 1 - xOfZ s z = zScale s * (R s - z) := by
    dsimp [xOfZ]
    linarith
  have hlin2 : 1 - Real.cos w = zScale s * (R s - z) := by
    rw [hcos]; exact hlin
  have htarget : target s z = (q w)⁻¹ := rfl
  unfold hnum Hcov
  rw [hcos, htarget]
  field_simp [hq, zScale_ne_zero hs0 hs]
  rw [hlin]
  ring

lemma Hcov_bounds {w : ℝ} (hw0 : 0 < w) (hwπ : w ≤ π) :
    625 ≤ Hcov w ∧ Hcov w ≤ 3500 := by
  have hwne : w ≠ 0 := ne_of_gt hw0
  have hwabs : |w| ≤ π := by rwa [abs_of_pos hw0]
  have hqfac : q w = w ^ 2 * Qser (w ^ 2) := q_eq_sq_mul_Qser hwne
  have hw2le : w ^ 2 ≤ 16 := by
    have h1 : |w| ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (abs_nonneg w) hwabs 2
    rw [sq_abs] at h1
    nlinarith [Real.pi_pos, Real.pi_le_four]
  have hu20 : |w ^ 2| ≤ 20 := by
    rw [abs_of_nonneg (sq_nonneg w)]
    linarith
  have hQ := Qser_bounds hu20
  have hQpos : 0 < Qser (w ^ 2) := lt_of_lt_of_le (by norm_num) hQ.1
  have hsqpos : 0 < w ^ 2 := sq_pos_of_ne_zero hwne
  have hcoslow : 2 / π ^ 2 * w ^ 2 ≤ 1 - Real.cos w := by
    have h := Real.cos_le_one_sub_mul_cos_sq hwabs
    linarith
  have hcosup : 1 - Real.cos w ≤ w ^ 2 / 2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := w)
    linarith
  have hπsq : π ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  have hπpos : 0 < π ^ 2 := by positivity
  have hcoef : (1 / 8 : ℝ) ≤ 2 / π ^ 2 := by
    rw [le_div_iff₀ hπpos]
    nlinarith
  constructor
  · rw [Hcov, hqfac, le_div_iff₀ (mul_pos hsqpos hQpos)]
    calc (625 : ℝ) * (w ^ 2 * Qser (w ^ 2))
        ≤ 625 * (w ^ 2 * (1 / 5000)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hQ.2 (sq_nonneg w)
      _ = w ^ 2 / 8 := by ring
      _ ≤ 2 / π ^ 2 * w ^ 2 := by
          have hstep := mul_le_mul_of_nonneg_right hcoef (sq_nonneg w)
          calc w ^ 2 / 8 = (1 / 8) * w ^ 2 := by ring
            _ ≤ (2 / π ^ 2) * w ^ 2 := hstep
      _ ≤ 1 - Real.cos w := hcoslow
  · rw [Hcov, hqfac, div_le_iff₀ (mul_pos hsqpos hQpos)]
    calc 1 - Real.cos w ≤ w ^ 2 / 2 := hcosup
      _ = 3500 * (w ^ 2 * (1 / 7000)) := by ring
      _ ≤ 3500 * (w ^ 2 * Qser (w ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hQ.1 (sq_nonneg w)

lemma Qser_zero : Qser 0 = 1 / 6144 := by
  have h1 := hasSum_Qser (u := (0 : ℝ)) (by norm_num)
  have h2 : HasSum (fun j : ℕ => qCoeff j * (0 : ℝ) ^ j) (qCoeff 0) := by
    have h := hasSum_single (f := fun j : ℕ => qCoeff j * (0 : ℝ) ^ j) 0
      (fun j hj => by rw [zero_pow hj, mul_zero])
    simpa using h
  have huniq := h1.unique h2
  rw [huniq]
  norm_num [qCoeff, Nat.factorial]

lemma Qser_abs_tail_le_one (N : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |Qser u - ∑ j ∈ Finset.range N, qCoeff j * u ^ j| ≤
      (1 / 1024 : ℝ) ^ (N + 1) / (1 - 1 / 1024) := by
  have hu20 : |u| ≤ 20 := by linarith
  refine (Qser_abs_tail_le N hu20).trans ?_
  have hru : |u| / 1024 ≤ 1 / 1024 := by nlinarith [abs_nonneg u]
  have hr0 : 0 ≤ |u| / 1024 := by positivity
  have hpow : (|u| / 1024) ^ N ≤ (1 / 1024) ^ N :=
    pow_le_pow_left₀ hr0 hru N
  have hnum : (1 / 1024 : ℝ) * (|u| / 1024) ^ N ≤
      (1 / 1024 : ℝ) * (1 / 1024) ^ N := by
    exact mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hdenle : (1 - 1 / 1024 : ℝ) ≤ 1 - |u| / 1024 := by linarith
  have hstep : (1 / 1024 : ℝ) * (|u| / 1024) ^ N / (1 - |u| / 1024) ≤
      (1 / 1024 : ℝ) * (1 / 1024) ^ N / (1 - 1 / 1024) :=
    div_le_div₀ (by positivity) hnum (by norm_num) hdenle
  refine hstep.trans_eq ?_
  rw [pow_succ]
  ring

lemma tendsto_Qser_zero : Tendsto Qser (𝓝 0) (𝓝 (1 / 6144)) := by
  have hcont : ContinuousAt Qser 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ => (1 / 1024 : ℝ) ^ (N + 1) / (1 - 1 / 1024))
        atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 1024 : ℝ))
        (by norm_num) (by norm_num)
      have hmul := hp.const_mul ((1 / 1024 : ℝ) / (1 - 1 / 1024))
      have hrew : (fun N : ℕ => (1 / 1024 : ℝ) ^ (N + 1) / (1 - 1 / 1024)) =
          fun N : ℕ => ((1 / 1024 : ℝ) / (1 - 1 / 1024)) * (1 / 1024) ^ N := by
        ext N
        rw [pow_succ]
        ring
      rw [hrew]
      simpa using hmul
    rw [Metric.tendsto_nhds] at hlim
    have hev := hlim (ε / 2) (by linarith)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N0, hN0⟩ := hev
    let M : ℕ := N0 + 1
    have hMbound : (1 / 1024 : ℝ) ^ (M + 1) / (1 - 1 / 1024) < ε / 2 := by
      have h := hN0 M (by omega)
      rw [Real.dist_eq, sub_zero] at h
      have hpos : 0 ≤ (1 / 1024 : ℝ) ^ (M + 1) / (1 - 1 / 1024) := by positivity
      rwa [abs_of_nonneg hpos] at h
    let P : ℝ → ℝ := fun u => ∑ j ∈ Finset.range M, qCoeff j * u ^ j
    have hPcont : Continuous P := by
      dsimp [P]
      fun_prop
    have hP0 : P 0 = 1 / 6144 := by
      dsimp [P]
      rw [Finset.sum_eq_single 0]
      · norm_num [qCoeff, Nat.factorial]
      · intro j hj h0
        rw [zero_pow h0, mul_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr (by omega : 0 < M)) h0
    have hdelta : ∃ δ > 0, ∀ u : ℝ, dist u 0 < δ → dist (P u) (P 0) < ε / 2 := by
      have h := (Metric.continuousAt_iff (f := P) (a := (0 : ℝ))).mp
        hPcont.continuousAt (ε / 2) (by linarith)
      simpa using h
    obtain ⟨δ, hδpos, hδ⟩ := hdelta
    refine ⟨min δ 1, by positivity, ?_⟩
    intro u hu
    have hdist0 : dist u 0 < 1 := lt_of_lt_of_le hu (min_le_right δ 1)
    have hule1 : |u| ≤ 1 := by
      rw [Real.dist_eq, sub_zero] at hdist0
      linarith
    have huδ : dist u 0 < δ := lt_of_lt_of_le hu (min_le_left δ 1)
    have hPclose : dist (P u) (P 0) < ε / 2 := hδ (u := u) huδ
    have htail := Qser_abs_tail_le_one M hule1
    have h1 : |Qser u - P u| < ε / 2 := lt_of_le_of_lt htail hMbound
    have h2 : |P u - 1 / 6144| < ε / 2 := by
      rw [← hP0, ← Real.dist_eq]
      exact hPclose
    have h3 : |Qser u - Qser 0| < ε := by
      rw [Qser_zero]
      calc |Qser u - 1 / 6144| = |(Qser u - P u) + (P u - 1 / 6144)| := by ring_nf
        _ ≤ |Qser u - P u| + |P u - 1 / 6144| := abs_add_le _ _
        _ < ε := by linarith
    rwa [Real.dist_eq]
  have hval : Qser 0 = 1 / 6144 := Qser_zero
  rw [← hval]
  exact hcont.tendsto

lemma tendsto_one_sub_cos_div_sq :
    Tendsto (fun w : ℝ => (1 - Real.cos w) / w ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hφ : Tendsto (fun w : ℝ => Real.sin (w / 2) / (w / 2)) (𝓝[≠] 0) (𝓝 1) := by
    have hhalf : Tendsto (fun w : ℝ => w / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : ContinuousAt (fun w : ℝ => w / 2) 0 := by fun_prop
        have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hw' : w ≠ 0 := by simpa using hw
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact div_ne_zero hw' (by norm_num)
    exact Real.tendsto_sin_div_nhdsNE_zero.comp hhalf
  have hsq : Tendsto (fun w : ℝ => (1 / 2 : ℝ) * (Real.sin (w / 2) / (w / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 ((1 / 2) * 1 ^ 2)) :=
    (hφ.pow 2).const_mul (1 / 2)
  have hlim : (1 / 2 : ℝ) * 1 ^ 2 = 1 / 2 := by norm_num
  rw [hlim] at hsq
  have hcongr : (fun w : ℝ => (1 - Real.cos w) / w ^ 2) =ᶠ[𝓝[≠] 0]
      fun w : ℝ => (1 / 2 : ℝ) * (Real.sin (w / 2) / (w / 2)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w ≠ 0 := by simpa using hw
    have htwosq : 1 - Real.cos w = 2 * Real.sin (w / 2) ^ 2 := by
      have h := Real.cos_two_mul (w / 2)
      rw [show 2 * (w / 2) = w by ring] at h
      have h2 := Real.sin_sq (w / 2)
      nlinarith
    rw [htwosq]
    field_simp [hw']
  exact hsq.congr' hcongr.symm

lemma tendsto_Hcov_zero : Tendsto Hcov (𝓝[≠] 0) (𝓝 3072) := by
  have h2 : Tendsto (fun w : ℝ => Qser (w ^ 2)) (𝓝[≠] 0) (𝓝 (1 / 6144)) := by
    have hw2 : Tendsto (fun w : ℝ => w ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℝ => w ^ 2) 0 := by fun_prop
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa using h
    exact tendsto_Qser_zero.comp hw2
  have h3 : Tendsto (fun w : ℝ => (Qser (w ^ 2))⁻¹) (𝓝[≠] 0) (𝓝 (1 / 6144)⁻¹) :=
    h2.inv₀ (by norm_num)
  have h4 := tendsto_one_sub_cos_div_sq.mul h3
  have hval : (1 / 2 : ℝ) * (1 / 6144)⁻¹ = 3072 := by norm_num
  rw [hval] at h4
  have hcongr : Hcov =ᶠ[𝓝[≠] 0]
      fun w : ℝ => ((1 - Real.cos w) / w ^ 2) * (Qser (w ^ 2))⁻¹ := by
    have hball : ∀ᶠ w : ℝ in 𝓝[≠] 0, w ∈ Metric.ball (0 : ℝ) 1 :=
      Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hball] with w hw hwb
    have hw' : w ≠ 0 := by simpa using hw
    have hw1 : |w| < 1 := by
      simpa [Real.dist_eq, sub_zero] using hwb
    have hu20 : |w ^ 2| ≤ 20 := by
      rw [abs_of_nonneg (sq_nonneg w)]
      nlinarith [sq_abs w, abs_nonneg w]
    have hQpos : 0 < Qser (w ^ 2) := Qser_pos hu20
    unfold Hcov
    rw [q_eq_sq_mul_Qser hw']
    field_simp [pow_ne_zero 2 hw', hQpos.ne']
  exact h4.congr' hcongr.symm

lemma hnum_tendsto_at_R {s : ℝ} (hs0 : 0 < s) (hs : s < 1/8) :
    Tendsto (fun z : ℝ => hnum s z) (𝓝[<] (R s)) (𝓝 (3072 / zScale s)) := by
  have hRval : xOfZ s (R s) = 1 := by
    dsimp [R]
    exact xOfZ_zOfX hs0 hs 1
  have hw_tend : Tendsto (fun z : ℝ => Real.arccos (xOfZ s z))
      (𝓝[<] (R s)) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun z : ℝ => Real.arccos (xOfZ s z)) :=
        Real.continuous_arccos.comp (continuous_xOfZ s)
      have hzero : Real.arccos (xOfZ s (R s)) = 0 := by
        rw [hRval, Real.arccos_one]
      have h := hcont.continuousAt (x := R s) |>.tendsto
      rw [hzero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hzlt : z < R s := hz
      have hx1 : xOfZ s z < 1 := by
        rw [← hRval]
        dsimp [xOfZ]
        have hzs := zScale_pos hs0 hs
        nlinarith
      have hpos : 0 < Real.arccos (xOfZ s z) := Real.arccos_pos.mpr hx1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt hpos
  have hH := tendsto_Hcov_zero.comp hw_tend
  have hdiv := hH.div_const (zScale s)
  have hAR : A s < R s := by
    have hA := (A_neg_R_pos hs0 hs).1
    have hR := R_gt_one hs0 hs
    linarith
  have heq : (fun z : ℝ => hnum s z) =ᶠ[𝓝[<] (R s)]
      fun z : ℝ => Hcov (Real.arccos (xOfZ s z)) / zScale s := by
    have hmem : ∀ᶠ z : ℝ in 𝓝[<] (R s), z ∈ Set.Ioi (A s) :=
      Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Set.Iio (R s)))
        (Ioi_mem_nhds hAR)
    filter_upwards [self_mem_nhdsWithin, hmem] with z hzlt hzA
    have hzmem : z ∈ Set.Icc (A s) (R s) := ⟨le_of_lt hzA, le_of_lt hzlt⟩
    exact Hcov_eq_hnum hs0 hs hzmem
  exact hdiv.congr' heq.symm

#print axioms CD005Envelope.q_eq_sq_mul_Qser
#print axioms CD005Envelope.Hcov_eq_hnum
#print axioms CD005Envelope.Hcov_bounds
#print axioms CD005Envelope.tendsto_Qser_zero
#print axioms CD005Envelope.tendsto_Hcov_zero
#print axioms CD005Envelope.hnum_tendsto_at_R
