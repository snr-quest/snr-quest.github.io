import DegreeMono
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5 CD005Envelope CD005Condenser

namespace CD005Envelope

/-- The explicit approximation residual in the transported dichotomy. -/
def transportRes (s : ℝ) (n : ℕ) : ℝ :=
  (308000 / 3 : ℝ) * (yBandMax s / 2) ^ (n + 1) +
    (3072 / zScale s) *
      ((poleRz (R s)) ^ (n + 1) * (1 + poleRz (R s)) /
        (Real.sqrt ((R s) ^ 2 - 1) * (R s - 1)))

/-- One degree/bit instance of the transported analytic dichotomy. -/
def AnalyticDichotomy (s c δ C1 C2 C3 C4 : ℝ) (n B : ℕ) : Prop :=
  (Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) ≤
      C1 * ((n : ℝ) + 2) * analyticE s n B +
        C2 * ((n : ℝ) + 2) * transportRes s n) ∨
    (Real.exp (((n : ℝ) + 2) *
        ((Iint (A s) c - Jint (A s) (R s) c) - δ)) ≤
      C3 * (1 + analyticE s n B / (epsBE B * gainNorm s)) +
        C4 * ((n : ℝ) + 1))

lemma transportRes_nonneg {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8) (n : ℕ) :
    0 ≤ transportRes s n := epsRes_nonneg hs0 hs8 n

/-- Increase the constants and move the condenser a small distance, doubling
the unused rate slack. -/
lemma AnalyticDichotomy.mono {s c c' δ C1 C2 C3 C4 D1 D2 D3 D4 : ℝ}
    {n B : ℕ} (hs0 : 0 < s) (hs8 : s < 1 / 8) (hB : 1 ≤ B)
    (hC1 : C1 ≤ D1) (hC2 : C2 ≤ D2) (hC3 : C3 ≤ D3) (hC4 : C4 ≤ D4)
    (hJ : Jint (A s) (R s) c - δ / 2 ≤ Jint (A s) (R s) c')
    (hG : Iint (A s) c' - Jint (A s) (R s) c' ≤
      Iint (A s) c - Jint (A s) (R s) c + δ / 2)
    (hD : AnalyticDichotomy s c (δ / 2) C1 C2 C3 C4 n B) :
    AnalyticDichotomy s c' δ D1 D2 D3 D4 n B := by
  have hm : 0 ≤ (n : ℝ) + 2 := by positivity
  have hm1 : 0 ≤ (n : ℝ) + 1 := by positivity
  have hres : 0 ≤ transportRes s n := transportRes_nonneg hs0 hs8 n
  have hE : 0 ≤ analyticE s n B := (analyticEPositive hs0 hs8 hB).le
  have hrate1 : Jint (A s) (R s) c + δ / 2 ≤ Jint (A s) (R s) c' + δ := by
    linarith
  have hrate2 : (Iint (A s) c' - Jint (A s) (R s) c') - δ ≤
      (Iint (A s) c - Jint (A s) (R s) c) - δ / 2 := by
    linarith
  rcases hD with hD | hD
  · left
    calc
      Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c' + δ))) ≤
          Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ / 2))) := by
        apply Real.exp_le_exp.mpr
        exact neg_le_neg (mul_le_mul_of_nonneg_left hrate1 hm)
      _ ≤ C1 * ((n : ℝ) + 2) * analyticE s n B +
          C2 * ((n : ℝ) + 2) * transportRes s n := hD
      _ ≤ D1 * ((n : ℝ) + 2) * analyticE s n B +
          D2 * ((n : ℝ) + 2) * transportRes s n := by
        have h1 := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hm hE)
        have h2 := mul_le_mul_of_nonneg_right hC2 (mul_nonneg hm hres)
        nlinarith
  · right
    have hlam : 0 < epsBE B * gainNorm s :=
      mul_pos (epsBE_pos hB) (gainNorm_pos hs0 hs8)
    have hQ : 0 ≤ 1 + analyticE s n B / (epsBE B * gainNorm s) := by positivity
    calc
      Real.exp (((n : ℝ) + 2) *
          ((Iint (A s) c' - Jint (A s) (R s) c') - δ)) ≤
          Real.exp (((n : ℝ) + 2) *
            ((Iint (A s) c - Jint (A s) (R s) c) - δ / 2)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hrate2 hm
      _ ≤ C3 * (1 + analyticE s n B / (epsBE B * gainNorm s)) +
          C4 * ((n : ℝ) + 1) := hD
      _ ≤ D3 * (1 + analyticE s n B / (epsBE B * gainNorm s)) +
          D4 * ((n : ℝ) + 1) := by
        have h3 := mul_le_mul_of_nonneg_right hC3 hQ
        have h4 := mul_le_mul_of_nonneg_right hC4 hm1
        nlinarith

/-- Compactness turns the pointwise unconditional dichotomy into one with
common constants and a common eventual degree cutoff. -/
theorem analyticE_dichotomy_uniform_on_compact
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {K : Set ℝ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hdom : ∀ c ∈ K, A s < c ∧ c < -1)
    (hgap : ∀ c ∈ K, δ < Iint (A s) c - Jint (A s) (R s) c)
    (hI : ContinuousOn (fun c => Iint (A s) c) K)
    (hJ : ContinuousOn (fun c => Jint (A s) (R s) c) K) :
    ∃ C1 C2 C3 C4 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (B : ℕ), 1 ≤ B → ∀ c ∈ K,
        AnalyticDichotomy s c δ C1 C2 C3 C4 n B := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let jfun : K → ℝ := fun c => Jint (A s) (R s) c.1
  let gfun : K → ℝ := fun c => Iint (A s) c.1 - Jint (A s) (R s) c.1
  have hj : Continuous jfun := continuousOn_iff_continuous_domRestrict.mp hJ
  have hg : Continuous gfun := by
    exact (continuousOn_iff_continuous_domRestrict.mp (hI.sub hJ))
  let U : K → Set K := fun c => {c' |
    jfun c - δ / 2 < jfun c' ∧ gfun c' < gfun c + δ / 2}
  have hUopen : ∀ c, IsOpen (U c) := by
    intro c
    exact (isOpen_lt continuous_const hj).inter (isOpen_lt hg continuous_const)
  have hcover : (Set.univ : Set K) ⊆ ⋃ c, U c := by
    intro c hc
    apply Set.mem_iUnion.mpr
    exact ⟨c, by constructor <;> dsimp [jfun, gfun] <;> linarith⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen hcover
  have hlocal : ∀ c : K, ∃ C1 C2 C3 C4 : ℝ,
      0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (B : ℕ), 1 ≤ B →
        AnalyticDichotomy s c.1 (δ / 2) C1 C2 C3 C4 n B := by
    intro c
    have hd := hdom c.1 c.2
    have hgap' : δ / 2 < Iint (A s) c.1 - Jint (A s) (R s) c.1 := by
      have := hgap c.1 c.2
      linarith
    obtain ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hfam⟩ :=
      analyticE_dichotomy_unconditional hs0 hs8 hd.1 hd.2 (half_pos hδ) hgap'
    exact ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hfam⟩
  choose C1 C2 C3 C4 hC1 hC2 hC3 hC4 hfam using hlocal
  let M1 : ℝ := 1 + ∑ i ∈ t, C1 i
  let M2 : ℝ := 1 + ∑ i ∈ t, C2 i
  let M3 : ℝ := 1 + ∑ i ∈ t, C3 i
  let M4 : ℝ := 1 + ∑ i ∈ t, C4 i
  have hM1 : 0 < M1 := by
    have hs : 0 ≤ ∑ i ∈ t, C1 i := Finset.sum_nonneg fun i hi => (hC1 i).le
    dsimp [M1]
    linarith
  have hM2 : 0 < M2 := by
    have hs : 0 ≤ ∑ i ∈ t, C2 i := Finset.sum_nonneg fun i hi => (hC2 i).le
    dsimp [M2]
    linarith
  have hM3 : 0 < M3 := by
    have hs : 0 ≤ ∑ i ∈ t, C3 i := Finset.sum_nonneg fun i hi => (hC3 i).le
    dsimp [M3]
    linarith
  have hM4 : 0 < M4 := by
    have hs : 0 ≤ ∑ i ∈ t, C4 i := Finset.sum_nonneg fun i hi => (hC4 i).le
    dsimp [M4]
    linarith
  refine ⟨M1, M2, M3, M4, hM1, hM2, hM3, hM4, ?_⟩
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ t, ∀ (B : ℕ), 1 ≤ B →
      AnalyticDichotomy s i.1 (δ / 2) (C1 i) (C2 i) (C3 i) (C4 i) n B :=
    (t.eventually_all).2 fun i hi => hfam i
  filter_upwards [hall] with n hn
  intro B hB c hc
  let c' : K := ⟨c, hc⟩
  have hcU : c' ∈ ⋃ i ∈ t, U i := ht (Set.mem_univ c')
  obtain ⟨i, hi, hci⟩ := Set.mem_iUnion₂.mp hcU
  have hCi1 : C1 i ≤ M1 := by
    have h := Finset.single_le_sum (fun j hj => (hC1 j).le) hi
    dsimp [M1]
    linarith
  have hCi2 : C2 i ≤ M2 := by
    have h := Finset.single_le_sum (fun j hj => (hC2 j).le) hi
    dsimp [M2]
    linarith
  have hCi3 : C3 i ≤ M3 := by
    have h := Finset.single_le_sum (fun j hj => (hC3 j).le) hi
    dsimp [M3]
    linarith
  have hCi4 : C4 i ≤ M4 := by
    have h := Finset.single_le_sum (fun j hj => (hC4 j).le) hi
    dsimp [M4]
    linarith
  exact AnalyticDichotomy.mono hs0 hs8 hB hCi1 hCi2 hCi3 hCi4
    hci.1.le hci.2.le (hn i hi B hB)

/-- The explicit two-channel lower bound carried by one dichotomy instance. -/
theorem analyticE_ge_min_of_analyticDichotomy
    {s c δ C1 C2 C3 C4 : ℝ} {n B : ℕ}
    (hs0 : 0 < s) (hs8 : s < 1 / 8) (hB : 1 ≤ B)
    (hC1 : 0 < C1) (_hC2 : 0 < C2) (hC3 : 0 < C3) (_hC4 : 0 < C4)
    (hD : AnalyticDichotomy s c δ C1 C2 C3 C4 n B) :
    min
      ((Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) -
          C2 * ((n : ℝ) + 2) * transportRes s n) / (C1 * ((n : ℝ) + 2)))
      ((epsBE B * gainNorm s / C3) *
        (Real.exp (((n : ℝ) + 2) *
          ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
          C3 - C4 * ((n : ℝ) + 1))) ≤ analyticE s n B := by
  apply le_analyticE
  intro coef
  have hA := analyticE_le_dualE s n B coef
  have hm : 0 < (n : ℝ) + 2 := by positivity
  have hC1m : 0 < C1 * ((n : ℝ) + 2) := mul_pos hC1 hm
  have hlam : 0 < epsBE B * gainNorm s :=
    mul_pos (epsBE_pos hB) (gainNorm_pos hs0 hs8)
  rcases hD with hcase1 | hcase2
  · have hL1 : (Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) -
        C2 * ((n : ℝ) + 2) * transportRes s n) / (C1 * ((n : ℝ) + 2)) ≤
        analyticE s n B := by
      rw [div_le_iff₀ hC1m]
      nlinarith [hcase1]
    exact (min_le_left _ _).trans (hL1.trans hA)
  · have hL2 : (epsBE B * gainNorm s / C3) *
        (Real.exp (((n : ℝ) + 2) *
          ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
          C3 - C4 * ((n : ℝ) + 1)) ≤ analyticE s n B := by
      have hmul : C3 * (1 + analyticE s n B / (epsBE B * gainNorm s)) +
          C4 * ((n : ℝ) + 1) =
          (C3 / (epsBE B * gainNorm s)) * analyticE s n B +
            (C3 + C4 * ((n : ℝ) + 1)) := by
        field_simp [hlam.ne']
        ring
      have hineq : Real.exp (((n : ℝ) + 2) *
          ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
          C3 - C4 * ((n : ℝ) + 1) ≤
          (C3 / (epsBE B * gainNorm s)) * analyticE s n B := by
        rw [hmul] at hcase2
        linarith
      have hnonneg : 0 ≤ epsBE B * gainNorm s / C3 := by positivity
      calc
        (epsBE B * gainNorm s / C3) *
            (Real.exp (((n : ℝ) + 2) *
              ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
              C3 - C4 * ((n : ℝ) + 1))
          ≤ (epsBE B * gainNorm s / C3) *
              ((C3 / (epsBE B * gainNorm s)) * analyticE s n B) :=
            mul_le_mul_of_nonneg_left hineq hnonneg
        _ = analyticE s n B := by
          field_simp [hlam.ne', hC3.ne']
          rw [mul_div_cancel_left₀ _ hlam.ne']
    exact (min_le_right _ _).trans (hL2.trans hA)

/-- Quantitative lower bound with constants and a degree cutoff uniform over
one compact condenser interval. -/
theorem analyticE_ge_min_uniform_on_compact
    {s : ℝ} (hs0 : 0 < s) (hs8 : s < 1 / 8)
    {K : Set ℝ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hdom : ∀ c ∈ K, A s < c ∧ c < -1)
    (hgap : ∀ c ∈ K, δ < Iint (A s) c - Jint (A s) (R s) c)
    (hI : ContinuousOn (fun c => Iint (A s) c) K)
    (hJ : ContinuousOn (fun c => Jint (A s) (R s) c) K) :
    ∃ C1 C2 C3 C4 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (B : ℕ), 1 ≤ B → ∀ c ∈ K,
        min
          ((Real.exp (-(((n : ℝ) + 2) * (Jint (A s) (R s) c + δ))) -
              C2 * ((n : ℝ) + 2) * transportRes s n) / (C1 * ((n : ℝ) + 2)))
          ((epsBE B * gainNorm s / C3) *
            (Real.exp (((n : ℝ) + 2) *
              ((Iint (A s) c - Jint (A s) (R s) c) - δ)) -
              C3 - C4 * ((n : ℝ) + 1))) ≤ analyticE s n B := by
  obtain ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hfam⟩ :=
    analyticE_dichotomy_uniform_on_compact hs0 hs8 hK hδ hdom hgap hI hJ
  refine ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, ?_⟩
  filter_upwards [hfam] with n hn B hB c hc
  exact analyticE_ge_min_of_analyticDichotomy hs0 hs8 hB hC1 hC2 hC3 hC4
    (hn B hB c hc)

end CD005Envelope

#print axioms CD005Envelope.analyticE_dichotomy_uniform_on_compact
#print axioms CD005Envelope.analyticE_ge_min_uniform_on_compact
