import IntervalN
set_option linter.all false

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar

namespace CD005Interval

structure Poly3Boxes where
  c0 : QBox
  c1 : QBox
  c2 : QBox
  c3 : QBox

structure Poly3Real where
  x0 : ℝ
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ

def PolySound (P : Poly3Boxes) (Q : Poly3Real) : Prop :=
  Sound P.c0 Q.x0 ∧ Sound P.c1 Q.x1 ∧ Sound P.c2 Q.x2 ∧ Sound P.c3 Q.x3

def eval3 (P : Poly3Real) (y : ℝ) : ℝ :=
  P.x0 + P.x1 * y + P.x2 * y ^ 2 + P.x3 * y ^ 3

def scale3Box (k : QBox) (P : Poly3Boxes) : Poly3Boxes :=
  ⟨boxMul k P.c0, boxMul k P.c1, boxMul k P.c2, boxMul k P.c3⟩

def scale3Real (k : ℝ) (P : Poly3Real) : Poly3Real :=
  ⟨k * P.x0, k * P.x1, k * P.x2, k * P.x3⟩

lemma scale3Box_sound {k : QBox} {x : ℝ} {P : Poly3Boxes} {Q : Poly3Real}
    (hk : Sound k x) (hP : PolySound P Q) : PolySound (scale3Box k P) (scale3Real x Q) := by
  exact ⟨boxMul_sound hk hP.1, boxMul_sound hk hP.2.1,
    boxMul_sound hk hP.2.2.1, boxMul_sound hk hP.2.2.2⟩

lemma eval3_scale3Real (k : ℝ) (P : Poly3Real) (y : ℝ) :
    eval3 (scale3Real k P) y = k * eval3 P y := by
  unfold eval3 scale3Real
  ring

def affine3Box (A B : QBox) (P : Poly3Boxes) : Poly3Boxes :=
  ⟨boxAdd A (boxMul B P.c0), boxMul B P.c1, boxMul B P.c2, boxMul B P.c3⟩

def affine3Real (A B : ℝ) (P : Poly3Real) : Poly3Real :=
  ⟨A + B * P.x0, B * P.x1, B * P.x2, B * P.x3⟩

lemma affine3Box_sound {A B : QBox} {a b : ℝ} {P : Poly3Boxes} {Q : Poly3Real}
    (hA : Sound A a) (hB : Sound B b) (hP : PolySound P Q) :
    PolySound (affine3Box A B P) (affine3Real a b Q) := by
  exact ⟨boxAdd_sound hA (boxMul_sound hB hP.1), boxMul_sound hB hP.2.1,
    boxMul_sound hB hP.2.2.1, boxMul_sound hB hP.2.2.2⟩

lemma eval3_affine3Real (A B : ℝ) (P : Poly3Real) (y : ℝ) :
    eval3 (affine3Real A B P) y = A + B * eval3 P y := by
  unfold eval3 affine3Real
  ring

lemma cosPolyCell_lower_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {C0 C1 C2 C3 : QBox} {d0 d1 d2 d3 : ℝ} {f : ℝ → ℝ}
    (h0 : Sound C0 d0) (h1 : Sound C1 d1) (h2 : Sound C2 d2) (h3 : Sound C3 d3)
    (hf : ContinuousOn f (Set.Icc (gridAng N j) (gridAng N (j + 1))))
    (hpoint : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      d0 * Real.cos θ + d1 * (Real.sin θ ^ 2 * Real.cos θ) +
        d2 * (Real.sin θ ^ 4 * Real.cos θ) + d3 * (Real.sin θ ^ 6 * Real.cos θ) ≤ f θ) :
    qval (cosPolyBox C0 C1 C2 C3 (momentsAt N j)).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ := by
  let a : ℝ := gridAng N j
  let b : ℝ := gridAng N (j + 1)
  have hab : a ≤ b := by
    have h := (cell_grid_basic hN hj).1
    simpa [a, b, gridAng] using h
  have hmb := momentsAt_sound (N := N) (j := j) hN
  have hpbox := cosPolyBox_sound h0 h1 h2 h3
    hmb.2.2.2.2.1 hmb.2.2.2.2.2.1 hmb.2.2.2.2.2.2.1 hmb.2.2.2.2.2.2.2
  let P : ℝ → ℝ := fun θ =>
    d0 * Real.cos θ + d1 * (Real.sin θ ^ 2 * Real.cos θ) +
      d2 * (Real.sin θ ^ 4 * Real.cos θ) + d3 * (Real.sin θ ^ 6 * Real.cos θ)
  have hPcont : ContinuousOn P (Set.Icc a b) := by
    dsimp [P]
    fun_prop
  have hPint : IntervalIntegrable P volume a b :=
    hPcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hf' : ContinuousOn f (Set.Icc a b) := by simpa [a, b] using hf
  have hfint : IntervalIntegrable f volume a b :=
    hf'.intervalIntegrable_of_Icc (μ := volume) hab
  have hpoint' : ∀ θ ∈ Set.Icc a b, P θ ≤ f θ := by
    intro θ hθ
    exact hpoint θ (by simpa [a, b] using hθ)
  have hmono := intervalIntegral.integral_mono_on hab hPint hfint hpoint'
  have hPval : (∫ θ in a..b, P θ) =
      d0 * RKm j N 0 + d1 * RKm j N 1 + d2 * RKm j N 2 + d3 * RKm j N 3 := by
    simpa [P, RKm, a, b, gridAng] using (integral_poly_cos3 a b d0 d1 d2 d3 hab)
  rw [← hPval] at hpbox
  apply hpbox.1.trans
  simpa [a, b] using hmono

lemma cosPolyCell_upper_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {C0 C1 C2 C3 : QBox} {d0 d1 d2 d3 : ℝ} {f : ℝ → ℝ}
    (h0 : Sound C0 d0) (h1 : Sound C1 d1) (h2 : Sound C2 d2) (h3 : Sound C3 d3)
    (hf : ContinuousOn f (Set.Icc (gridAng N j) (gridAng N (j + 1))))
    (hpoint : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      f θ ≤ d0 * Real.cos θ + d1 * (Real.sin θ ^ 2 * Real.cos θ) +
        d2 * (Real.sin θ ^ 4 * Real.cos θ) + d3 * (Real.sin θ ^ 6 * Real.cos θ)) :
    (∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ) ≤
      qval (cosPolyBox C0 C1 C2 C3 (momentsAt N j)).2 := by
  let a : ℝ := gridAng N j
  let b : ℝ := gridAng N (j + 1)
  have hab : a ≤ b := by
    have h := (cell_grid_basic hN hj).1
    simpa [a, b, gridAng] using h
  have hmb := momentsAt_sound (N := N) (j := j) hN
  have hpbox := cosPolyBox_sound h0 h1 h2 h3
    hmb.2.2.2.2.1 hmb.2.2.2.2.2.1 hmb.2.2.2.2.2.2.1 hmb.2.2.2.2.2.2.2
  let P : ℝ → ℝ := fun θ =>
    d0 * Real.cos θ + d1 * (Real.sin θ ^ 2 * Real.cos θ) +
      d2 * (Real.sin θ ^ 4 * Real.cos θ) + d3 * (Real.sin θ ^ 6 * Real.cos θ)
  have hPcont : ContinuousOn P (Set.Icc a b) := by
    dsimp [P]
    fun_prop
  have hPint : IntervalIntegrable P volume a b :=
    hPcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hf' : ContinuousOn f (Set.Icc a b) := by simpa [a, b] using hf
  have hfint : IntervalIntegrable f volume a b :=
    hf'.intervalIntegrable_of_Icc (μ := volume) hab
  have hpoint' : ∀ θ ∈ Set.Icc a b, f θ ≤ P θ := by
    intro θ hθ
    exact hpoint θ (by simpa [a, b] using hθ)
  have hmono := intervalIntegral.integral_mono_on hab hfint hPint hpoint'
  have hPval : (∫ θ in a..b, P θ) =
      d0 * RKm j N 0 + d1 * RKm j N 1 + d2 * RKm j N 2 + d3 * RKm j N 3 := by
    simpa [P, RKm, a, b, gridAng] using (integral_poly_cos3 a b d0 d1 d2 d3 hab)
  rw [← hPval] at hpbox
  refine le_trans ?_ hpbox.2
  simpa [a, b] using hmono

lemma poly012Cell_lower_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {C0 C1 C2 : QBox} {d0 d1 d2 : ℝ} {f : ℝ → ℝ}
    (h0 : Sound C0 d0) (h1 : Sound C1 d1) (h2 : Sound C2 d2)
    (hf : ContinuousOn f (Set.Icc (gridAng N j) (gridAng N (j + 1))))
    (hpoint : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      d0 + d1 * Real.sin θ ^ 2 + d2 * Real.sin θ ^ 4 ≤ f θ) :
    qval (poly012Box C0 C1 C2 (momentsAt N j)).1 ≤
      ∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ := by
  let a : ℝ := gridAng N j
  let b : ℝ := gridAng N (j + 1)
  have hab : a ≤ b := by
    have h := (cell_grid_basic hN hj).1
    simpa [a, b, gridAng] using h
  have hmb := momentsAt_sound (N := N) (j := j) hN
  have hpbox := poly012Box_sound h0 h1 h2 hmb.1 hmb.2.1 hmb.2.2.1
  let P : ℝ → ℝ := fun θ => d0 + d1 * Real.sin θ ^ 2 + d2 * Real.sin θ ^ 4
  have hPcont : ContinuousOn P (Set.Icc a b) := by
    dsimp [P]
    fun_prop
  have hPint : IntervalIntegrable P volume a b :=
    hPcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hf' : ContinuousOn f (Set.Icc a b) := by simpa [a, b] using hf
  have hfint : IntervalIntegrable f volume a b :=
    hf'.intervalIntegrable_of_Icc (μ := volume) hab
  have hpoint' : ∀ θ ∈ Set.Icc a b, P θ ≤ f θ := by
    intro θ hθ
    exact hpoint θ (by simpa [a, b] using hθ)
  have hmono := intervalIntegral.integral_mono_on hab hPint hfint hpoint'
  have hPval : (∫ θ in a..b, P θ) = d0 * RMom j N 0 + d1 * RMom j N 1 + d2 * RMom j N 2 := by
    simpa [P, RMom, a, b, gridAng, antiSinEven] using
      (integral_poly_sin2 a b d0 d1 d2 hab)
  rw [← hPval] at hpbox
  apply hpbox.1.trans
  simpa [a, b] using hmono

lemma poly012Cell_upper_sound {N j : Nat} (hN : 2 ≤ N) (hj : j < N)
    {C0 C1 C2 : QBox} {d0 d1 d2 : ℝ} {f : ℝ → ℝ}
    (h0 : Sound C0 d0) (h1 : Sound C1 d1) (h2 : Sound C2 d2)
    (hf : ContinuousOn f (Set.Icc (gridAng N j) (gridAng N (j + 1))))
    (hpoint : ∀ θ ∈ Set.Icc (gridAng N j) (gridAng N (j + 1)),
      f θ ≤ d0 + d1 * Real.sin θ ^ 2 + d2 * Real.sin θ ^ 4) :
    (∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ) ≤
      qval (poly012Box C0 C1 C2 (momentsAt N j)).2 := by
  let a : ℝ := gridAng N j
  let b : ℝ := gridAng N (j + 1)
  have hab : a ≤ b := by
    have h := (cell_grid_basic hN hj).1
    simpa [a, b, gridAng] using h
  have hmb := momentsAt_sound (N := N) (j := j) hN
  have hpbox := poly012Box_sound h0 h1 h2 hmb.1 hmb.2.1 hmb.2.2.1
  let P : ℝ → ℝ := fun θ => d0 + d1 * Real.sin θ ^ 2 + d2 * Real.sin θ ^ 4
  have hPcont : ContinuousOn P (Set.Icc a b) := by
    dsimp [P]
    fun_prop
  have hPint : IntervalIntegrable P volume a b :=
    hPcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hf' : ContinuousOn f (Set.Icc a b) := by simpa [a, b] using hf
  have hfint : IntervalIntegrable f volume a b :=
    hf'.intervalIntegrable_of_Icc (μ := volume) hab
  have hpoint' : ∀ θ ∈ Set.Icc a b, f θ ≤ P θ := by
    intro θ hθ
    exact hpoint θ (by simpa [a, b] using hθ)
  have hmono := intervalIntegral.integral_mono_on hab hfint hPint hpoint'
  have hPval : (∫ θ in a..b, P θ) = d0 * RMom j N 0 + d1 * RMom j N 1 + d2 * RMom j N 2 := by
    simpa [P, RMom, a, b, gridAng, antiSinEven] using
      (integral_poly_sin2 a b d0 d1 d2 hab)
  rw [← hPval] at hpbox
  refine le_trans ?_ hpbox.2
  simpa [a, b] using hmono

lemma cellGrid_bounds {N : Nat} (hN : 2 ≤ N) {lo hi : Nat → QBox} {f : ℝ → ℝ}
    (hlo : ∀ j < N, qval (lo j).1 ≤ ∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ)
    (hhi : ∀ j < N, (∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ) ≤ qval (hi j).2)
    (hint : ∀ j < N, IntervalIntegrable f volume (gridAng N j) (gridAng N (j + 1))) :
    qval (∑ j ∈ Finset.range N, (lo j).1) ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ ∧
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) ≤ qval (∑ j ∈ Finset.range N, (hi j).2) := by
  have hNpos : 0 < N := by omega
  have hsumint := intervalIntegral.sum_integral_adjacent_intervals
    (a := gridAng N) (n := N) (f := f) (μ := volume) hint
  rw [gridAng_zero N, gridAng_N hNpos] at hsumint
  constructor
  · rw [qval_sum]
    calc
      ∑ j ∈ Finset.range N, qval (lo j).1
          ≤ ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ :=
        Finset.sum_le_sum (fun j hj => hlo j (Finset.mem_range.mp hj))
      _ = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := hsumint
  · rw [qval_sum]
    calc
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) =
          ∑ j ∈ Finset.range N, ∫ θ in (gridAng N j)..(gridAng N (j + 1)), f θ := hsumint.symm
      _ ≤ ∑ j ∈ Finset.range N, qval (hi j).2 :=
        Finset.sum_le_sum (fun j hj => hhi j (Finset.mem_range.mp hj))

end CD005Interval
