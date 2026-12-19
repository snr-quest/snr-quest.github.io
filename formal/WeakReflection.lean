import Std

/-!
# When weak reflection changes a design choice

Independent SNR Quest pilot. Lean 4.36.0 and Std only.
All coefficients and incident quadratures are rational. The ports use the same
power-wave normalization at a fixed frequency, with no return from the load.
Forward cascade formula: Nerini, Liu & Clerckx, arXiv:2603.24604, Eq. (15).
The two choices below are our example, outside the matched class of arXiv:2610.04774.
-/

namespace WeakReflection

structure Port where
  s11 : Rat
  s12 : Rat
  s21 : Rat
  s22 : Rat

def Reciprocal (q : Port) := q.s12 = q.s21

def Energy (q : Port) (x y : Rat) :=
  (q.s11*x + q.s12*y)^2 + (q.s21*x + q.s22*y)^2

/-- Power conservation for arbitrary rational I/Q input waves at both ports. -/
def Lossless (q : Port) :=
  ∀ x y u v : Rat, Energy q x y + Energy q u v = x^2 + y^2 + u^2 + v^2

def through : Port := ⟨0, 1, 1, 0⟩
def block2 (r t : Rat) : Port := ⟨r, t, t, -r⟩

def simple (q s : Port) := s.s21 * q.s21
def denom (q s : Port) := 1 - q.s22*s.s11
def full (q s : Port) := simple q s / denom q s
def power (a : Rat) := a*a

/-- The feedback equation for the internal forward wave under a unit incident wave. -/
theorem from_waves (q s : Port) (w : Rat)
    (h : w = q.s21 + q.s22 * (s.s11*w)) (hd : denom q s ≠ 0) :
    s.s21*w = full q s := by
  have eq : (s.s21*w) * denom q s = simple q s := by
    unfold denom simple
    grind
  rw [full, ← eq, Rat.mul_div_cancel hd]

theorem product_if_no_loop (q s : Port) (h : q.s22*s.s11 = 0) :
    full q s = simple q s := by
  have h1 : denom q s = 1 := by unfold denom; grind
  rw [full, h1]
  have eq := Rat.div_mul_cancel (a := simple q s) (b := 1) (by decide)
  simpa using eq

theorem block_lossless (r t : Rat) (hc : r*r + t*t = 1) :
    Lossless (block2 r t) := by
  have one (x y : Rat) : Energy (block2 r t) x y = x^2 + y^2 := by
    simp only [Energy, block2]
    grind
  intro x y u v
  rw [one, one]
  grind

def Flips (a b s : Port) :=
  Reciprocal a ∧ Reciprocal b ∧ Reciprocal s ∧
  Lossless a ∧ Lossless b ∧ Lossless s ∧
  0 < denom a s ∧ 0 < denom b s ∧
  power (simple b s) < power (simple a s) ∧
  power (full a s) < power (full b s)

/-- The same load-side block is used for both designs. -/
theorem reversal (r t : Rat) (ht : 0 < t) (lt : t < 1) (hc : r*r + t*t = 1) :
    Flips through (block2 (-r) t) (block2 r t) := by
  have h0 : Lossless through := by
    intro x y u v
    simp only [Energy, through]
    grind
  have h1 := block_lossless (-r) t (by grind)
  have h2 := block_lossless r t hc
  have ht2 := Rat.mul_pos ht ht
  have hlt : t*t < 1 := by
    have := Rat.mul_lt_mul_of_pos_left lt ht
    grind
  have eq : full through (block2 r t) = t := by
    rw [product_if_no_loop _ _ (by simp [through])]
    simp [through, simple, block2]
  have den : denom (block2 (-r) t) (block2 r t) = t*t := by
    simp only [denom, block2]
    grind
  have eb : full (block2 (-r) t) (block2 r t) = 1 := by
    have prod : simple (block2 (-r) t) (block2 r t) = 1 * (t*t) := by
      simp [simple, block2]
    rw [full, prod, den, Rat.mul_div_cancel (Rat.ne_of_gt ht2)]
  refine ⟨rfl, rfl, rfl, h0, h1, h2, ?_, ?_, ?_, ?_⟩
  · simp [denom, through]; grind
  · rw [den]; exact ht2
  · have := Rat.mul_lt_mul_of_pos_left hlt ht2
    simp only [power, simple, through, block2]
    grind
  · rw [eq, eb]
    simpa [power] using hlt

/-- Any positive rational tolerance admits lossless reciprocal designs
whose reflection amplitudes are below the tolerance yet reverse power order. -/
theorem arbitrarily_weak (ε : Rat) (he : 0 < ε) :
    ∃ r t : Rat, 0 < r ∧ r < ε ∧ 0 < t ∧ t < 1 ∧
      Flips through (block2 (-r) t) (block2 r t) := by
  obtain ⟨p, hp, hp1, heps⟩ : ∃ p : Rat, 0 < p ∧ p < 1 ∧ p+p < ε := by
    by_cases h : ε < 1
    · have h4 : (0 : Rat) < 4 := by decide
      have eq := Rat.div_mul_cancel (a := ε) (Rat.ne_of_gt h4)
      exact ⟨ε/4, by grind, by grind, by grind⟩
    · have h4 : (0 : Rat) < 4 := by decide
      have eq := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt h4)
      exact ⟨1/4, by grind, by grind, by grind⟩
  let d := 1+p*p
  let r := (p+p)/d
  let t := (1-p*p)/d
  have pp := Rat.mul_pos hp hp
  have small := Rat.mul_lt_mul_of_pos_left hp1 hp
  have hd : 0 < d := by unfold d; grind
  have rp : 0 < r := (Rat.lt_div_iff hd).mpr (by grind)
  have bound : r < ε := by
    apply (Rat.div_lt_iff hd).mpr
    have := Rat.mul_pos he pp
    unfold d
    grind
  have tp : 0 < t := (Rat.lt_div_iff hd).mpr (by grind)
  have tl : t < 1 := (Rat.div_lt_iff hd).mpr (by unfold d; grind)
  have rd : r*d = p+p := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have td : t*d = 1-p*p := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have circle : r*r + t*t = 1 := by
    have same : (r*r + t*t)*(d*d) = d*d := by
      calc
        _ = (r*d)*(r*d) + (t*d)*(t*d) := by grind
        _ = d*d := by rw [rd, td]; unfold d; grind
    have cn := Rat.mul_div_cancel (a := r*r + t*t) (Rat.ne_of_gt (Rat.mul_pos hd hd))
    have co := Rat.mul_div_cancel (a := 1) (Rat.ne_of_gt (Rat.mul_pos hd hd))
    rw [same] at cn
    rw [Rat.one_mul] at co
    exact cn.symm.trans co
  exact ⟨r,t,rp,bound,tp,tl,reversal r t tp tl circle⟩

theorem example_40_401 :
    Flips through (block2 (-(40/401)) (399/401)) (block2 (40/401) (399/401)) := by
  have hd : (0 : Rat) < 401 := by decide
  have hr := Rat.div_mul_cancel (a := 40) (Rat.ne_of_gt hd)
  have ht := Rat.div_mul_cancel (a := 399) (Rat.ne_of_gt hd)
  apply reversal
  · grind
  · grind
  · grind

/-- The steady-state equation actually has a solution whenever the denominator is nonzero. -/
theorem waves_exist (q s : Port) (hd : denom q s ≠ 0) :
    ∃ w : Rat, w = q.s21 + q.s22 * (s.s11*w) ∧ s.s21*w = full q s := by
  let w := q.s21 / denom q s
  have hw : w * denom q s = q.s21 := Rat.div_mul_cancel hd
  unfold denom at hw
  have steady : w = q.s21 + q.s22 * (s.s11*w) := by grind
  exact ⟨w, steady, from_waves q s w steady hd⟩

private theorem compare_ratios (a b x y : Rat) (hx : 0 < x) (hy : 0 < y) :
    b / y < a / x ↔ b*x < a*y := by
  have same : (a/x*y)*x = a*y := by
    have := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt hx)
    grind
  rw [Rat.div_lt_iff hy, ← Rat.mul_lt_mul_right hx, same]

/-- Exact stability criterion for an independent interval model.
a,b are single-pass magnitudes. The two feedback denominators vary independently
in [1-ρ,1+ρ]. Physical realizations can impose additional correlations. -/
theorem uniform_rank_iff (a b ρ : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    (∀ x y : Rat, 1-ρ ≤ x → x ≤ 1+ρ → 1-ρ ≤ y → y ≤ 1+ρ → b/y < a/x) ↔
      ρ*(a+b) < a-b := by
  constructor
  · intro h
    have worst := h (1+ρ) (1-ρ) (by grind) (by grind) (by grind) (by grind)
    have cross := (compare_ratios a b (1+ρ) (1-ρ) (by grind) (by grind)).mp worst
    grind
  · intro margin x y lx ux ly uy
    apply (compare_ratios a b x y (by grind) (by grind)).mpr
    have upper := Rat.mul_le_mul_of_nonneg_left ux hb
    have lower := Rat.mul_le_mul_of_nonneg_left ly ha
    grind

/-- The price in received power of selecting the first design is exactly r². -/
theorem power_loss (r t : Rat) (ht : 0 < t) (hc : r*r + t*t = 1) :
    power (full (block2 (-r) t) (block2 r t)) -
      power (full through (block2 r t)) = r*r := by
  have hA : full through (block2 r t) = t := by
    rw [product_if_no_loop _ _ (by simp [through])]
    simp [simple, through, block2]
  have hB : full (block2 (-r) t) (block2 r t) = 1 := by
    have den : denom (block2 (-r) t) (block2 r t) = t*t := by
      simp only [denom, block2]
      grind
    have prod : simple (block2 (-r) t) (block2 r t) = 1 * (t*t) := by
      simp [simple, block2]
    rw [full, prod, den, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.mul_pos ht ht))]
  rw [hA, hB]
  unfold power
  grind

#print axioms power_loss
#print axioms product_if_no_loop
#print axioms waves_exist
#print axioms uniform_rank_iff
#print axioms example_40_401
#print axioms arbitrarily_weak
#print axioms from_waves

end WeakReflection
