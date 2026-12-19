import Std

/- General Microwave Networks with Reflections · MW v1
   L, M, R can be different signal spaces. Ports specify outgoing waves for
   a pair of incident waves. The connection uses the same reference plane
   and normalization on both sides. No default inverse for a singular loop. -/
namespace Microwave

structure Ports (L R : Type) where
  left : L → R → L
  right : L → R → R

variable {L M R : Type}

def Coupled (q : Ports L M) (s : Ports M R) (x : L) (z : R) (w v : M) : Prop :=
  w = q.right x v ∧ v = s.left w z

def RoundTrip (q : Ports L M) (s : Ports M R) (x : L) (z : R) (w : M) : M :=
  q.right x (s.left w z)

def Transmits (q : Ports L M) (s : Ports M R) (x : L) (z : R) (y : R) : Prop :=
  ∃ w v, Coupled q s x z w v ∧ y = s.right w z

def Passive (q : Ports L R) (p : L → Rat) (u : R → Rat) : Prop :=
  ∀ x z, p (q.left x z) + u (q.right x z) ≤ p x + u z

def Lossless (q : Ports L R) (p : L → Rat) (u : R → Rat) : Prop :=
  ∀ x z, p (q.left x z) + u (q.right x z) = p x + u z

/-- Reciprocity identity with specified port pairings. No conjugation is inserted. -/
def Reciprocal (q : Ports L R) (p : L → L → Rat) (u : R → R → Rat) : Prop :=
  ∀ x z a b, p x (q.left a b) + u z (q.right a b) =
    p a (q.left x z) + u b (q.right x z)

/-- A rational scalar specialization with real scattering coefficients. -/
structure S where
  ll : Rat
  lr : Rat
  rl : Rat
  rr : Rat

def waves (q : S) : Ports Rat Rat :=
  ⟨fun x v => q.ll*x + q.lr*v, fun x v => q.rl*x + q.rr*v⟩

def loop (q s : S) := q.rr * s.ll
def det (q s : S) := 1 - loop q s
def direct (q s : S) := s.rl * q.rl
def residual (a k w : Rat) := a + k*w - w
def power (a : Rat) := a*a

/-- A pair of real rational modes. -/
abbrev Vec := Rat × Rat
structure Mat where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def act (k : Mat) (x : Vec) : Vec :=
  (k.a*x.1 + k.b*x.2, k.c*x.1 + k.d*x.2)
def feedback (k : Mat) (u w : Vec) : Prop :=
  w.1 = u.1 + (act k w).1 ∧ w.2 = u.2 + (act k w).2
def minor (k : Mat) := (1-k.a)*(1-k.d) - k.b*k.c

end Microwave
