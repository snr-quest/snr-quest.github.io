import Std

/- Algebraic building blocks for FL-002. All coefficients are rational.
   Jet stores a value and a supplied first-order variation. We assume
   the trigonometric and reciprocal variations given in the model.
   No assertions about differentiability or distributions are imported. -/
namespace Estimation

structure Jet where
  val : Rat
  slope : Rat

def prod (p q : Jet) : Jet :=
  ⟨p.val*q.val, p.slope*q.val + p.val*q.slope⟩

-- Phase divided by k. s = sin θ, c = cos θ, h = 1/(2R).
def phase (x : Rat) (s c h : Jet) : Jet :=
  let z := prod (prod c c) h
  ⟨x*s.val-x*x*z.val, x*s.slope-x*x*z.slope⟩

-- Doppler-free angle / range Fisher entries, divided by common scale.
-- The gradient columns are p*x+g*x² and b*x².
-- s,t,u denote sums of x²,x³,x⁴ over all active sensor coordinates.
def aa (p g s t u : Rat) := p*p*s + 2*p*g*t + g*g*u
def ar (p g b t u : Rat) := b*(p*t+g*u)
def rr (b u : Rat) := b*b*u

-- Generic symmetric 2×2 matrix with entries (a,c;c,b).
def gram (a c b : Rat) := a*b - c*c
def info (a c b : Rat) := gram a c b / b

end Estimation
