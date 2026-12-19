import Std

/- SNR Quest pilot. Independent algebra check inspired by the S01 near-field ULA
   model in Zhao et al., doi:10.1038/s44459-026-00090-7.
   This file checks the rational coefficient identity and inversion conditions.
   It does not formalize Gaussian statistics, trigonometry or spherical propagation.

   a = common information scale, x = d*cos(theta)
   g, b = the m^2 coefficients of the angle and range derivatives,
   s,t,u = sums of m^2,m^3,m^4, respectively.
-/
namespace S01Fisher

def ftt (a x g s t u : Rat) := a*(x*x*s + 2*x*g*t + g*g*u)
def ftr (a x g b t u : Rat) := a*b*(x*t + g*u)
def frr (a b u : Rat) := a*b*b*u
def det (a x g b s t u : Rat) :=
  ftt a x g s t u * frr a b u - ftr a x g b t u * ftr a x g b t u

theorem determinant (a x g b s t u : Rat) :
    det a x g b s t u = (a*b*b)*(a*x*x*(s*u-t*t)) := by
  unfold det ftt frr ftr
  grind

/-- Joint angle/range inverse (1,1) entry loses the g and b terms.
    The nonzero determinant hypothesis is essential for an inverse. -/
theorem angle_entry (a x g b s t u : Rat) (h : det a x g b s t u ≠ 0) :
    frr a b u / det a x g b s t u = u / (a*x*x*(s*u-t*t)) := by
  let d := a*x*x*(s*u-t*t)
  have hd : d ≠ 0 := by
    intro hz
    have hf : det a x g b s t u = (a*b*b)*d := determinant a x g b s t u
    rw [hz, Rat.mul_zero] at hf
    exact h hf
  have he : (u/d)*det a x g b s t u = frr a b u := by
    have hf : det a x g b s t u = (a*b*b)*d := determinant a x g b s t u
    rw [hf]
    have hc : (u/d)*d = u := Rat.div_mul_cancel hd
    unfold frr
    grind
  rw [← he, Rat.mul_div_cancel h]

/-- At M=2 with indices 0,1 all three power sums are 1. -/
theorem two_sensors_singular (a x g b : Rat) :
    det a x g b 1 1 1 = 0 := by
  rw [determinant]
  grind

#print axioms determinant
#print axioms angle_entry
#print axioms two_sensors_singular
end S01Fisher
