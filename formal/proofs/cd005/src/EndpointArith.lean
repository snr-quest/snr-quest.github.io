import EndpointDefs
set_option linter.all false

set_option allowUnsafeReducibility true
attribute [reducible] Nat.sqrt Nat.sqrt.iter
set_option maxRecDepth 400000
set_option maxHeartbeats 2000000

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
open CD005Scalar CD005Interval CD005Crossing

namespace CD005Crossing

/-- Scaled integer multiplication inequality transferred to `qval`. -/
lemma qval_mul_lt_mul {a b c d : Int} (h : a * c < b * d) :
    qval a * qval c < qval b * qval d := by
  have hR : ((a * c : Int) : ℝ) < ((b * d : Int) : ℝ) := by exact_mod_cast h
  rw [Int.cast_mul, Int.cast_mul] at hR
  have hS : (0 : ℝ) < (SCALE : ℝ) := by exact_mod_cast SCALE_pos
  have hS2 : (0 : ℝ) < (SCALE : ℝ) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hS)
  unfold qval RSCALE
  calc
    ((a : ℝ) / (SCALE : ℝ)) * ((c : ℝ) / (SCALE : ℝ))
        = ((a : ℝ) * (c : ℝ)) / ((SCALE : ℝ) ^ 2) := by
          field_simp [ne_of_gt hS]
    _ < ((b : ℝ) * (d : ℝ)) / ((SCALE : ℝ) ^ 2) :=
          div_lt_div_of_pos_right hR hS2
    _ = ((b : ℝ) / (SCALE : ℝ)) * ((d : ℝ) / (SCALE : ℝ)) := by
          field_simp [ne_of_gt hS]

/-- sLo endpoint certificate: `I0hi * Ihi < Jlo^2` in scaled integers. -/
lemma qval_cert_sLo {Jlo Ihi I0hi : Int} (h : I0hi * Ihi < Jlo * Jlo) :
    qval I0hi * qval Ihi < (qval Jlo) ^ 2 := by
  have hh := qval_mul_lt_mul (a := I0hi) (c := Ihi) (b := Jlo) (d := Jlo) h
  simpa [sq] using hh

/-- sHi endpoint certificate: clearing denominators in the rational comparison. -/
lemma qval_cert_sHi {Jhi Ilo Nabs I0lo : Int}
    (hIlo : (0 : Int) < Ilo)
    (hcert : 400 * Jhi ^ 2 * Ilo + 20 * Jhi * Nabs * Ilo + SCALE * Nabs ^ 2
      < 400 * I0lo * Ilo ^ 2) :
    (qval Jhi) ^ 2 / qval Ilo + qval Jhi * (qval Nabs / (20 * qval Ilo))
      + (qval Nabs / (20 * qval Ilo)) ^ 2 < qval I0lo := by
  have hIloR : (0 : ℝ) < (Ilo : ℝ) := by exact_mod_cast hIlo
  have hS : (0 : ℝ) < (SCALE : ℝ) := by exact_mod_cast SCALE_pos
  have hcertR : (400 : ℝ) * (Jhi : ℝ) ^ 2 * (Ilo : ℝ)
      + 20 * (Jhi : ℝ) * (Nabs : ℝ) * (Ilo : ℝ)
      + (SCALE : ℝ) * (Nabs : ℝ) ^ 2
      < 400 * (I0lo : ℝ) * (Ilo : ℝ) ^ 2 := by
    exact_mod_cast hcert
  have hSn : (SCALE : ℝ) ≠ 0 := ne_of_gt hS
  have hIn : (Ilo : ℝ) ≠ 0 := ne_of_gt hIloR
  unfold qval RSCALE
  field_simp [hSn, hIn]
  nlinarith [hcertR]

end CD005Crossing
