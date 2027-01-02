import ScalarWindow
set_option linter.all false

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace CD005Scalar

/-- The concrete scalar obligation: the two explicit Abelian period integrals
`Is`, `Js` admit the branch functions `cstar < cmin < c0` satisfying the
`WindowData` certificate.  This is the single remaining scalar theorem; it is
discharged by the interval-quadrature certificate of REPORT.md. -/
def ConcreteWindow : Prop :=
  ∃ cstar cmin c0 : ℝ → ℝ, WindowData Is Js cstar cmin c0

/-- Transfer of the concrete scalar obligation to the final scalar
conclusion, phrased with the concrete period functions `Is`, `Js` and branch
rates `Phis`. -/
theorem concrete_window_main (h : ConcreteWindow) :
    ∃ s0 : ℝ, sLo < s0 ∧ s0 < sHi ∧
      (∃ cstar cmin c0 : ℝ → ℝ,
        WindowData Is Js cstar cmin c0 ∧
        HOf Is Js cstar c0 s0 = 0 ∧
        (∀ s ∈ Set.Icc sLo sHi, 0 < HOf Is Js cstar c0 s →
          ∀ c ∈ Set.Icc (Abar s) (c0 s), c ≠ cstar s →
            Phis c s < Phis (cstar s) s) ∧
        (∀ s ∈ Set.Icc sLo sHi, HOf Is Js cstar c0 s < 0 →
          ∀ c ∈ Set.Icc (Abar s) (c0 s), c ≠ c0 s →
            Phis c s < Phis (c0 s) s) ∧
        0 < branchX (Is (cstar s0) s0) ∧ 0 < branchX (Is (c0 s0) s0) ∧
        ((29 : ℝ) / 10 < branchX (Is (c0 s0) s0) / branchX (Is (cstar s0) s0) ∧
          branchX (Is (c0 s0) s0) / branchX (Is (cstar s0) s0) < (31 : ℝ) / 10)) := by
  obtain ⟨cstar, cmin, c0, hW⟩ := h
  obtain ⟨s0, hlo, hhi, hH0, hmaxs, hmax0, hX1, hX0, hrat, _⟩ :=
    window_main Is Js cstar cmin c0 hW
  refine ⟨s0, hlo, hhi, cstar, cmin, c0, hW, hH0, ?_, ?_, hX1, hX0, hrat⟩
  · intro s hs hH c hc hne
    simpa [PhiOf, Phis] using hmaxs s hs hH c hc hne
  · intro s hs hH c hc hne
    simpa [PhiOf, Phis] using hmax0 s hs hH c hc hne

/-- The six kinds of `WindowData` obligations for the concrete periods
`Is`, `Js`, displayed as separate predicates for the certificate checklist. -/
def ObligationBranches (cstar cmin c0 : ℝ → ℝ) : Prop :=
  ∀ s ∈ Set.Icc sLo sHi, Abar s < cstar s ∧ cstar s < cmin s ∧ cmin s < c0 s

def ObligationPositivity (c0 : ℝ → ℝ) : Prop :=
  ∀ s ∈ Set.Icc sLo sHi, ∀ c ∈ Set.Icc (Abar s) (c0 s), 0 < Is c s

def ObligationMonotonicity (cstar cmin c0 : ℝ → ℝ) : Prop :=
  (∀ s ∈ Set.Icc sLo sHi, ∀ a b : ℝ, Abar s ≤ a → a < b → b ≤ cstar s →
      PhiOf Is Js a s < PhiOf Is Js b s) ∧
    (∀ s ∈ Set.Icc sLo sHi, ∀ a b : ℝ, cstar s ≤ a → a < b → b ≤ cmin s →
      PhiOf Is Js b s < PhiOf Is Js a s) ∧
    (∀ s ∈ Set.Icc sLo sHi, ∀ a b : ℝ, cmin s ≤ a → a < b → b ≤ c0 s →
      PhiOf Is Js a s < PhiOf Is Js b s)

def ObligationCrossing (cstar c0 : ℝ → ℝ) : Prop :=
  ∃ s0 : ℝ, sLo < s0 ∧ s0 < sHi ∧ HOf Is Js cstar c0 s0 = 0 ∧
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t : ℝ, sLo ≤ t → t < s0 → s0 - δ < t → 0 < HOf Is Js cstar c0 t) ∧
      (∀ t : ℝ, s0 < t → t ≤ sHi → t < s0 + δ → HOf Is Js cstar c0 t < 0)

def ObligationRatio (cstar c0 : ℝ → ℝ) : Prop :=
  ∀ s ∈ Set.Icc sLo sHi, HOf Is Js cstar c0 s = 0 →
    ((44827056174 : ℝ) / 10000000000 ≤ Is (cstar s) s ∧
      Is (cstar s) s ≤ (45613667381 : ℝ) / 10000000000 ∧
      (5094014022 : ℝ) / 10000000000 ≤ Is (c0 s) s ∧
      Is (c0 s) s ≤ (5156705660 : ℝ) / 10000000000)

def ObligationContinuity (cstar c0 : ℝ → ℝ) : Prop :=
  ContinuousOn (fun s => Is (cstar s) s) (Set.Icc sLo sHi) ∧
    ContinuousOn (fun s => Is (c0 s) s) (Set.Icc sLo sHi)

/-- The concrete obligation is exactly the conjunction of the six checklist
predicates. -/
theorem concreteWindow_components (cstar cmin c0 : ℝ → ℝ) :
    WindowData Is Js cstar cmin c0 ↔
      ObligationBranches cstar cmin c0 ∧
      ObligationMonotonicity cstar cmin c0 ∧ ObligationCrossing cstar c0 ∧
      ObligationRatio cstar c0 ∧ ObligationContinuity cstar c0 := by
  constructor
  · intro h
    exact ⟨h.hdom, ⟨h.hup1, h.hdown, h.hup2⟩, h.hcross, h.hratio,
      h.hcont_star, h.hcont_0⟩
  · intro h
    obtain ⟨h1, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h3.1, h3.2.1, h3.2.2, h4, h5, h6, h7⟩

end CD005Scalar
