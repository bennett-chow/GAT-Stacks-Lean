/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BamlerCurvatureRadius
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentThreeSplit

/-! # The three-split alternative of Bamler III, Proposition 17.1 -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- At dimension four and scale one, the first alternative of Bamler III, Proposition
17.1 supplies the past three-split radius used in the curvature moment argument. -/
theorem BamlerCurvatureRadiusStatement.toClosedPastThreeSplitUnitRegularity
    (h17 : BamlerCurvatureRadiusStatement E N) : ClosedPastThreeSplitUnitRegularity E N := by
  intro _ _ hdim A _
  obtain ⟨η₀,pos,atScale⟩ := h17 A
  refine ⟨η₀,pos,?_⟩
  intro η hη D S hS hD hreg K a T p window ha hK hN split
  have dim : (Module.finrank ℝ E : ℤ) - 1 = 3 := by rw [hdim]; decide
  have bound := atScale η hη S hS hD hreg K a T 1 p zero_lt_one window ha hK
    (by simpa only [one_pow] using hN) (Or.inl (dim.symm ▸ split))
  rw [mul_one] at bound
  exact (ENNReal.ofReal_mono (show η / 2 ≤ η by linarith [hη.1])).trans bound

end RicciFlow.VolumeDichotomy
