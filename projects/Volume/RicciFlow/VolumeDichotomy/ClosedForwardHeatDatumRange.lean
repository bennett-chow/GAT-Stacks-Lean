/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardHeatDatum

/-! # Zero transplantation preserves the original compact datum's range -/
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N]

/-- The outside value is the genuine zero extension, so the datum keeps its
constant nonnegative range on the whole closed source. -/
theorem closedForwardDatum_mem_Icc
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    {φ : M → ℝ} {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ x, φ x ∈ Icc 0 C) (y : N) :
    closedForwardDatum Φ φ y ∈ Icc 0 C := by
  classical
  unfold closedForwardDatum transportedScalar spatialZeroExtension
  split_ifs
  · exact hφ _
  · exact ⟨le_rfl, hC⟩

end RicciFlow.VolumeDichotomy
