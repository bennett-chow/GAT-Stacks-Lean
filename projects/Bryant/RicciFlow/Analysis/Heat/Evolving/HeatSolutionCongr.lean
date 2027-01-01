/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionCongr

/-! # Locality of the continuous-data heat-solution class -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Agreement on the actual closed time slab preserves the heat equation
and the initial datum, without constraining either function off the slab. -/
theorem IsHeatSolution.congr
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    {φ : M → ℝ} {u v : ℝ → M → ℝ}
    (hu : IsHeatSolution g a b φ u) (hab : a ≤ b)
    (he : ∀ t ∈ Icc a b, ∀ x, v t x = u t x) : IsHeatSolution g a b φ v := by
  apply (isHeatSolution_iff_potential_zero g a b φ v).mpr
  exact ((isHeatSolution_iff_potential_zero g a b φ u).mp hu).congr hab he

end RicciFlow.Analysis.Heat.Evolving
