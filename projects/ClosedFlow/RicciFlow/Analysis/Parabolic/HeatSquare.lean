/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HeatNaturalPower

/-! # The heat residual of a square -/

set_option autoImplicit false
noncomputable section
open Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exact square rule for the heat residual needs only joint C2
regularity at the selected point, with no evolution equation imposed. -/
theorem heat_residual_sq_at (g : SmoothRiemannianMetric I M)
    {u : ℝ → M → ℝ} {t : ℝ} {x : M}
    (hu : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry u) (t, x)) :
    deriv (fun r => u r x ^ 2) t - laplacian (LeviCivita g) g (fun y => u t y ^ 2) x =
      2 * u t x * (deriv (fun r => u r x) t - laplacian (LeviCivita g) g (u t) x) -
        2 * normGradSqFun g (u t) x := by
  simpa using heat_residual_pow_add_two_at g hu 0

end RicciFlow.Analysis.Parabolic
