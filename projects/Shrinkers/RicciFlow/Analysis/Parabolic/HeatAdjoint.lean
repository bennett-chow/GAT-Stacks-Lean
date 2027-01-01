/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Family.Defs
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-!
# The heat adjoint for an evolving Riemannian volume

For the actual metric family, the volume rate is half the trace of its time
derivative. Thus the formal adjoint of `∂t - Δ` is `-∂t - Δ - θ`.
The definition itself asserts no regularity, equation, or integration identity.
-/

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold

namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The formal adjoint of the heat operator for the actual evolving volume. -/
def heatAdjoint (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    (t : ℝ) (x : M) : ℝ :=
  -deriv (fun s => u s x) t - laplacian (LeviCivita (g t)) (g t) (u t) x -
    (1 / 2) * traceTimeDerivMetric (I := I) g t x * u t x

end RicciFlow.Analysis.Parabolic
