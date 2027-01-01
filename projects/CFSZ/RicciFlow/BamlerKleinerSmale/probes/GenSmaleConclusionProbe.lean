import Mathlib.Geometry.Manifold.Instances.Real
import DifferentialGeometry.Geometry.Metric.Pullback.Basic
import Mathlib.Topology.Homotopy.Equiv

open scoped Manifold ContDiff
open DifferentialGeometry

-- Syntax/type probe for the conclusion only, with a supplied topology.
-- This is not the generalized Smale theorem: the C-infinity topology and
-- roundness hypothesis still have to be supplied in its actual statement.
#check fun (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 3) M)
    (t : TopologicalSpace (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)) =>
  letI := t
  ∃ e : ContinuousMap.HomotopyEquiv
      {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M //
        DifferentialGeometry.Diffeomorph.pullbackMetric g φ = g}
      (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
    ∀ φ, e φ = φ.val
