/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)

Save this file beside lakefile.toml in DifferentialGeometry revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f and run: lake lean InitialMetric.lean
-/
import DifferentialGeometry.Topology.PiecewiseLinear.Moise352Producer
import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Geometry.Metric.Construction.Existence

open DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Book.InitialMetric

universe u

/-- Choose compatible smooth charts, a tangent orientation and a smooth metric
on the given closed simply connected topological three-manifold. -/
theorem initial_data (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] :
    ∃ charts : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      letI := charts
      ∃ smooth : IsManifold (𝓡 3) ∞ M,
        letI := smooth
        Nonempty (ManifoldOrientation (𝓡 3) M 3) ∧
        Nonempty (SmoothRiemannianMetric (𝓡 3) M) := by
  obtain ⟨charts, smooth⟩ := Topology.PiecewiseLinear.exists_isManifold_three (M := M)
  refine ⟨charts, smooth, ?_⟩
  let := charts
  let : IsManifold (𝓡 3) ∞ M := smooth
  exact ⟨Topology.Manifold.exists_manifoldOrientation_of_simply_connected
    (E := EuclideanSpace ℝ (Fin 3)) (M := M) (n := 3) (by simp),
    Geometry.nonempty_smoothRiemannianMetric (I := 𝓡 3) (M := M)⟩

end RicciFlow.Book.InitialMetric
