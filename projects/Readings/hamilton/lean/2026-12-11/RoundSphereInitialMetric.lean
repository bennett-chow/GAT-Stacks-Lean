/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.RoundSphere
import DifferentialGeometry.Geometry.Curvature.Metric.Conditions
import DifferentialGeometry.Topology.ThreeManifold.Closed
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

/-! # The unit round three-sphere as initial data for Hamilton's theorem -/

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff

private instance unitSphereAmbientRank :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- The unit round three-sphere satisfies the geometric hypotheses of Hamilton's theorem. -/
theorem unitSphereThree_hamilton_initial_metric :
    isClosedThreeManifold (I := 𝓡 3) (M := SphereThree) ∧
    positiveRicciMetric (I := 𝓡 3) (M := SphereThree)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) := by
  constructor
  · exact ⟨inferInstance, inferInstance, inferInstance, by simp⟩
  · intro x v hv
    rw [metricRicciAt_apply_eq_ricciTensor, ricciTensor_roundSphere]
    exact mul_pos (by norm_num) ((roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).pos x v hv)

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
