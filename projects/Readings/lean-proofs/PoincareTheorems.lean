import DifferentialGeometry.Topology.ThreeManifold.Poincare

/-!
# The two Poincaré theorems

A reader of Chapter 15 can run these statements with Lean 4.35.0-rc3 and
qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
The imported proofs construct the smooth extinction history and, for the
topological statement, supply a compatible smooth atlas.
-/

set_option autoImplicit false

open scoped Manifold ContDiff

namespace RicciFlowBook.Poincare
universe u

/-- A closed simply connected topological three-manifold is homeomorphic to the unit sphere. -/
theorem topological (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  exact DifferentialGeometry.Topology.poincare_conjecture M

/-- With a given smooth atlas the identification with the sphere can be chosen smooth. -/
theorem smooth (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  exact DifferentialGeometry.Topology.smooth_poincare_conjecture M

#print axioms topological
#print axioms smooth

end RicciFlowBook.Poincare
