import DifferentialGeometry.Geometry.Neck.SpatialLevelOverlap

/-!
# Two intersecting levels both lie inside the other neck

Run `lake lean OverlappingLevels.lean` in DifferentialGeometry revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f (Lean 4.35.0-rc3).
The radii below are axial coordinate widths in each neck's own normalization.
-/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace RicciFlowStacks.OverlappingLevels

universe u

-- BEGIN READER common_slabs
theorem common_slabs :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, ε ≤ η →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] (g : SmoothRiemannianMetric I3 M)
        (p q : M) (N : SpatialNeck g ε p) (N' : SpatialNeck g ε q)
        (u v : Sphere 2) (a b : ℝ), |a| ≤ 3 → |b| ≤ 3 →
        N.map (u, a) = N'.map (v, b) →
        (N.map '' (univ ×ˢ Icc (a - 1 / 100) (a + 1 / 100)) ⊆
          N'.map '' (univ ×ˢ Ioo (b - 1 / 8) (b + 1 / 8))) ∧
        (N'.map '' (univ ×ˢ Icc (b - 1 / 100) (b + 1 / 100)) ⊆
          N.map '' (univ ×ˢ Ioo (a - 1 / 8) (a + 1 / 8))) := by
  obtain ⟨η, hη, hslab⟩ := exists_spatial_neck_thin_level_slab_tolerance.{u}
  refine ⟨η, hη, ?_⟩
  intro ε hε M _ _ _ _ g p q N N' u v a b ha hb hmeet
  constructor
  · exact hslab ε hε M g p q N N' u v a b 0 ha hb (by norm_num) (by simpa using hmeet)
  · exact hslab ε hε M g q p N' N v u b a 0 hb ha (by norm_num) (by simpa using hmeet.symm)
-- END READER common_slabs

end RicciFlowStacks.OverlappingLevels
