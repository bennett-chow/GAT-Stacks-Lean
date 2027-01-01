import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.ConnectedComponents
import DifferentialGeometry.Geometry.Boundary.Manifold.Basic

/-! # The boundary manifold is the actual topological frontier -/
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} [NeZero n] {K : Set M}

/-- The boundary manifold of a closed smooth domain is homeomorphic to its
literal ambient frontier. Both directions keep the ambient point unchanged. -/
def boundaryFrontierHomeomorph (C : SmoothBoundaryAtlas I n K) (hK : IsClosed K) :
    let _ := C.toChartedSpace
    BoundaryManifold (𝓡∂ n) K ≃ₜ frontier K := by
  let _ := C.toChartedSpace
  refine
    { toFun := fun x => ⟨x.val.val,
        (C.ambientChart_eq_zero_iff_mem_frontier x.val).mp ((C.isBoundaryPoint_iff x.val).mp x.property)⟩
      invFun := fun x => ⟨⟨x.val,hK.frontier_subset x.property⟩,
        (C.isBoundaryPoint_iff _).mpr ((C.ambientChart_eq_zero_iff_mem_frontier _).mpr x.property)⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  · exact (continuous_subtype_val.subtype_mk _).subtype_mk _

@[simp]
theorem boundaryFrontierHomeomorph_apply_val
    (C : SmoothBoundaryAtlas I n K) (hK : IsClosed K) :
    let _ := C.toChartedSpace
    ∀ x : BoundaryManifold (𝓡∂ n) K, (C.boundaryFrontierHomeomorph hK x).val = x.val.val := by
  let _ := C.toChartedSpace
  dsimp only
  intro x
  rfl

@[simp]
theorem boundaryFrontierHomeomorph_symm_apply_val
    (C : SmoothBoundaryAtlas I n K) (hK : IsClosed K) :
    let _ := C.toChartedSpace
    ∀ x : frontier K, ((C.boundaryFrontierHomeomorph hK).symm x).val.val = x.val := by
  let _ := C.toChartedSpace
  dsimp only
  intro x
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
