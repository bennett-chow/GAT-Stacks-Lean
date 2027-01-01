import IndexTheory.Topology.BoundaryModel
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Collar
import IndexTheory.Topology.BallDomainAtlas
import IndexTheory.Topology.BoundaryFrontierHomeomorph
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Maps
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Boundary
import DifferentialGeometry.Geometry.Boundary.SmoothFactorization

/-! # Actual chart spheres as boundaries of chart balls -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Boundary
namespace DifferentialGeometry.Topology.BallChart
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M]
  (c : BallChart (n+1) (𝓡 (n+1)) M)
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

omit [IsManifold (𝓡 (n+1)) ∞ M] in
/-- The frontier of a closed chart ball is its actual chart sphere. -/
theorem frontier_closedBall_image :
    frontier (c.chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) =
      c.chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 := by
  rw [← c.chart.image_frontier_of_isCompact (isCompact_closedBall _ _)
    ((closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans c.closedBall_subset_source),
    frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]

/-- The parametrization of an actual chart sphere is a diffeomorphism onto the
boundary of the actual closed chart ball. -/
def closedBallBoundaryDiffeomorph :
    let C := c.closedBallAtlas
    let _ := C.toChartedSpace
    let _ := C.isManifold
    sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 ≃ₘ⟮𝓡 n,
      HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))⟯
      BoundaryManifold (𝓡∂ (n+1))
        (c.chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := by
  let C := c.closedBallAtlas
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let e := C.boundaryFrontierHomeomorph c.isCompact_closedBall_image.isClosed
  have ht (x : BoundaryManifold (𝓡∂ (n+1))
      (c.chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
      x.val.val ∈ c.chart.target := by
    obtain ⟨z,hz,hzx⟩ := x.val.property
    rw [← hzx]
    exact c.chart.map_source' (c.closedBall_subset_source
      (closedBall_subset_closedBall (by norm_num) hz))
  have hs (x : BoundaryManifold (𝓡∂ (n+1))
      (c.chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
      c.chart.symm x.val.val ∈ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 := by
    have hx := (e x).property
    simp only [c.frontier_closedBall_image] at hx
    obtain ⟨z,hz,hzx⟩ := hx
    change c.chart z = x.val.val at hzx
    change c.chart.symm x.val.val ∈ _
    rw [← hzx]
    exact (c.chart.left_inv (c.sphere_subset_source hz)).symm ▸ hz
  refine {
    toFun := fun z => e.symm ⟨c.chart z.val,by
      rw [c.frontier_closedBall_image]
      exact mem_image_of_mem c.chart z.property⟩
    invFun := fun x => ⟨c.chart.symm x.val.val,hs x⟩
    left_inv := fun z => Subtype.ext (c.chart.left_inv (c.sphere_subset_source z.property))
    right_inv := fun x => Subtype.ext (Subtype.ext (c.chart.right_inv (ht x)))
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · apply contMDiff_boundaryInclusion_comp_iff.mp
    apply (C.contMDiff_iff_subtype_val _).mpr
    intro z
    exact (c.chart.contMDiffOn_toFun.contMDiffAt
      (c.chart.open_source.mem_nhds (c.sphere_subset_source z.property))).comp z
        (contMDiff_coe_sphere z)
  · apply ContMDiff.codRestrict_sphere
    intro x
    exact (c.chart.contMDiffOn_invFun.contMDiffAt
      (c.chart.open_target.mem_nhds (ht x))).comp x
        ((C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) x)

@[simp]
theorem closedBallBoundaryDiffeomorph_apply_val
    (z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :
    let C := c.closedBallAtlas
    let _ := C.toChartedSpace
    let _ := C.isManifold
    (c.closedBallBoundaryDiffeomorph z).val.val = c.chart z.val := rfl

@[simp]
theorem closedBallBoundaryDiffeomorph_symm_apply_val :
    let C := c.closedBallAtlas
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ x : BoundaryManifold (𝓡∂ (n+1))
      (c.chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1),
      (c.closedBallBoundaryDiffeomorph.symm x).val = c.chart.symm x.val.val := by
  let C := c.closedBallAtlas
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x
  rfl

end DifferentialGeometry.Topology.BallChart
