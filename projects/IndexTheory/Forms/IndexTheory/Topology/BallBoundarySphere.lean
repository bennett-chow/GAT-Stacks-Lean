import IndexTheory.Topology.BoundaryModel
import IndexTheory.Topology.BallDomainAtlas
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.ConnectedComponents
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Maps
import DifferentialGeometry.Geometry.Boundary.SmoothFactorization
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # The actual unit sphere is the boundary of the unit closed ball -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Boundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ}
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
  ⟨by simp⟩

variable (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1)
  (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1))

/-- The intrinsic boundary consists exactly of the ambient unit vectors. -/
theorem closedBall_isBoundaryPoint_iff
    (x : closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :
    let _ := C.toChartedSpace
    (𝓡∂ (n+1)).IsBoundaryPoint x ↔ ‖x.val‖ = 1 := by
  let _ := C.toChartedSpace
  have h := C.isBoundaryPoint_iff_mem_frontier C.ambientChart_eq_zero_iff_mem_frontier x
  dsimp only at h ⊢
  rw [h, frontier_closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) (by norm_num : (1 : ℝ) ≠ 0)]
  exact mem_sphere_zero_iff_norm

/-- The diffeomorphism is the literal identity on ambient points in both directions. -/
def closedBallBoundaryDiffeomorph :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 ≃ₘ⟮𝓡 n,
      HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))⟯
      BoundaryManifold (𝓡∂ (n+1)) (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  exact {
    toFun z := ⟨⟨z.val, sphere_subset_closedBall z.property⟩,
      (C.closedBall_isBoundaryPoint_iff _).mpr (mem_sphere_zero_iff_norm.mp z.property)⟩
    invFun y := ⟨y.val.val, mem_sphere_zero_iff_norm.mpr
      ((C.closedBall_isBoundaryPoint_iff y.val).mp y.property)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    contMDiff_toFun := by
      apply contMDiff_boundaryInclusion_comp_iff.mp
      apply (C.contMDiff_iff_subtype_val _).mpr
      exact contMDiff_coe_sphere
    contMDiff_invFun := (C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff).codRestrict_sphere _
  }

@[simp] theorem closedBallBoundaryDiffeomorph_val
    (z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    (C.closedBallBoundaryDiffeomorph z).val.val = z.val := rfl

@[simp] theorem closedBallBoundaryDiffeomorph_symm_val :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ y : BoundaryManifold (𝓡∂ (n+1)) (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1),
      (C.closedBallBoundaryDiffeomorph.symm y).val = y.val.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro y
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
