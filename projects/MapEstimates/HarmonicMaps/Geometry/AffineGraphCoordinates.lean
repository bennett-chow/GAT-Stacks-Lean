/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffineDistance

/-!
# Coordinates of points on affine normal graphs

An ambient base point need not lie in the reference affine plane. Centering the
tangent coordinates at its affine projection still recovers the tangent
parameter by projecting the displacement from the ambient base point. This
also controls that parameter by the ambient distance used in clipped charts.
-/
open EuclideanGeometry Metric

namespace AffineSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : AffineSubspace ℝ E) [P.direction.HasOrthogonalProjection]

/-- Distance to the reference affine plane is the length of the normal
coordinate, independently of the tangent coordinate and choice of origin. -/
theorem infDist_graph_point_eq_norm (a : P) (v : P.direction) (w : P.directionᗮ) :
    infDist ((a : E) + (v : E) + (w : E)) (P : Set E) = ‖w‖ := by
  let : Nonempty P := ⟨a⟩
  rw [P.infDist_eq_norm_starProjection_orthogonal a.property]
  have hsub : (a : E) + (v : E) + (w : E) - a = (v : E) + (w : E) := by abel
  rw [hsub, map_add,
    P.directionᗮ.starProjection_apply_eq_zero_iff.mpr
      (P.direction.le_orthogonal_orthogonal v.property),
    P.directionᗮ.starProjection_mem_subspace_eq_self, zero_add]
  rfl

variable [Nonempty P]

/-- A graph centered at the affine projection of `b` has tangent parameter `v`
even when the displacement is measured from `b`, which can lie off the plane. -/
theorem orthogonalProjectionOnto_graph_point_sub_base
    (b : E) (v : P.direction) (w : P.directionᗮ) :
    P.direction.orthogonalProjectionOnto
      ((orthogonalProjection P b : E) + (v : E) + (w : E) - b) = v := by
  have hnormal : (orthogonalProjection P b : E) - b ∈ P.directionᗮ := by
    simpa only [vsub_eq_sub] using
      orthogonalProjection_vsub_mem_direction_orthogonal P b
  have hsub : (orthogonalProjection P b : E) + (v : E) + (w : E) - b =
      ((orthogonalProjection P b : E) - b) + ((v : E) + (w : E)) := by abel
  rw [hsub, map_add, map_add,
    P.direction.orthogonalProjectionOnto_apply_of_mem_orthogonal hnormal,
    P.direction.orthogonalProjectionOnto_mem_subspace_eq_self,
    P.direction.orthogonalProjectionOnto_apply_of_mem_orthogonal w.property,
    add_zero, zero_add]

/-- Membership in an ambient ball bounds the tangent coordinate of a graph
point by the same radius; no assumption that its center lies on the plane occurs. -/
theorem norm_tangent_le_dist_graph_point
    (b : E) (v : P.direction) (w : P.directionᗮ) :
    ‖v‖ ≤ dist ((orthogonalProjection P b : E) + (v : E) + (w : E)) b := by
  have h := P.direction.norm_orthogonalProjectionOnto_apply_le
    ((orthogonalProjection P b : E) + (v : E) + (w : E) - b)
  rw [P.orthogonalProjectionOnto_graph_point_sub_base] at h
  simpa only [dist_eq_norm] using h

/-- One nearby graph point and its normal height control the offset of an
ambient base point from the reference plane. -/
theorem dist_projection_le_dist_graph_point_add
    (b : E) (a : P) (v : P.direction) (w : P.directionᗮ) :
    dist b (orthogonalProjection P b : E) ≤
      dist b ((a : E) + (v : E) + (w : E)) + ‖w‖ := by
  calc
    dist b (orthogonalProjection P b : E) = infDist b (P : Set E) :=
      dist_orthogonalProjection_eq_infDist P b
    _ ≤ infDist ((a : E) + (v : E) + (w : E)) (P : Set E) +
        dist b ((a : E) + (v : E) + (w : E)) := infDist_le_infDist_add_dist
    _ = dist b ((a : E) + (v : E) + (w : E)) + ‖w‖ := by
      rw [P.infDist_graph_point_eq_norm]
      exact add_comm _ _

end AffineSubspace
