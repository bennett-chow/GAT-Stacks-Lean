/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distance to affine planes and their affine images -/

namespace AffineSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (s : AffineSubspace ℝ E) [Nonempty s] [s.direction.HasOrthogonalProjection]

/-- The ambient affine projection has the direction projection as linear part
and the projection of the origin as its offset. -/
theorem orthogonalProjection_eq_starProjection_add (x : E) :
    (EuclideanGeometry.orthogonalProjection s x : E) =
      s.direction.starProjection x + (EuclideanGeometry.orthogonalProjection s 0 : E) := by
  let a : E := (Classical.arbitrary s : E)
  have ha : a ∈ s := (Classical.arbitrary s).property
  have hp (z : E) : (EuclideanGeometry.orthogonalProjection s z : E) =
      s.direction.starProjection (z - a) + a := by
    simpa only [Submodule.starProjection_apply, vsub_eq_sub, vadd_eq_add] using
      EuclideanGeometry.orthogonalProjection_apply_mem s ha (p := z)
  rw [hp x, hp 0, map_sub, map_sub, map_zero]
  abel

/-- The normal component of a point relative to an affine plane is computed
after subtracting a point of that plane. -/
theorem orthogonalProjection_add_normal_eq_self {a : E} (ha : a ∈ s) (x : E) :
    (EuclideanGeometry.orthogonalProjection s x : E) +
      s.directionᗮ.starProjection (x - a) = x := by
  have hp : (EuclideanGeometry.orthogonalProjection s x : E) =
      s.direction.starProjection (x - a) + a := by
    simpa only [Submodule.starProjection_apply, vsub_eq_sub, vadd_eq_add] using
      EuclideanGeometry.orthogonalProjection_apply_mem s ha (p := x)
  rw [hp, Submodule.starProjection_orthogonal_val]
  abel

/-- Distance to an affine subspace is the norm of the normal component relative
to any point of the subspace. -/
theorem infDist_eq_norm_starProjection_orthogonal {a : E} (ha : a ∈ s) (x : E) :
    Metric.infDist x (s : Set E) = ‖s.directionᗮ.starProjection (x - a)‖ := by
  have hp : (EuclideanGeometry.orthogonalProjection s x : E) =
      s.direction.starProjection (x - a) + a := by
    simpa only [Submodule.starProjection_apply, vsub_eq_sub, vadd_eq_add] using
      EuclideanGeometry.orthogonalProjection_apply_mem s ha (p := x)
  rw [← EuclideanGeometry.dist_orthogonalProjection_eq_infDist s x, hp, dist_eq_norm,
    Submodule.starProjection_orthogonal]
  change ‖x - (s.direction.starProjection (x - a) + a)‖ =
    ‖(x - a) - s.direction.starProjection (x - a)‖
  congr 1
  abel

/-- Distance to the affine translate of a subspace, expressed by its normal
orthogonal projection. -/
theorem infDist_mk'_eq_norm_starProjection_orthogonal (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] (a x : E) :
    Metric.infDist x (mk' a V : Set E) = ‖Vᗮ.starProjection (x - a)‖ := by
  let : (mk' a V).direction.HasOrthogonalProjection := by
    simpa only [direction_mk'] using (inferInstance : V.HasOrthogonalProjection)
  simpa only [direction_mk'] using
    (mk' a V).infDist_eq_norm_starProjection_orthogonal (self_mem_mk' a V) x

end AffineSubspace

open Set Metric
noncomputable section
namespace AffineSubspace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A retained affine-plane fit is stable under a pointwise error from an
actual affine map. No orthogonality or inverse of that map is required. -/
theorem infDist_map_le_of_norm_sub_le
    (L : AffineSubspace ℝ E) [Nonempty L] [L.direction.HasOrthogonalProjection]
    (A : E →ᵃ[ℝ] F) {β ε : ℝ}
    (hlinear : ∀ v : E, ‖A.linear v‖ ≤ β * ‖v‖)
    (v : E) (z : F) (herror : ‖z - A v‖ ≤ ε) :
    infDist z (L.map A : Set F) ≤ β * infDist v (L : Set E) + ε := by
  let p : E := (EuclideanGeometry.orthogonalProjection L v : E)
  have hp : p ∈ L := (EuclideanGeometry.orthogonalProjection L v).property
  have hAp : A p ∈ L.map A := AffineSubspace.mem_map.mpr ⟨p, hp, rfl⟩
  have hsub : A v - A p = A.linear (v - p) := by
    simpa only [vsub_eq_sub] using (A.linearMap_vsub v p).symm
  calc
    infDist z (L.map A : Set F) ≤ dist z (A p) := infDist_le_dist_of_mem hAp
    _ = ‖z - A p‖ := dist_eq_norm _ _
    _ ≤ ‖z - A v‖ + ‖A v - A p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + β * ‖v - p‖ := add_le_add herror (by
      rw [hsub]
      exact hlinear (v - p))
    _ = β * infDist v (L : Set E) + ε := by
      change ε + β * ‖v - (EuclideanGeometry.orthogonalProjection L v : E)‖ = _
      rw [← dist_eq_norm, EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
      exact add_comm _ _

end AffineSubspace
end
