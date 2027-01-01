/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffinePlaneComparison

/-!
# Normal shifts and same-ball affine comparison

The normal component of a translation is the exact projection offset.
Two shifted planes retain their direction gap; the clipping estimate includes
both normal shifts and an explicit inner-anchor margin. Source:
working2026-10-26-v82, Chapter6, `l:reifenberg:normal_shift_comparison`.
-/

open Set Metric EuclideanGeometry
noncomputable section
namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local instance normalShiftDirectionProjection (P : Submodule ℝ E)
    [P.HasOrthogonalProjection] (a : E) : (mk' a P).direction.HasOrthogonalProjection := by
  simpa only [direction_mk'] using (inferInstance : P.HasOrthogonalProjection)

/-- Changing an affine anchor changes every affine projection by the normal
component of that anchor displacement, independently of the projected point. -/
theorem orthogonalProjection_mk'_add_sub
    (P : Submodule ℝ E) [P.HasOrthogonalProjection] (a v x : E) :
    (orthogonalProjection (mk' (a + v) P) x : E) -
        (orthogonalProjection (mk' a P) x : E) = Pᗮ.starProjection v := by
  have hp (b : E) : (orthogonalProjection (mk' b P) x : E) =
      P.starProjection (x - b) + b := by
    have hb : (orthogonalProjection (mk' b P) x : E) =
        (mk' b P).direction.starProjection (x - b) + b := by
      simpa only [Submodule.starProjection_apply, vsub_eq_sub, vadd_eq_add] using
        orthogonalProjection_apply_mem (mk' b P) (self_mem_mk' b P) (p := x)
    simpa only [direction_mk'] using hb
  rw [hp, hp, Submodule.starProjection_orthogonal_val]
  simp only [map_sub, map_add]
  abel

/-- Projection displacement for parallel affine planes is exactly the normal
anchor displacement; tangential shifts have no effect. -/
theorem dist_orthogonalProjection_mk'_add
    (P : Submodule ℝ E) [P.HasOrthogonalProjection] (a v x : E) :
    dist (orthogonalProjection (mk' (a + v) P) x : E)
      (orthogonalProjection (mk' a P) x : E) = ‖Pᗮ.starProjection v‖ := by
  rw [dist_eq_norm, orthogonalProjection_mk'_add_sub]

/-- Direction and raw affine-projection bounds persist under two independent
normal shifts, with the exact additive shift errors. An actual anchor of the
shifted first plane and its explicit half-ball margin justify clipping BOTH
shifted planes by the SAME open ball. -/
theorem hausdorffEDist_inter_ball_le_of_shifted_projection_bounds
    (P Q : Submodule ℝ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (a b v w : E) {x z a₀ : E} {R β γ : ℝ}
    (hR : 0 < R) (ha₀ : a₀ ∈ mk' (a + v) P)
    (hgap : ‖P.starProjection - Q.starProjection‖ ≤ γ)
    (hoff : dist (orthogonalProjection (mk' a P) z : E)
      (orthogonalProjection (mk' b Q) z : E) ≤ β)
    (hmargin : dist a₀ x + (β + ‖Pᗮ.starProjection v‖ + ‖Qᗮ.starProjection w‖) +
        γ * dist a₀ z ≤ R / 2) :
    hausdorffEDist ((mk' (a + v) P : Set E) ∩ ball x R)
      ((mk' (b + w) Q : Set E) ∩ ball x R) ≤
        ENNReal.ofReal (4 * (β + ‖Pᗮ.starProjection v‖ + ‖Qᗮ.starProjection w‖ +
          γ * (R + dist x z))) := by
  have hoff' : dist (orthogonalProjection (mk' (a + v) P) z : E)
      (orthogonalProjection (mk' (b + w) Q) z : E) ≤
        β + ‖Pᗮ.starProjection v‖ + ‖Qᗮ.starProjection w‖ := by
    calc
      dist (orthogonalProjection (mk' (a + v) P) z : E)
          (orthogonalProjection (mk' (b + w) Q) z : E) ≤
          dist (orthogonalProjection (mk' (a + v) P) z : E)
            (orthogonalProjection (mk' a P) z : E) +
          dist (orthogonalProjection (mk' a P) z : E)
            (orthogonalProjection (mk' (b + w) Q) z : E) := dist_triangle _ _ _
      _ ≤ dist (orthogonalProjection (mk' (a + v) P) z : E)
            (orthogonalProjection (mk' a P) z : E) +
          (dist (orthogonalProjection (mk' a P) z : E)
            (orthogonalProjection (mk' b Q) z : E) +
          dist (orthogonalProjection (mk' b Q) z : E)
            (orthogonalProjection (mk' (b + w) Q) z : E)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
      _ = ‖Pᗮ.starProjection v‖ +
          (dist (orthogonalProjection (mk' a P) z : E)
            (orthogonalProjection (mk' b Q) z : E) + ‖Qᗮ.starProjection w‖) := by
        rw [dist_orthogonalProjection_mk'_add, dist_comm
          (orthogonalProjection (mk' b Q) z : E), dist_orthogonalProjection_mk'_add]
      _ ≤ β + ‖Pᗮ.starProjection v‖ + ‖Qᗮ.starProjection w‖ := by linarith only [hoff]
  exact (mk' (a + v) P).hausdorffEDist_inter_ball_le_of_projection_bounds
    (mk' (b + w) Q) hR ha₀ (by simpa only [direction_mk'] using hgap) hoff' hmargin

end AffineSubspace
end
