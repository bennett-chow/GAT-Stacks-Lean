/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Normed.Algebra.IdempotentBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Quantitative block estimates for nearby orthogonal projections

The horizontal block of the projection error is quadratic in the operator gap.
The off-diagonal block is linear. Affine offsets perpendicular to the projected
plane gain another factor of the operator gap after horizontal projection.
These estimates concern actual orthogonal projections, not almost retractions.
-/
open ContinuousLinearMap
noncomputable section
namespace Submodule
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] (P Q : Submodule 𝕜 E)
  [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

/-- Compressing a nearby orthogonal projection to the original plane has
quadratic operator error. -/
theorem norm_starProjection_compression_sub_le_sq :
    ‖P.starProjection * Q.starProjection * P.starProjection - P.starProjection‖ ≤
      ‖P.starProjection - Q.starProjection‖ ^ 2 :=
  P.isIdempotentElem_starProjection.norm_mul_mul_sub_le_sq
    Q.isIdempotentElem_starProjection P.starProjection_norm_le

/-- The quadratic compression estimate evaluated on a vector in the original plane. -/
theorem norm_starProjection_starProjection_sub_le_sq {v : E} (hv : v ∈ P) :
    ‖P.starProjection (Q.starProjection v) - v‖ ≤
      ‖P.starProjection - Q.starProjection‖ ^ 2 * ‖v‖ := by
  have hp : P.starProjection v = v := P.starProjection_eq_self_iff.mpr hv
  calc
    _ = ‖(P.starProjection * Q.starProjection * P.starProjection - P.starProjection) v‖ := by
      simp only [sub_apply, mul_apply_eq_comp, hp]
    _ ≤ ‖P.starProjection * Q.starProjection * P.starProjection - P.starProjection‖ *
        ‖v‖ := le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (P.norm_starProjection_compression_sub_le_sq Q) (norm_nonneg v)

/-- The projection of a vector normal to a nearby plane is controlled by the
operator gap. In particular this applies to affine projection offsets. -/
theorem norm_starProjection_of_mem_orthogonal_le {v : E} (hv : v ∈ Qᗮ) :
    ‖P.starProjection v‖ ≤ ‖P.starProjection - Q.starProjection‖ * ‖v‖ := by
  have hq : Q.starProjection v = 0 := Q.starProjection_apply_eq_zero_iff.mpr hv
  calc
    _ = ‖(P.starProjection - Q.starProjection) v‖ := by simp [hq]
    _ ≤ _ := le_opNorm _ _

/-- The horizontal component of an affine projection has quadratic error on the
base plane and linear error on the normal displacement and affine offset. -/
theorem norm_starProjection_affine_sub_le {v n b : E}
    (hv : v ∈ P) (hn : n ∈ Pᗮ) (hb : b ∈ Qᗮ) :
    ‖P.starProjection (Q.starProjection (v + n) + b) - v‖ ≤
      ‖P.starProjection - Q.starProjection‖ ^ 2 * ‖v‖ +
        ‖P.starProjection - Q.starProjection‖ * (‖n‖ + ‖b‖) := by
  have hcross : ‖P.starProjection (Q.starProjection n)‖ ≤
      ‖P.starProjection - Q.starProjection‖ * ‖n‖ := by
    apply (P.norm_starProjection_apply_le _).trans
    simpa only [norm_sub_rev] using Q.norm_starProjection_of_mem_orthogonal_le P hn
  have hid : P.starProjection (Q.starProjection (v + n) + b) - v =
      (P.starProjection (Q.starProjection v) - v) +
        P.starProjection (Q.starProjection n) + P.starProjection b := by
    simp only [map_add]
    abel
  rw [hid]
  calc
    _ ≤ ‖P.starProjection (Q.starProjection v) - v‖ +
        ‖P.starProjection (Q.starProjection n)‖ + ‖P.starProjection b‖ := norm_add₃_le
    _ ≤ ‖P.starProjection - Q.starProjection‖ ^ 2 * ‖v‖ +
        ‖P.starProjection - Q.starProjection‖ * ‖n‖ +
        ‖P.starProjection - Q.starProjection‖ * ‖b‖ := by
      exact add_le_add (add_le_add
        (P.norm_starProjection_starProjection_sub_le_sq Q hv) hcross)
        (P.norm_starProjection_of_mem_orthogonal_le Q hb)
    _ = _ := by ring

/-- Horizontal displacement under an affine projection, split using the actual
orthogonal decomposition of the evaluation point. -/
theorem norm_starProjection_affine_displacement_le (z : E) {b : E} (hb : b ∈ Qᗮ) :
    ‖P.starProjection (Q.starProjection z + b - z)‖ ≤
      ‖P.starProjection - Q.starProjection‖ ^ 2 * ‖P.starProjection z‖ +
        ‖P.starProjection - Q.starProjection‖ * (‖z - P.starProjection z‖ + ‖b‖) := by
  have h := P.norm_starProjection_affine_sub_le Q
    (v := P.starProjection z) (n := z - P.starProjection z) (b := b)
    (by simp) (P.sub_starProjection_mem_orthogonal z) hb
  simpa only [add_sub_cancel, map_sub] using h

/-- The normal-to-normal block of a nearby projection is also quadratic. -/
theorem norm_starProjection_orthogonal_starProjection_le_sq {v : E} (hv : v ∈ Pᗮ) :
    ‖Pᗮ.starProjection (Q.starProjection v)‖ ≤
      ‖P.starProjection - Q.starProjection‖ ^ 2 * ‖v‖ := by
  have h := Pᗮ.norm_starProjection_starProjection_sub_le_sq Qᗮ hv
  have hp : Pᗮ.starProjection v = v := Pᗮ.starProjection_eq_self_iff.mpr hv
  rw [Q.starProjection_orthogonal_val, map_sub, hp] at h
  have he : v - Pᗮ.starProjection (Q.starProjection v) - v =
      -Pᗮ.starProjection (Q.starProjection v) := by abel
  rw [he, norm_neg, starProjection_orthogonal, starProjection_orthogonal] at h
  have he' : (ContinuousLinearMap.id 𝕜 E - P.starProjection) -
      (ContinuousLinearMap.id 𝕜 E - Q.starProjection) =
      -(P.starProjection - Q.starProjection) := by abel
  simpa only [he', norm_neg, starProjection_orthogonal] using h

/-- The normal component of an affine projection improves the old normal height:
its coefficient is quadratic, while the base-plane tilt contributes linearly. -/
theorem norm_starProjection_orthogonal_affine_le {v n : E} (hv : v ∈ P)
    (hn : n ∈ Pᗮ) (b : E) :
    ‖Pᗮ.starProjection (Q.starProjection (v + n) + b)‖ ≤
      ‖P.starProjection - Q.starProjection‖ * ‖v‖ +
        ‖P.starProjection - Q.starProjection‖ ^ 2 * ‖n‖ + ‖b‖ := by
  have hcross : ‖Pᗮ.starProjection (Q.starProjection v)‖ ≤
      ‖P.starProjection - Q.starProjection‖ * ‖v‖ := by
    have hp : Pᗮ.starProjection (P.starProjection v) = 0 := by
      rw [P.starProjection_eq_self_iff.mpr hv, P.starProjection_orthogonal_val,
        P.starProjection_eq_self_iff.mpr hv, sub_self]
    calc
      _ = ‖Pᗮ.starProjection ((Q.starProjection - P.starProjection) v)‖ := by
        simp only [sub_apply, map_sub, hp, sub_zero]
      _ ≤ ‖(Q.starProjection - P.starProjection) v‖ := Pᗮ.norm_starProjection_apply_le _
      _ ≤ ‖Q.starProjection - P.starProjection‖ * ‖v‖ := le_opNorm _ _
      _ = _ := by rw [norm_sub_rev]
  simp only [map_add]
  exact norm_add₃_le.trans (add_le_add (add_le_add hcross
    (P.norm_starProjection_orthogonal_starProjection_le_sq Q hn))
    (Pᗮ.norm_starProjection_apply_le b))

end Submodule
