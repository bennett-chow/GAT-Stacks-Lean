/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffineDistance
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Affine residual bounds from orthogonal image directions

Projecting the target datum to the normal image gives an affine anchor. Normal
coercivity and orthogonal images control spatial distance by the actual residual.
The target need not be complete: the projected image is finite dimensional.
Source: working2026-10-26-v80, Chapter7, `l:gram_affine_residual`.
-/

open Set Metric
open scoped NNReal RealInnerProductSpace
noncomputable section

namespace ContinuousLinearMap

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Orthogonality of the tangential and normal images, together with coercivity
on the normal space, gives an actual affine plane controlled pointwise by the
linear residual. Its anchor maps to the orthogonal projection onto the actual
normal image, rather than an assumed least-squares solution. -/
theorem exists_affinePlane_residual_bound_of_orthogonal_images
    (A : E →L[ℝ] F) (P : Submodule ℝ E) (σ : ℝ≥0)
    (horth : ∀ p ∈ P, ∀ v ∈ Pᗮ, ⟪A p, A v⟫ = 0)
    (hcoercive : ∀ v ∈ Pᗮ, (σ : ℝ) * ‖v‖ ≤ ‖A v‖) (b : F) :
    ∃ a : E, a ∈ Pᗮ ∧
      A a = ((Pᗮ.map A.toLinearMap).starProjection b) ∧
      ∀ x : E, (σ : ℝ) * infDist x (AffineSubspace.mk' a P : Set E) ≤
        ‖A x - b‖ := by
  classical
  let Q : Submodule ℝ F := Pᗮ.map A.toLinearMap
  obtain ⟨a, ha, hAa⟩ := Submodule.mem_map.mp (Q.starProjection_apply_mem b)
  change A a = Q.starProjection b at hAa
  have hproj (x : E) : Q.starProjection (A x) = A (Pᗮ.starProjection x) := by
    have hp : P.starProjection x ∈ P := P.starProjection_apply_mem x
    have hn : Pᗮ.starProjection x ∈ Pᗮ := Pᗮ.starProjection_apply_mem x
    have hAp : A (P.starProjection x) ∈ Qᗮ := by
      apply (Q.mem_orthogonal' _).mpr
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
      exact horth _ hp v hv
    have hAn : A (Pᗮ.starProjection x) ∈ Q :=
      Submodule.mem_map.mpr ⟨_, hn, rfl⟩
    have hsplit : P.starProjection x + Pᗮ.starProjection x = x := by
      rw [P.starProjection_orthogonal_val]
      abel
    calc
      Q.starProjection (A x) =
          Q.starProjection (A (P.starProjection x + Pᗮ.starProjection x)) := by
        rw [hsplit]
      _ = A (Pᗮ.starProjection x) := by
        rw [map_add, map_add, Q.starProjection_apply_eq_zero_iff.mpr hAp,
          Q.starProjection_eq_self_iff.mpr hAn, zero_add]
  refine ⟨a, ha, hAa, ?_⟩
  intro x
  have hres : Q.starProjection (A x - b) = A (Pᗮ.starProjection x - a) := by
    rw [map_sub, hproj, ← hAa, map_sub]
  rw [AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal,
    map_sub, Pᗮ.starProjection_eq_self_iff.mpr ha]
  exact (hcoercive _ (Pᗮ.sub_mem (Pᗮ.starProjection_apply_mem x) ha)).trans
    (by rw [← hres]; exact Q.norm_starProjection_apply_le _)

end ContinuousLinearMap
end
