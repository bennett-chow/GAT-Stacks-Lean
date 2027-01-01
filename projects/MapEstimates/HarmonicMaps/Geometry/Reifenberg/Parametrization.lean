/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitMap
import HarmonicMaps.Geometry.AffineGraphCoordinates
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Euclidean parametrization of the actual Reifenberg limit

An orthonormal basis identifies the seed direction with Euclidean space. The
affine origin is the seed point nearest the ambient origin, so parameter norms
do not exceed ambient norms. Composing these coordinates with the actual limit
gives a homeomorphism onto its actual range, with affine exterior normalization.
No uniqueness of the orthonormal basis is asserted.
-/
open Set Metric EuclideanGeometry
open scoped NNReal
noncomputable section

namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {k : ℕ} {δ : ℝ≥0} {c : E → ℝ}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The actual seed has onto affine isometric Euclidean coordinates centered
at its nearest point to zero. Parameter norms are bounded by ambient norms. -/
theorem exists_seed_affine_isometry :
    let S := L 0 ((c 0 + 2) / 2)
    letI : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    ∃ a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] S,
      (a 0 : E) = (orthogonalProjection S 0 : E) ∧
      ∀ u, ‖u‖ ≤ ‖(a u : E)‖ := by
  let S := L 0 ((c 0 + 2) / 2)
  let : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  have hseed := hF.seed_scale_properties
  have hdim := hF.dimension 0 (mem_ball_self (by norm_num)) ((c 0 + 2) / 2)
    (by linarith [hseed.1]) hseed.2.1.le hseed.2.2.1.le
  let J : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] S.direction :=
    ((stdOrthonormalBasis ℝ S.direction).reindex (finCongr hdim.2)).repr.symm
  let q : S := orthogonalProjection S 0
  let a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] S :=
    J.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ q)
  refine ⟨a, ?_, ?_⟩
  · change (J 0 : E) + (q : E) = (q : E)
    simp
  · intro u
    calc
      ‖u‖ = ‖J u‖ := (J.norm_map u).symm
      _ ≤ ‖(q : E) + (J u : E)‖ := by
        simpa only [ZeroMemClass.coe_zero, add_zero, dist_zero_right] using
          S.norm_tangent_le_dist_graph_point (0 : E) (J u) (0 : S.directionᗮ)
      _ = ‖(a u : E)‖ := by
        change ‖(q : E) + (J u : E)‖ = ‖(J u : E) + (q : E)‖
        rw [add_comm]

end IsReifenbergSubspaceFamily

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Euclidean coordinates parametrize the actual limit range. The point map is
exactly the actual limit composed with the returned seed coordinates; outside
the parameter ball of radius two it equals the corresponding affine isometry. -/
theorem exists_limitMap_euclidean_parametrization
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) :
    let S := L 0 ((c 0 + 2) / 2)
    letI : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    ∃ a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] S,
      (a 0 : E) = (orthogonalProjection S 0 : E) ∧
      (∀ u, ‖u‖ ≤ ‖(a u : E)‖) ∧
      Topology.IsClosedEmbedding (d.limitMap hF ∘ a) ∧
      range (d.limitMap hF ∘ a) = range (d.limitMap hF) ∧
      ∃ e : EuclideanSpace ℝ (Fin k) ≃ₜ range (d.limitMap hF),
        (∀ u, (e u : E) = d.limitMap hF (a u)) ∧
        ∀ u, 2 ≤ ‖u‖ → (e u : E) = (S.subtypeₐᵢ.comp a.toAffineIsometry) u := by
  let S := L 0 ((c 0 + 2) / 2)
  let : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  obtain ⟨a, ha0, ha⟩ := hF.exists_seed_affine_isometry
  refine ⟨a, ha0, ha, ?_, ?_, ?_⟩
  · exact (d.limitMap_isClosedEmbedding hF hsmall).comp a.toHomeomorph.isClosedEmbedding
  · exact a.surjective.range_comp _
  · let e := a.toHomeomorph.trans (d.limitMap_isClosedEmbedding hF hsmall).isEmbedding.toHomeomorph
    refine ⟨e, fun _ => rfl, ?_⟩
    intro u hu
    change d.limitMap hF (a u) = (a u : E)
    exact d.limitMap_eq_self_of_two_le_norm hF (a u) (hu.trans (ha u))

end Reifenberg.CutoffData
