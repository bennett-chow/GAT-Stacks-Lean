/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitDistortion
import HarmonicMaps.Geometry.Reifenberg.Parametrization

/-!
# Dini distortion in the existing Euclidean coordinates

This bridge consumes the very same affine seed coordinates and actual-range
homeomorphism returned by `exists_limitMap_euclidean_parametrization`. It does
not choose new witnesses. The existing origin identity, parameter-norm bound,
closed embedding, exact range, homeomorphism and affine exterior identity are
therefore retained. Only the exact point identity is needed for the transfer.

Chapter6, received-2026-10-23,
`t:reifenberg_subspace_structure`(4), `eq: 6pt22 05042025`: the safe domain
requires both actual images in the original ambient unit ball. The proof does
not require the parameters themselves to lie in their unit ball. This stronger
parameter range is useful when taking the inverse map on `range(limitMap) ∩ B1`.
The original window thirteen, maximum lower endpoint, upper endpoint two and
exponent delta plus the ordinary Dini integral are unchanged.
-/
open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The existing Euclidean parametrization inherits the actual limit's Dini
estimate. Both actual images must lie in the original ambient unit ball; no
parameter-ball containment or extension of the original family is assumed. -/
theorem dist_euclidean_parametrization_exp_bounds
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1) :
    let S := L 0 ((c 0 + 2) / 2)
    letI : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    ∀ (a : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] S)
      (e : EuclideanSpace ℝ (Fin k) ≃ₜ range (d.limitMap hF)),
      (∀ u, (e u : E) = d.limitMap hF (a u)) →
      ∀ u v, (e u : E) ∈ ball (0 : E) 1 → (e v : E) ∈ ball (0 : E) 1 → u ≠ v →
      let C := 400 * (graphBound M₁ M₂ : ℝ) / (1 - (1 / 1000 : ℝ)) +
        128 * (squashDistortionBound M₁ M₂ : ℝ) * (8 ^ 10 / Real.log (3 / 2 : ℝ))
      let r := max (dist (e u : E) (e v : E)) (max (c (e u : E)) (c (e v : E)))
      let D := ∫ s in Icc r 2,
        (coherenceError (ball 0 1) c L (e u : E) s ((10 : ℝ) ^ 13)).toReal ^ 2 / s
      Real.exp (-C * ((δ : ℝ) + D)) * dist u v ≤ dist (e u : E) (e v : E) ∧
        dist (e u : E) (e v : E) ≤ Real.exp (C * ((δ : ℝ) + D)) * dist u v := by
  let S := L 0 ((c 0 + 2) / 2)
  let : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  dsimp only
  intro a e he u v hu hv huv
  have hdist : dist (a u : E) (a v : E) = dist u v := a.dist_map u v
  have h := d.dist_limitMap_exp_bounds hF hsmall hquad (a u) (a v)
    (by simpa only [he] using hu) (by simpa only [he] using hv) (a.injective.ne huv)
  simpa only [← he u, ← he v, hdist] using h

end Reifenberg.CutoffData
