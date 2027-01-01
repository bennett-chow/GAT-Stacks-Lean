/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.WeightedProjection

/-!
# Individual extended affine projection comparisons

The singleton specialization of the checked interpolation theorem retains
the value and direction-projection estimates needed by stopped graph images.
All admissibility and comparison geometry still come from the original family.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal
noncomputable section
namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {k : ℕ} {δ : ℝ≥0} {c σ : E → ℝ}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Compare one admissible extended affine projection to the reference plane.
The evaluation point need not belong to the original source ball. -/
theorem extendedProjection_bounds (hδ : (δ : ℝ) ≤ 1 / 16)
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250)
    {x y z : E} {r t A : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hr : 0 < r) (hσr : σ x ≤ r)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 10)
    (hy : y ∈ ball x (A * r)) (hσt : σ y ≤ t)
    (htlo : r / A < t) (hthi : t < A * r) (hz : z ∈ ball x r) :
    let P := Reifenberg.extendedPlane c L σ x r
    let Q := Reifenberg.extendedPlane c L σ y t
    letI : Nonempty P := hF.extendedPlane_nonempty hcenter hr hσr
    letI : Nonempty Q := hF.extendedPlane_nonempty hcenter
      ((div_pos hr (by linarith : 0 < A)).trans htlo) hσt
    let η := (Reifenberg.coherenceError (ball 0 1) c L x (2 * r) (1000 * A)).toReal
    ‖(orthogonalProjection Q z : E) - (orthogonalProjection P z : E)‖ ≤ 32 * η * r ∧
      ‖Q.direction.starProjection - P.direction.starProjection‖ ≤ 32 * η := by
  let P := Reifenberg.extendedPlane c L σ x r
  let Q := Reifenberg.extendedPlane c L σ y t
  let : Nonempty P := hF.extendedPlane_nonempty hcenter hr hσr
  let : Nonempty Q := hF.extendedPlane_nonempty hcenter
    ((div_pos hr (by linarith : 0 < A)).trans htlo) hσt
  have h := hF.sum_smul_extendedProjection_bounds (ι := Unit) (M₁ := 0) (M₂ := 0)
    hδ hcenter hx hr hσr hA hAmax (fun _ => y) (fun _ => t)
    (fun _ => hy) (fun _ => hσt) (fun _ => htlo) (fun _ => hthi)
    (fun _ _ => 1) (fun _ => contDiff_const) hz (by simp) (by simp) (by simp)
    (by simp [ContinuousLinearMap.opNorm_zero])
  have hd : fderiv ℝ (fun w => (orthogonalProjection Q w : E)) z =
      Q.direction.starProjection := by
    have he : (fun w => (orthogonalProjection Q w : E)) =
        fun w => Q.direction.starProjection w + (orthogonalProjection Q 0 : E) :=
      funext Q.orthogonalProjection_eq_starProjection_add
    rw [he, fderiv_add_const, Q.direction.starProjection.fderiv]
  dsimp only at h ⊢
  constructor
  · simpa only [Finset.univ_unique, Finset.sum_singleton, one_smul] using h.2.1
  · have hD := h.2.2.1
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, add_zero, one_mul] at hD
    change ‖fderiv ℝ (fun w => (orthogonalProjection Q w : E)) z -
      P.direction.starProjection‖ ≤ _ at hD
    rw [hd] at hD
    exact hD

end IsReifenbergSubspaceFamily
