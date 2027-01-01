/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularBoundaryNearFlat
import RicciFlow.Analysis.Integration.Measure.HausdorffLocalComparison

/-! # One-sided thin strips in actual C1 boundary charts -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold
open scoped Manifold ContDiff NNReal ENNReal
namespace RicciFlow.Geometry.Manifold
open RicciFlow.Analysis.Integration.Measure

/-- A point outside the actual domain and close to its frontier is sent to
its positive-side thin strip. The distance bound is from the same chart and
same neighborhood as the side and frontier identities. -/
theorem outer_point_in_linear_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E → E) (L : E →L[ℝ] ℝ) {V S : Set E} {K : ℝ≥0}
    (hL : L ≠ 0) (hLip : LipschitzOnWith K e V)
    (hside : ∀ y ∈ V, y ∈ S ↔ L (e y) < 0)
    (hfront : ∀ z ∈ frontier S ∩ V, L (e z) = 0)
    {y z : E} (hy : y ∈ V) (hyS : y ∉ S) (hz : z ∈ frontier S ∩ V)
    {ε : ℝ} (hd : dist y z < ε) (hK : 0 < K) :
    0 ≤ L (e y) ∧ L (e y) < ‖L‖ * (K : ℝ) * ε := by
  have hnonneg : 0 ≤ L (e y) := not_lt.mp (fun h => hyS ((hside y hy).mpr h))
  refine ⟨hnonneg, ?_⟩
  have hnormL : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have heq : L (e y) = L (e y - e z) := by rw [map_sub, hfront z hz, sub_zero]
  calc
    L (e y) ≤ ‖L (e y - e z)‖ := by rw [← heq]; exact le_abs_self _
    _ ≤ ‖L‖ * ‖e y - e z‖ := L.le_opNorm _
    _ = ‖L‖ * dist (e y) (e z) := by rw [dist_eq_norm]
    _ ≤ ‖L‖ * ((K : ℝ) * dist y z) :=
      mul_le_mul_of_nonneg_left (hLip.dist_le_mul y hy z hz.2) hnormL.le
    _ < ‖L‖ * ((K : ℝ) * ε) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hd hK) hnormL
    _ = _ := (mul_assoc _ _ _).symm

/-- A chart's Lipschitz bound compares actual Euclidean volume on arbitrary
sets; no measurability or finite-volume assumption is inserted. -/
theorem euclidean_volume_image_le_of_lipschitzOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} {A : Set (EuclideanSpace ℝ (Fin n))}
    (h : LipschitzOnWith K f A) : volume (f '' A) ≤ (K : ℝ≥0∞) ^ n * volume A := by
  have hh := euclideanHausdorffMeasure_image_le_of_lipschitzOn h n
  simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using hh

/-- Applying the inverse Lipschitz estimate on the image yields the reverse
volume comparison on the original source set, with the same points. -/
theorem euclidean_volume_le_image_of_inverse_lipschitzOn {n : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))) {K : ℝ≥0} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ e.source) (h : LipschitzOnWith K e.symm (e '' A)) :
    volume A ≤ (K : ℝ≥0∞) ^ n * volume (e '' A) := by
  have hh := euclidean_volume_image_le_of_lipschitzOn h
  have heq : e.symm '' (e '' A) = A := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [e.left_inv (hA hz)] using hz
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.left_inv (hA hx)⟩
  rwa [heq] at hh

end RicciFlow.Geometry.Manifold
