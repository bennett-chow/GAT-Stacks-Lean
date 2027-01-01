/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.TangentStrata
import RicciFlow.Geometry.Metric.EuclideanCone.LinkPrecompact
import RicciFlow.Geometry.Metric.GHSimilarity

/-! Similarity invariance of tangent cones and their classical strata. -/
noncomputable section
open Set Filter Metric
open scoped Topology
universe u
namespace Metric

/-- Multiplying all distances by c changes the tangent length units by the same factor. -/
theorem IsTangentCone.map_source_similarity {X Y T : Type*} [MetricSpace X] [MetricSpace Y]
    [MetricSpace T] {x : X} {z : T} (h : IsTangentCone x z) {c : ℝ} (hc : 0 < c)
    (f : X ≃ Y) (hf : ∀ a b, dist (f a) (f b) = c * dist a b) : IsTangentCone (f x) z := by
  obtain ⟨r, hr, hz, hlim⟩ := h
  let r' i := c * r i
  have hr' i : 0 < r' i := mul_pos hc (hr i)
  let A i := RescaledSpace ⟨(r i)⁻¹, inv_pos.mpr (hr i)⟩ X
  let B i := RescaledSpace ⟨(r' i)⁻¹, inv_pos.mpr (hr' i)⟩ Y
  have he (i : ℕ) (a b : X) :
      dist (RescaledSpace.ofOriginal ⟨_, inv_pos.mpr (hr' i)⟩ (f a))
        (RescaledSpace.ofOriginal ⟨_, inv_pos.mpr (hr' i)⟩ (f b)) =
      dist (RescaledSpace.ofOriginal ⟨_, inv_pos.mpr (hr i)⟩ a)
        (RescaledSpace.ofOriginal ⟨_, inv_pos.mpr (hr i)⟩ b) := by
    rw [RescaledSpace.dist_ofOriginal, RescaledSpace.dist_ofOriginal, hf]
    change (c * r i)⁻¹ * (c * dist a b) = (r i)⁻¹ * dist a b
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hc.ne']
  let E (i : ℕ) : RescaledSpace ⟨(r i)⁻¹, inv_pos.mpr (hr i)⟩ X ≃ᵢ
      RescaledSpace ⟨(r' i)⁻¹, inv_pos.mpr (hr' i)⟩ Y :=
    { toEquiv := f
      isometry_toFun := (isometry_iff_dist_eq.mpr (fun a b => he i a b)) }
  have H : TendstoPointedGromovHausdorff A (fun _ => x) z := hlim
  exact ⟨r', hr', by simpa [r'] using hz.const_mul c,
    H.map_source_isometryEquiv (Y := B) (fun i => (E i).symm) (fun _ => f.symm_apply_apply x)⟩

/-- Tangent symmetry is invariant under any global similarity. -/
theorem mem_singularStratum_similarity_iff {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    {c : ℝ} (hc : 0 < c) (f : X ≃ Y) (hf : ∀ a b, dist (f a) (f b) = c * dist a b)
    (k : ℕ) (x : X) : f x ∈ singularStratum k Y ↔ x ∈ singularStratum k X := by
  constructor
  · rintro h ⟨T, mT, z, ht, hS⟩
    exact h ⟨T, mT, z, ht.map_source_similarity hc f hf, hS⟩
  · rintro h ⟨T, mT, z, ht, hS⟩
    have H := ht.map_source_similarity (inv_pos.mpr hc) f.symm
      (dist_equiv_symm_of_similarity hc f hf)
    exact h ⟨T, mT, z, (f.symm_apply_apply x) ▸ H, hS⟩

end Metric
