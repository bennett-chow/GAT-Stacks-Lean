/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.UniqueTangent
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedUniqueness

/-! Proper tangents of a proper real normed space are exactly its pointed
isometric copies. This supplies a non-vacuity model for tangent uniqueness. -/

noncomputable section
open Filter
open scoped Topology

namespace Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] {p : E} {q : Y}

theorem isTangentCone_normedSpace_iff :
    IsTangentCone p q ↔ ∃ e : E ≃ᵢ Y, e 0 = q := by
  constructor
  · rintro ⟨r, hr, _, hY⟩
    have hE : @TendstoPointedGromovHausdorff (fun _ => E)
        (fun i => (inferInstance : PseudoMetricSpace E).rescale (r i)⁻¹
          (inv_pos.mpr (hr i))) (fun _ => p) E inferInstance 0 := by
      apply @tendstoPointedGromovHausdorff_of_isometries (fun _ => E)
        (fun i => (inferInstance : PseudoMetricSpace E).rescale (r i)⁻¹
          (inv_pos.mpr (hr i))) (fun _ => p) E inferInstance 0
        (fun i x => (r i)⁻¹ • (x - p))
      · intro i
        apply (@isometry_iff_dist_eq E E
          ((inferInstance : PseudoMetricSpace E).rescale (r i)⁻¹ (inv_pos.mpr (hr i)))
          inferInstance _).mpr
        intro x y
        change dist ((r i)⁻¹ • (x - p)) ((r i)⁻¹ • (y - p)) = (r i)⁻¹ * dist x y
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr i)), dist_sub_right]
      · intro i
        simp
      · intro i y
        exact ⟨r i • y + p, by simp [smul_smul, (hr i).ne']⟩
    exact @TendstoPointedGromovHausdorff.exists_isometryEquiv (fun _ => E)
      (fun i => (inferInstance : PseudoMetricSpace E).rescale (r i)⁻¹
        (inv_pos.mpr (hr i))) (fun _ => p) E Y inferInstance inferInstance
        inferInstance inferInstance 0 q hE hY
  · rintro ⟨e, he⟩
    simpa only [he] using (isTangentCone_normedSpace p).map_target_isometryEquiv e

theorem hasUniqueTangentModel_normedSpace (p : E) : HasUniqueTangentModel p (0 : E) := by
  refine ⟨inferInstance, isTangentCone_normedSpace p, ?_⟩
  intro Y mY pY y hy
  obtain ⟨e, he⟩ := isTangentCone_normedSpace_iff.mp hy
  exact ⟨e.symm, by rw [← he, IsometryEquiv.symm_apply_apply]⟩

end Metric
