/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.TangentCone
import RicciFlow.Geometry.Metric.PointedLimitIsometry

/-! Isometric transport of pointed tangent limits. -/

namespace Metric

theorem IsTangentCone.map_target_isometryEquiv
    {X Y Z : Type*} [mX : PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {x : X} {y : Y} (h : IsTangentCone x y) (e : Y ≃ᵢ Z) : IsTangentCone x (e y) := by
  obtain ⟨r, hr, hzero, hlim⟩ := h
  refine ⟨r, hr, hzero, ?_⟩
  exact @TendstoPointedGromovHausdorff.map_target_isometryEquiv
    (fun _ => X) (fun i => mX.rescale (r i)⁻¹ (inv_pos.mpr (hr i)))
    (fun _ => x) Y Z inferInstance inferInstance y hlim e

end Metric
