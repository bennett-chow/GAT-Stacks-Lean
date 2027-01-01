/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.TangentIsometry

/-! A pointed model for a unique proper tangent. Existence, properness and the
basepoint equation are part of the conclusion, so uniqueness is not vacuous. -/

namespace Metric
universe u v w
variable {X : Type u} [MetricSpace X] {T : Type v} [MetricSpace T]

/-- The specified proper pointed space occurs as a tangent, and every proper
pointed tangent is isometric to it by a basepoint-preserving isometry. -/
def HasUniqueTangentModel (x : X) (t : T) : Prop :=
  ProperSpace T ∧ IsTangentCone x t ∧
    ∀ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
      IsTangentCone x y → ∃ e : Y ≃ᵢ T, e y = t

theorem HasUniqueTangentModel.map_model {x : X} {t : T} (h : HasUniqueTangentModel x t)
    {U : Type w} [MetricSpace U] (e : T ≃ᵢ U) : HasUniqueTangentModel x (e t) := by
  let : ProperSpace T := h.1
  refine ⟨e.isometry.antilipschitzWith.properSpace e.continuous e.surjective,
    h.2.1.map_target_isometryEquiv e, ?_⟩
  intro Y mY pY y hy
  obtain ⟨f, hf⟩ := h.2.2 Y mY pY y hy
  exact ⟨f.trans e, by simp only [IsometryEquiv.trans_apply, hf]⟩

/-- The common model gives a pointed isometry between any two proper tangents. -/
theorem HasUniqueTangentModel.isometry_between_tangents {x : X} {t : T}
    (h : HasUniqueTangentModel x t)
    {Y Z : Type u} [MetricSpace Y] [ProperSpace Y] [MetricSpace Z] [ProperSpace Z]
    {y : Y} {z : Z} (hy : IsTangentCone x y) (hz : IsTangentCone x z) :
    ∃ e : Y ≃ᵢ Z, e y = z := by
  obtain ⟨f, hf⟩ := h.2.2 Y inferInstance inferInstance y hy
  obtain ⟨g, hg⟩ := h.2.2 Z inferInstance inferInstance z hz
  exact ⟨f.trans g.symm, by simp only [IsometryEquiv.trans_apply, hf, ← hg,
    IsometryEquiv.symm_apply_apply]⟩

end Metric
