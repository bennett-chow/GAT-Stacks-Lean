/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted treatment of the zero-dimensional complex model.
-/
import PointStationary
import PointLimit
import AnalyticVolume

/-! # A complex atlas and a stationary metric on the given point -/

noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

/-- The complex model for a point has literally no coordinates. -/
abbrev PointModel := EuclideanSpace ℂ (Fin 0)

local notation "IC" => 𝓘(ℂ, PointModel)
local notation "II" => 𝓘(ℝ, PointModel)

/-- Use the actual carrier. The metric is unique and every prescribed
path coincides with this solution, including the smooth terminal limit. -/
theorem point_atlas (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Subsingleton Y] :
    ∃ _ : ChartedSpace PointModel Y, ∃ _ : IsManifold IC ∞ Y,
      ∃ h : SmoothRiemannianMetric II Y,
        (∀ k : SmoothRiemannianMetric II Y, k = h) ∧
        ∀ (g : ℝ → SmoothRiemannianMetric II Y) (T τ : ℝ) (hτ : τ ∈ Set.Ioo 0 T),
          g = (fun _ => h) ∧
          let I := RealTimeInterval.openInterval 0 T τ hτ
          let S : SolutionOn (I := II) (M := Y) I := { base := { metric := g } }
          IsSolutionOn S ∧ nativeDiscPointLimit g h T := by
  let : Unique PointModel := ⟨⟨0⟩, fun x => Subsingleton.elim x _⟩
  let c : ChartedSpace PointModel Y := ChartedSpace.ofDiscreteTopology
  let hm : IsManifold IC ∞ Y := IsManifold.of_discreteTopology ∞
  obtain ⟨h⟩ := Geometry.nonempty_smoothRiemannianMetric (I := II) (M := Y)
  refine ⟨c, hm, h, fun k => point_metric_unique k h, ?_⟩
  intro g T τ hτ
  have he : g = (fun _ => h) := funext fun s => point_metric_unique (g s) h
  subst g
  exact ⟨rfl, point_stationary h hτ, point_limit h T⟩

end MMPCheck
end
