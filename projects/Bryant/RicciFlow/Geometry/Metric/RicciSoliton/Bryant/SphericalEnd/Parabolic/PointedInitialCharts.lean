/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.PointedWindowSelection
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedSpatialHomothety

/-! # Initial pointed charts along every escaping sequence, at the prescribed physical scales -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff
universe u
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- For every escaping sequence, one chart per original index realizes smooth
pointed convergence to the standard time-minus-one cylinder. -/
theorem SmoothCylindricalModel.pointedCylinderWindows (H : SmoothCylindricalModel g f)
    (p : ℕ → M) (r : ℕ → ℝ) (hp : Tendsto p atTop (cocompact M)) (hr : ∀ n, 0 < r n)
    (hsc : Tendsto (fun n => r n * metricScalarAt g (p n)) atTop (𝓝 (3 / 2 : ℝ)))
    (α : RoundLink) : Nonempty (PointedCylinderWindowLimit g p r α) := by
  apply nonempty_pointedCylinderWindowLimit_of_subsequences g p r hr α
  intro σ hσ
  exact H.exists_subsequence_pointed_cylinder_windows (p ∘ σ) (r ∘ σ)
    (hp.comp hσ.tendsto_atTop) (fun n => hr _) (hsc.comp hσ.tendsto_atTop) α

/-- The full sequence of pointed charts is available at every fixed Hamilton
normalization, with scalar radii specified in this very metric. -/
theorem SmoothCylindricalModel.pointedCylinderWindows_scaleMetric (H : SmoothCylindricalModel g f)
    (c : ℝ) (hc : 0 < c) (p : ℕ → M) (r : ℕ → ℝ)
    (hp : Tendsto p atTop (cocompact M)) (hr : ∀ n, 0 < r n)
    (hsc : Tendsto (fun n => r n * metricScalarAt (scaleMetric c hc g) (p n))
      atTop (𝓝 (3 / 2 : ℝ))) (α : RoundLink) :
    Nonempty (PointedCylinderWindowLimit (scaleMetric c hc g) p r α) := by
  apply nonempty_pointedCylinderWindowLimit_of_subsequences _ p r hr α
  intro σ hσ
  exact H.exists_subsequence_pointed_cylinder_windows_scaleMetric c hc (p ∘ σ) (r ∘ σ)
    (hp.comp hσ.tendsto_atTop) (fun n => hr _) (hsc.comp hσ.tendsto_atTop) α

end BryantBlueprint
