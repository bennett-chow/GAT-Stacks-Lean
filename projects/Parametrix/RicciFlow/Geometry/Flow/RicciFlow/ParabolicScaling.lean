/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Metric.Family.ParabolicScaling
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-!
# Parabolic scaling of the actual source Ricci flow

The transformed domain is exactly the affine inverse image of the original time
set. The source endpoint regularity and the Ricci equation are both transported.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Positive parabolic scaling preserves the exact source equation and local
smooth extensions, including endpoints of a closed time interval. -/
theorem IsRicciFlowOn.parabolic {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : IsRicciFlowOn g J) (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    IsRicciFlowOn (fun s => scaleMetric c hc (g (t₀ + s / c)))
      ((fun s => t₀ + s / c) ⁻¹' J) := by
  refine ⟨hg.metric_local_extension.parabolic c hc t₀, ?_⟩
  intro s hs x v w
  have htime : HasDerivAt (fun s : ℝ => t₀ + s / c) (1 / c) s :=
    ((hasDerivAt_id s).div_const c).const_add t₀
  have h := ((hg.equation (t₀ + s / c) hs x v w).comp s htime.hasDerivWithinAt
    (show MapsTo (fun s => t₀ + s / c) ((fun s => t₀ + s / c) ⁻¹' J) J from
      fun _ ht => ht)).const_mul c
  convert h using 1
  · ext r
    simp only [scaleMetric_inner, Function.comp_def]
  · rw [ricciTensor_scaleMetric]
    field_simp

end RicciFlow.Geometry.Flow
