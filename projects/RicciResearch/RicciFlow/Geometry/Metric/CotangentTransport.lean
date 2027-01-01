/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Duality

/-!
# Cotangent transport induced by a tangent isometry

The induced map is the inverse dual map, with its direction fixed explicitly.
All pairings below use the actual metric sharp maps; the ambient model-space
norm is never substituted for a Riemannian fiber norm.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Inverse dual transport carries metric duals to the metric duals of
transported vectors. The source and target fibers and metrics may differ. -/
theorem dualMap_symm_flat_of_isometry (g h : SmoothRiemannianMetric I M)
    {x y : M} (U : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y)
    (hU : ∀ v w, h.inner y (U v) (U w) = g.inner x v w)
    (v : TangentSpace I x) :
    U.symm.dualMap (metricFlatMap g x v) = metricFlatMap h y (U v) := by
  ext w
  change g.inner x v (U.symm w) = h.inner y (U v) w
  rw [← hU, U.apply_symm_apply]

/-- Raising an inverse-dual-transported covector gives the transported
raised vector. This is the metric compatibility needed for cotangent gauges. -/
theorem metricSharp_dualMap_symm_of_isometry (g h : SmoothRiemannianMetric I M)
    {x y : M} (U : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y)
    (hU : ∀ v w, h.inner y (U v) (U w) = g.inner x v w)
    (α : Module.Dual ℝ (TangentSpace I x)) :
    metricSharp h y (U.symm.dualMap α) = U (metricSharp g x α) := by
  have he := dualMap_symm_flat_of_isometry g h U hU (metricSharp g x α)
  simp only [metricSharp_def, LinearEquiv.apply_symm_apply] at he
  change (metricFlatMap h y).symm (U.symm.dualMap α) = _
  rw [he, LinearEquiv.symm_apply_apply]
  rfl

/-- Inverse dual transport preserves the cotangent metric, defined using
sharp and the corresponding tangent metric on each side. -/
theorem dualMap_symm_cotangent_isometry (g h : SmoothRiemannianMetric I M)
    {x y : M} (U : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y)
    (hU : ∀ v w, h.inner y (U v) (U w) = g.inner x v w)
    (α β : Module.Dual ℝ (TangentSpace I x)) :
    h.inner y (metricSharp h y (U.symm.dualMap α))
        (metricSharp h y (U.symm.dualMap β)) =
      g.inner x (metricSharp g x α) (metricSharp g x β) := by
  rw [metricSharp_dualMap_symm_of_isometry g h U hU,
    metricSharp_dualMap_symm_of_isometry g h U hU]
  exact hU _ _

end RicciFlow.Geometry.Metric
