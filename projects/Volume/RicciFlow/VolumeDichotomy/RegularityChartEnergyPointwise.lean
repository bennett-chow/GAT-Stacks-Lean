/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Physical gradient control of actual chart derivatives -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Every genuine chart partial is bounded by the actual physical energy
and the corresponding diagonal metric coefficient. -/
theorem chart_partial_sq_le_gradient_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) u x)
    (hx : x ∈ (chartAt E α).source)
    (i : Fin (Module.finrank ℝ E)) :
    partialDeriv i (scalarOnE (I := 𝓘(ℝ, E)) α u) (extChartAt 𝓘(ℝ, E) α x) ^ 2 ≤
      normGradSqFun g u x * chartGramMatrix g α x i i := by
  have hxint : extChartAt 𝓘(ℝ, E) α x ∈ interior (extChartAt 𝓘(ℝ, E) α).target := by
    rw [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).interior_eq]
    exact (extChartAt 𝓘(ℝ, E) α).map_source (by
      simpa only [extChartAt_source] using hx)
  rw [← mfderiv_chartBasisVecFiber_of_mdifferentiableAt α hu hx hxint i,
    ← inner_gradFun g u x (chartBasisVecFiber α i x), normGradSqFun_def,
    chartGramMatrix_apply]
  exact SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x _ _

/-- Summing the true chart partials costs only the diagonal metric trace,
which can be bounded uniformly on a compact spacetime chart. -/
theorem chart_sum_partial_sq_le_gradient_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) u x)
    (hx : x ∈ (chartAt E α).source) :
    (∑ i : Fin (Module.finrank ℝ E),
      partialDeriv i (scalarOnE (I := 𝓘(ℝ, E)) α u) (extChartAt 𝓘(ℝ, E) α x)^2) ≤
      normGradSqFun g u x * ∑ i : Fin (Module.finrank ℝ E), chartGramMatrix g α x i i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => chart_partial_sq_le_gradient_energy g α hu hx i

end RicciFlow.VolumeDichotomy
