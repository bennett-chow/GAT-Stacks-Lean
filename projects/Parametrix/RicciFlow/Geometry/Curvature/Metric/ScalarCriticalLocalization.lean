/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothCriticalLocalization
import RicciFlow.Geometry.Curvature.Metric.SmoothScalarTopology

/-! # Actual scalar critical localization on a compact search region -/
noncomputable section
open Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Curvature
variable {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [TopologicalSpace P]

/-- A continuous actual metric family preserves its sole base scalar critical
point throughout a fixed compact search region, as a local strict maximum.
The intrinsic gradient-square margin uses the fixed base metric, while the
local deficit uses the fixed base chart. The region need not fit one chart. -/
theorem exists_continuous_scalar_maximum_family_on_compact
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Continuous g) (p₀ : P)
    {K : Set M} (hK : IsCompact K) {x₀ : M} (hx₀ : x₀ ∈ interior K)
    (hcrit : mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p₀)) x₀ = 0)
    (honly : ∀ x ∈ K, mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p₀)) x = 0 → x = x₀)
    (hneg : ∀ v : TangentSpace 𝓘(ℝ, E) x₀, v ≠ 0 →
      abstractHessian (g p₀) (metricScalarAt (g p₀)) x₀ v v < 0) :
    ∃ μ > 0, ∃ δ > 0, ∃ U : Set P, ∃ W : Set M,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ x₀ ∈ W ∧ W ⊆ interior K ∧
      W ⊆ (chartAt E x₀).source ∧ ∃ c : P → M,
        ContinuousOn c U ∧ c p₀ = x₀ ∧
        (∀ p ∈ U, c p ∈ W ∧ mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p)) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ K, mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p)) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ K \ W, δ ≤ normGradSqFun (g p₀) (metricScalarAt (g p)) x) ∧
        (∀ p ∈ U, ∀ x ∈ W, metricScalarAt (g p) x ≤ metricScalarAt (g p) (c p) - μ *
          ‖extChartAt 𝓘(ℝ, E) x₀ x - extChartAt 𝓘(ℝ, E) x₀ (c p)‖ ^ 2) ∧
        (∀ p ∈ U, IsLocalMax (metricScalarAt (g p)) (c p) ∧
          ∀ᶠ x in 𝓝[≠] (c p), metricScalarAt (g p) x < metricScalarAt (g p) (c p)) := by
  exact SmoothMapTopology.exists_continuous_maximum_family_on_compact
    (fun p => metricScalarSmoothMap (g p))
    (continuous_metricScalarSmoothMap_of_continuous hg) (g p₀) p₀ hK hx₀ hcrit honly hneg

end DifferentialGeometry.Geometry.Curvature
