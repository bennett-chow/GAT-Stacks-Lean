/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothCriticalPersistence
import RicciFlow.Geometry.Curvature.Metric.SmoothScalarTopology

/-! # Continuous local scalar-curvature maxima in actual metric families -/
noncomputable section
open Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Geometry.Curvature
variable {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [TopologicalSpace P]

/-- A continuous actual metric family with a base scalar critical point and
strictly negative intrinsic scalar Hessian has a continuous local branch of
unique scalar critical points and strict maxima. The deficit uses the fixed
base chart; no metric-distance estimate or parameter derivative is asserted. -/
theorem exists_continuous_scalar_maximum_family
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Continuous g) (p₀ : P) (x₀ : M)
    (hcrit : mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p₀)) x₀ = 0)
    (hneg : ∀ v : TangentSpace 𝓘(ℝ, E) x₀, v ≠ 0 →
      abstractHessian (g p₀) (metricScalarAt (g p₀)) x₀ v v < 0) :
    ∃ μ > 0, ∃ U : Set P, ∃ W : Set M,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ x₀ ∈ W ∧
      W ⊆ (chartAt E x₀).source ∧ ∃ c : P → M,
        ContinuousOn c U ∧ c p₀ = x₀ ∧
        (∀ p ∈ U, c p ∈ W ∧ mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p)) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ W, mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p)) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ W, metricScalarAt (g p) x ≤ metricScalarAt (g p) (c p) - μ *
          ‖extChartAt 𝓘(ℝ, E) x₀ x - extChartAt 𝓘(ℝ, E) x₀ (c p)‖ ^ 2) ∧
        (∀ p ∈ U, IsLocalMax (metricScalarAt (g p)) (c p) ∧
          ∀ᶠ x in 𝓝[≠] (c p), metricScalarAt (g p) x < metricScalarAt (g p) (c p)) := by
  exact SmoothMapTopology.exists_continuous_maximum_family
    (fun p => metricScalarSmoothMap (g p))
    (continuous_metricScalarSmoothMap_of_continuous hg) (g p₀) p₀ x₀ hcrit hneg

/-- Original metric Gram jets through order four in one fixed chart suffice for
an actual continuous scalar-maximum branch and a uniform negative, invertible
chart-Hessian neighborhood. Individual metrics remain smooth, but no continuity
in the whole smooth metric topology or parameter differentiation is assumed. -/
theorem exists_continuous_scalar_maximum_family_of_gramJets
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) (p₀ : P) (x₀ : M)
    (hGj : ∀ j ≤ 4, ContinuousOn (fun z : P × E =>
      iteratedFDeriv ℝ j (chartGramPi (g z.1) x₀) z.2)
      (univ ×ˢ (chartAt E x₀).target))
    (hcrit : mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p₀)) x₀ = 0)
    (hneg : ∀ v : TangentSpace 𝓘(ℝ, E) x₀, v ≠ 0 →
      abstractHessian (g p₀) (metricScalarAt (g p₀)) x₀ v v < 0) :
    ∃ μ > 0, ∃ U : Set P, ∃ W : Set M,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ x₀ ∈ W ∧
      W ⊆ (chartAt E x₀).source ∧ ∃ c : P → M,
        ContinuousOn c U ∧ c p₀ = x₀ ∧
        (∀ p ∈ U, c p ∈ W ∧ mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p)) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ W, mvfderiv 𝓘(ℝ, E) (metricScalarAt (g p)) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ W, metricScalarAt (g p) x ≤ metricScalarAt (g p) (c p) - μ *
          ‖extChartAt 𝓘(ℝ, E) x₀ x - extChartAt 𝓘(ℝ, E) x₀ (c p)‖ ^ 2) ∧
        (∀ p ∈ U, IsLocalMax (metricScalarAt (g p)) (c p) ∧
          ∀ᶠ x in 𝓝[≠] (c p), metricScalarAt (g p) x < metricScalarAt (g p) (c p)) ∧
        ∀ p ∈ U, ∀ x ∈ W,
          (fderiv ℝ (fderiv ℝ (metricScalarAt (g p) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm))
            (extChartAt 𝓘(ℝ, E) x₀ x)).IsInvertible ∧
          ∀ v : E, fderiv ℝ (fderiv ℝ (metricScalarAt (g p) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm))
            (extChartAt 𝓘(ℝ, E) x₀ x) v v ≤ -(2 * μ) * ‖v‖ ^ 2 := by
  have hj1 := continuousOn_metricScalar_chartJet_of_gramJets g x₀ 1
    (fun j hj => hGj j (by omega))
  have hj2 := continuousOn_metricScalar_chartJet_of_gramJets g x₀ 2
    (fun j hj => hGj j (by omega))
  exact SmoothMapTopology.exists_continuous_maximum_family_of_chart_jets
    (fun p => metricScalarSmoothMap (g p)) (g p₀) p₀ x₀
    (by simpa using hj1) (by simpa using hj2) hcrit hneg

end DifferentialGeometry.Geometry.Curvature
