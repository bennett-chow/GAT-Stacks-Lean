/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Geometry.Metric.Family.Extension
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative

/-!
# A quadratic time-derivative bound on the original compact metric slab

Local smooth extensions of the actual metric coefficients yield one uniform
quadratic derivative bound on the entire closed slab. Only coefficients are
extended, and the resulting derivatives are transferred back to the original
metric as derivatives within the slab. No evolution equation is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- A locally smooth metric family on a compact closed slab has one quadratic
within-time derivative bound, before all times, points, and tangent vectors.
Both endpoints and a singleton slab are included. No boundary, connectedness,
positive-dimension, or evolution-equation hypothesis is required. -/
theorem MetricFamilyLocallySmoothOn.exists_uniform_quadratic_derivative_bound
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun t => (g t).inner x v v) d (Icc a b) r ∧
        |d| ≤ C * (g r).inner x v v := by
  obtain ⟨ε, hε, G, hG, hEq⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_contMDiffOn_metric_family_extension
      a b hab g hg
  let D := RealTimeInterval.openInterval (a - ε) (b + ε) a
    ⟨by linarith, by linarith⟩
  have hGS : MetricFamilySmoothOn D G := metricFamilySmoothOn_of_contMDiffOn D G hG
  have hreg : Icc a b ⊆ D.regular :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨C, hC, hbound⟩ := hGS.exists_inner_time_deriv_bound isCompact_Icc hreg
  refine ⟨C, hC, ?_⟩
  intro r hr x v
  refine ⟨deriv (fun q => (G q).inner x) r v v, ?_, ?_⟩
  · exact (hGS.hasDerivAt_inner (hreg hr) x v v).hasDerivWithinAt.congr_of_mem
      (fun q hq => by rw [hEq q hq]) hr
  · simpa only [hEq r hr] using hbound r hr x v

end RicciFlow.Analysis.Heat.Evolving
