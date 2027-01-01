/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.CoefficientBridge
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import DifferentialGeometry.Topology.Manifold.InverseFunction

/-! # Intrinsic convergence on a marked open Euclidean domain -/
noncomputable section
open Set Filter Topology TopologicalSpace DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
variable {E F D A B M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace A]
  {I : ModelWithCorners ℝ F A} [TopologicalSpace M] [ChartedSpace A M] [IsManifold I ∞ M]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace B] {J : ModelWithCorners ℝ D B}
  [TopologicalSpace N] [ChartedSpace B N] [IsManifold J ∞ N]

/-- All-order coefficient convergence on one Euclidean open set gives
intrinsic convergence of the pullbacks by the same maps on that open manifold. -/
theorem intrinsic_convergence_of_marked_sheet (W : Opens E)
    (g : ℕ → SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (s : ℕ → E → M) (f : E → N)
    (hs : ∀ n, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (s n) W)
    (hf : IsLocalDiffeomorphOn 𝓘(ℝ, E) J ∞ f W)
    (hc : MapCInfConvergenceOnCompacts W (fun n => pullbackMetricCoefficients (g n) (s n))
      (pullbackMetricCoefficients h f)) :
    MetricCInfConvergenceOnCompacts
      (fun n => localPullMetric (g n) (fun z : W => s n z)
        (isLocalDiffeomorph_restrict_open W (hs n)))
      (localPullMetric h (fun z : W => f z) (isLocalDiffeomorph_restrict_open W hf))
      (localPullMetric h (fun z : W => f z) (isLocalDiffeomorph_restrict_open W hf)) := by
  apply metricCInfConvergenceOnCompacts_of_coefficient_convergence W _ _ _ _ hc
    (fun n => contDiffOn_pullback_metric_coefficients (g n) W.isOpen (hs n).contMDiffOn)
    (contDiffOn_pullback_metric_coefficients h W.isOpen hf.contMDiffOn)
  · intro n z v w
    exact (localPullMetric_inner (g n) (fun z : W => s n z)
      (isLocalDiffeomorph_restrict_open W (hs n)) z v w).trans (by
        rw [pullbackMetricCoefficients_apply, mfderiv_restrict_open]
        rfl)
  · intro z v w
    exact (localPullMetric_inner h (fun z : W => f z) (isLocalDiffeomorph_restrict_open W hf)
      z v w).trans (by
        rw [pullbackMetricCoefficients_apply, mfderiv_restrict_open]
        rfl)

end DifferentialGeometry.CheegerGromovCompactness
