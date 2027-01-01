/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorCovariantTopology
import RicciFlow.Geometry.Metric.SmoothMetricCovariantSeminorms
import RicciFlow.Geometry.Metric.SmoothMetricTopology

/-!
# Intrinsic convergence in the actual smooth metric topology

The installed metric topology is pulled back along the genuine metric tensor.
On a compact manifold it agrees with the existing covariant convergence predicates.
The underlying filter and parameter criteria are not restricted to sequences.
-/

noncomputable section
open Set Topology TopologicalSpace Filter
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Filter convergence in the installed metric topology is convergence of actual tensors. -/
theorem tendsto_iff_metricTensorField {P : Type*}
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) (l : Filter P)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Tendsto g l (𝓝 h) ↔ Tendsto (fun p => metricTensorField (g p)) l (𝓝 (metricTensorField h)) := by
  change Tendsto g l (@nhds _ (TopologicalSpace.induced metricTensorField inferInstance) h) ↔ _
  rw [nhds_induced, tendsto_comap_iff]
  rfl

variable [T2Space M] [CompactSpace M]

/-- Arbitrary-filter metric convergence is intrinsic seminorm decay of tensor differences. -/
theorem tendsto_iff_covariantSeminorm (R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {P : Type*} (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) (l : Filter P)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Tendsto g l (𝓝 h) ↔ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ p in l,
      SmoothTensorTopology.covariantSeminorm R (⊤ : Compacts M) m
        (metricTensorField (g p) - metricTensorField h) < ε := by
  rw [tendsto_iff_metricTensorField, SmoothTensorTopology.tendsto_iff_covariantSeminorm R]

/-- An arbitrary parameter family is continuous exactly when metric tensor differences
decay in every intrinsic covariant seminorm at every parameter value. -/
theorem continuous_iff_covariantSeminorm (R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {P : Type*} [TopologicalSpace P] (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Continuous g ↔ ∀ (p : P) (m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ q in 𝓝 p,
      SmoothTensorTopology.covariantSeminorm R (⊤ : Compacts M) m
        (metricTensorField (g q) - metricTensorField (g p)) < ε := by
  rw [continuous_iff_metricTensorField, SmoothTensorTopology.continuous_iff_covariantSeminorm R]

/-- The pinned whole-base metric sequence predicate equals actual topological convergence. -/
theorem tendsto_iff_metricCInfConvergenceOn (R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Tendsto g atTop (𝓝 h) ↔ CheegerGromovCompactness.MetricCInfConvergenceOn univ g h R := by
  rw [tendsto_iff_covariantSeminorm R]
  change _ ↔ CheegerGromovCompactness.MetricCInfConvergenceOn
    (↑(⊤ : Compacts M)) g h R
  rw [CheegerGromovCompactness.metricCInfConvergenceOn_iff_covariantSeminorm]
  simp only [eventually_atTop]

/-- On a compact base, the all-compact-set sequence predicate equals actual convergence. -/
theorem tendsto_iff_metricCInfConvergenceOnCompacts (R : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Tendsto g atTop (𝓝 h) ↔ CheegerGromovCompactness.MetricCInfConvergenceOnCompacts g h R := by
  rw [CheegerGromovCompactness.metricCInfConvergenceOnCompacts_iff_univ,
    tendsto_iff_metricCInfConvergenceOn R]

/-- The pinned all-compact-set predicate is independent of the smooth reference metric. -/
theorem metricCInfConvergenceOnCompacts_reference_iff
    (R S : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    CheegerGromovCompactness.MetricCInfConvergenceOnCompacts g h R ↔
      CheegerGromovCompactness.MetricCInfConvergenceOnCompacts g h S :=
  (tendsto_iff_metricCInfConvergenceOnCompacts R g h).symm.trans
    (tendsto_iff_metricCInfConvergenceOnCompacts S g h)

end DifferentialGeometry.SmoothRiemannianMetric
