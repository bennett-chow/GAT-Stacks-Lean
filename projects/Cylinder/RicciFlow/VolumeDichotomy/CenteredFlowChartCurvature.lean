/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredFlowChart
import RicciFlow.VolumeDichotomy.RescaledNeighborhood
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.UniformParameter

/-! # Scalar and metric-jet convergence in a centered spacetime chart -/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace CenteredSmoothFlowChart

variable {G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {x : ℕ → M}
  {a b r R : ℝ} {hab : a ≤ b}

theorem metricConvergence (c : CenteredSmoothFlowChart G x a b hab r R) {s : ℝ}
    (hs : s ∈ Icc a b) : MetricCInfConvergenceOnCompacts
      (fun n => localPullMetric (G (c.seq n) s) (c.chartMap n) (c.localDiffeo n))
      (c.flow.base.metric s) c.domain.metric := by
  intro K hK j ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (c.convergence K hK j ε hε)
  exact ⟨N, fun n hn => hN n hn s hs⟩

/-- All orders of metric coefficients on the *same* charts and interval. -/
theorem chartGram_jets (c : CenteredSmoothFlowChart G x a b hab r R) (y₀ : c.domain.M)
    (i j : Fin (Module.finrank ℝ E)) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) y₀).target) (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc a b, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ l (chartGramOnE
          (localPullMetric (G (c.seq n) s) (c.chartMap n) (c.localDiffeo n)) y₀ i j) y -
        iteratedFDeriv ℝ l (chartGramOnE (c.flow.base.metric s) y₀ i j) y‖ ≤ ε := by
  apply eventually_atTop.mpr
  exact chartGram_jets_uniform_of_metric_convergence _ _ c.domain.metric
    (fun K hK j ε hε => eventually_atTop.mp (c.convergence K hK j ε hε)) y₀ i j hK hKt l hε

theorem scalar_convergence_on_compact [T2Space M] [SigmaCompactSpace M]
    (c : CenteredSmoothFlowChart G x a b hab r R)
    {s : ℝ} (hs : s ∈ Icc a b) {K : Set c.domain.M} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n y => metricScalarAt (G (c.seq n) s) (c.chartMap n y))
      (fun y => metricScalarAt (c.flow.base.metric s) y) atTop K := by
  simpa only [metricScalarAt_localPull] using
    ((c.metricConvergence hs K hK 2).tendstoUniformlyOn_metricScalarAt hK)

theorem scalar_tendsto [T2Space M] [SigmaCompactSpace M]
    (c : CenteredSmoothFlowChart G x a b hab r R)
    {s : ℝ} (hs : s ∈ Icc a b) (y : c.domain.M) :
    Tendsto (fun n => metricScalarAt (G (c.seq n) s) (c.chartMap n y)) atTop
      (𝓝 (metricScalarAt (c.flow.base.metric s) y)) :=
  (c.scalar_convergence_on_compact hs isCompact_singleton).tendsto_at (mem_singleton y)

theorem scalar_basepoint_eq_one [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle 𝓘(ℝ, E) M)] [ConnectedSpace M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (hx : ∀ n, 0 < metricScalarAt g (x n))
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hx n)) x a b hab r R)
    (h₀ : 0 ∈ Icc a b) : metricScalarAt (c.flow.base.metric 0) c.domain.basepoint = 1 := by
  have ht := c.scalar_tendsto h₀ c.domain.basepoint
  simp only [c.center_eq, scalarBlowupMetric_scalar_one] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end CenteredSmoothFlowChart
end RicciFlow.VolumeDichotomy
