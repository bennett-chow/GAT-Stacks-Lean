/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedModelScalarBallSource
import RicciFlow.VolumeDichotomy.ClosedModelScalarBallChart
import RicciFlow.VolumeDichotomy.ClosedModelScalarBallTime
import RicciFlow.VolumeDichotomy.ClosedModelComparisonCharts
import DifferentialGeometry.Topology.Manifold.LocalCompactness

/-! # Closed-source scalar-ball assembly

The source coefficient is constructed from the witnessed closed flow. The
remaining terminal-chart producer is stated explicitly in the conditional
adapter; no independent source, metric or volume estimate is a caller input.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace CandidateCanonicalLimitWitness

/-- The exact all-time Proposition 2.2 volume input follows once the actual
witness produces late comparison charts. The source estimates, coefficient,
per-ball source index, first-exit scalar transfer and positive-time extension
are all derived here. -/
theorem scalar_ball_noncollapse_of_late_comparison_charts
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hcharts : ∀ p r, 0 < r →
      (∀ z ∈ riemannianBallOf (scalarCanonicalMetric hn 0) p r,
        metricScalarAt (scalarCanonicalMetric hn 0) z ≤ (r⁻¹) ^ 2) →
      ∀ᶠ i in atTop, Nonempty (SpatialScalarComparisonChart (scalarCanonicalMetric hn 0)
        (scaleMetric (W.source.scale i) (W.source.scale_pos i)
          (W.source.flow.family.metric (W.source.time i))) p r)) :
    ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η := by
  let : RegularSpace M :=
    DifferentialGeometry.Topology.Manifold.regularSpace_of_chartedSpace 𝓘(ℝ, E)
  let : RegularSpace N :=
    DifferentialGeometry.Topology.Manifold.regularSpace_of_chartedSpace 𝓘(ℝ, E)
  obtain ⟨κ,hκ,hv⟩ := W.source.exists_eventual_scaled_scalar_ball_volume
  apply exists_scalarBallNoncollapse_all_canonical_times hn
  refine ⟨κ / 8 ^ Module.finrank ℝ E,by positivity,?_⟩
  apply scalarBallNoncollapse_of_per_ball_source_volume (scalarCanonicalMetric hn 0)
    (fun i => scaleMetric (W.source.scale i) (W.source.scale_pos i)
      (W.source.flow.family.metric (W.source.time i))) rfl
  intro p r hr hR
  obtain ⟨i,hi,hchart⟩ := ((hv (r / 4) (by linarith)).and (hcharts p r hr hR)).exists
  obtain ⟨c⟩ := hchart
  exact ⟨i,c,hi (c.map p) (c.source_ball_scalar_bound hr)⟩
/-- A witnessed closed singularity model supplies exactly the uniform scalar
noncollapse input of Proposition 2.2. The chart producer uses the same `W`.
No Li–Wang regularity statement is discharged by this theorem. -/
theorem exists_uniform_scalar_ball_noncollapse
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) :
    ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η := by
  exact W.scalar_ball_noncollapse_of_late_comparison_charts
    (fun p r hr hR => W.eventually_terminal_scalar_comparison_chart p r hr hR)
end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
