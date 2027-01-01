/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.ChartFieldContinuity
import RicciFlow.Analysis.Calculus.Compactness.PositiveUniformLimits
import DifferentialGeometry.Geometry.Metric.Family.Continuity

/-! # Positive coordinate density on the full time carrier -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem continuousOn_chartGram_carrier
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) (p : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × E => chartGramOnE (g q.1) p i j q.2)
      (D.carrier ×ˢ (extChartAt I p).target) := by
  have harg : ContinuousOn (fun q : ℝ × E => (q.1, (extChartAt I p).symm q.2))
      (D.carrier ×ˢ (extChartAt I p).target) :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt_symm (I := I) p).comp
      continuousOn_snd (fun q hq => hq.2))
  have hh := (hg.chartGramMatrix_continuousOn_carrier p i j).comp harg
    (fun q hq => ⟨hq.1, extChartAt_symm_mem_trivializationAt_baseSet p hq.2⟩)
  exact hh

/-- The actual coordinate density is jointly continuous on the entire carrier,
including its endpoints. Only the metric family's carrier continuity is used. -/
theorem continuousOn_chartDensity_carrier
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) (p : M) :
    ContinuousOn (fun q : ℝ × E => chartDensityOnE (g q.1) p q.2)
      (D.carrier ×ˢ (extChartAt I p).target) :=
  RicciFlow.Geometry.Metric.continuousOn_chartDensity_of_gram
    (fun q : ℝ × E => g q.1) p Prod.snd (continuousOn_chartGram_carrier hg p)

/-- One strictly positive bound controls the actual coordinate volume density
on any compact time subset of the carrier and compact chart set. In particular,
the full original closed interval is allowed, without a time shrink or extension. -/
theorem exists_chartDensity_lower_bound_compact_time
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) (p : M) {J : Set ℝ} {K : Set E}
    (hJ : IsCompact J) (hJD : J ⊆ D.carrier)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ J, ∀ y ∈ K, δ ≤ chartDensityOnE (g t) p y := by
  have hc := (continuousOn_chartDensity_carrier hg p).mono (prod_mono hJD hKt)
  have hp : ∀ q ∈ J ×ˢ K, 0 < chartDensityOnE (g q.1) p q.2 := by
    intro q hq
    apply chartDensity_pos
    exact extChartAt_symm_mem_trivializationAt_baseSet p (hKt hq.2)
  obtain ⟨δ, hδ, hbound⟩ :=
    RicciFlow.Analysis.Calculus.Compactness.exists_positive_lower_bound_on_compact
      (hJ.prod hK) hc hp
  exact ⟨δ, hδ, fun t ht y hy => hbound (t, y) ⟨ht, hy⟩⟩
end RicciFlow.Geometry.Metric.Family
