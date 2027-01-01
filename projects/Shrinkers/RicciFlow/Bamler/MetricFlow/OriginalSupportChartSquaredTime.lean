/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalSupportChartContinuity

/-! # Squared curvature-radius comparison in original support charts

On an admitted closed time window strictly below the terminal pole, a support-chart
worldline has constant original spatial projection. The original Ricci-flow estimate
therefore controls the squared extended curvature radius in the same chart coordinates.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal

universe u

namespace Bamler.SmoothFlow

/-- The actual original squared curvature radius satisfies the dimensional time
comparison along every supported chart worldline on a closed window below the pole. -/
theorem original_support_chart_curvatureRadius_sq_comparison
    {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D)
    (hi : OrdConnected D.carrier) (hleft : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hreg : interior D.carrier ⊆ D.regular)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T : ℝ} (hT : IsGreatest D.carrier T) (pole : M)
    (φ : (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hi hf hK).conjugateHeatKernelOfGreatest hT
        pole)).flow.RegularChart)
    {a b : ℝ} (hab : a < b) (hw : Icc a b ⊆ φ.openTimes) (hbefore : b < T)
    (p : φ.Carrier) (s t : Icc a b) :
    curvatureRadius S (φ.slice ⟨t, (hw t.2).1⟩ p).val t ^ 2 ≤
      curvatureRadius S (φ.slice ⟨s, (hw s.2).1⟩ p).val s ^ 2 +
        ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) := by
  have hS : IsSolutionOn S := hf.isSolutionOn_of_ordConnected hi hab
    (fun q hq => φ.times_subset (hw hq).1)
  have hp := original_support_worldline hi hleft hf hK hT pole φ hw hbefore p s t
  rw [← hp]
  simpa only [finrank_euclideanSpace_fin] using
    curvatureRadius_sq_le_sq_add_time S hS hi hreg
      (φ.times_subset (hw s.2).1) (φ.times_subset (hw t.2).1)
      (φ.slice ⟨s, (hw s.2).1⟩ p).val

end Bamler.SmoothFlow
