/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineReferenceEntropySplit
import RicciFlow.VolumeDichotomy.ClosedRegularChartEntropyReference

/-! # The native regular-pole entropy input at the frozen strong-line theorem -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N]

/-- The measured Gaussian product used in Proposition 2.2 follows from the two
closed-flow regularity theorems and the regular-pole entropy reference on the
original closed presentation. No singular-dimension estimate enters this implication. -/
theorem closedFourDimensionalStrongLimitLine_of_regular_chart_entropy
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (ages : ClosedRegularChartEntropyReference E N) : ClosedFourDimensionalStrongLimitLine E N := by
  intro _ _ dim h hh g hg p δ H hδ hlim split entropy X
  obtain ⟨L, hN⟩ := entropy
  obtain ⟨ε, pos, produce⟩ := closedStrongLine_strict_past_split_of_regular_chart_entropy
    dim h17 hthree
  exact produce hh g hg p hδ hlim split hN X
    (ages dim X.allTimes X.pole (dim ▸ (X.bounds _ Subset.rfl).concentrated)
      (X.closedNoncollapsedPresentation hh g hg p L hN) ε pos)

end RicciFlow.VolumeDichotomy
