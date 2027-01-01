/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusSingularDimension

/-! # The original positive-radius dimension at the singular-cover consumer -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N]

/-- Positive limsup on the actual physical source rows yields the dimension required by
the cover transfer, including on a model originally presented in arbitrary coordinates. -/
theorem ClosedNoncollapsedLimitPresentation.regularOfPositiveRowRadius_on_original_rows
    [CompactSpace N] [NeZero (Module.finrank ℝ E)]
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) :
    P.RegularOfPositiveRowRadius full := by
  exact P.regularOfPositiveRowRadius_of_original_comparison full hH hpole

/-- Only the two closed-flow unit regularity theorems enter the physical covering proof.
The criterion at positive original radius supplies the dimension on the limiting sequence. -/
theorem closedTerminalPoleSingularCover_of_two_closed_unit_estimates
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    ClosedTerminalPoleSingularCoverStatement E N := by
  exact closedTerminalPoleSingularCoverStatement_of_closed_flow_radius_theorems h17 hthree

end RicciFlow.VolumeDichotomy
