/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalProportionalRowRadiusCount

/-! # Power-counting the true curvature-radius sublevels of closed source rows -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The covering constant comes from closed strong quantitative
stratification. Both unit regularity theorems are explicit. The time and
spatial radii of the enlarged original-source window remain fixed as the
target radius decreases. -/
theorem rowLowRadiusPowerCovers_of_closed_regularity (hdim : Module.finrank ℝ E = 4)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    P.RowLowRadiusPowerCovers := by
  intro s A d hd
  obtain ⟨K, hK, c, hc, cover⟩ := P.original_row_proportional_radius_power_covers
    hdim h17 hthree s A d hd
  refine ⟨K, hK, ?_⟩
  intro r hr hr1
  obtain ⟨k, bound, hcover⟩ := cover r hr hr1
  exact ⟨c * r, k, mul_pos hc hr, bound, hcover⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
