/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularChartEntropyReference
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashOriginalAge

/-! # The regular-pole entropy reference from the original closed rows -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N]

/-- The same physical pole satisfies the frozen entropy reference at an earlier native
slice. The one-split and three-split estimates are inputs on the original closed flows. -/
theorem closedRegularChartEntropyReference_of_closed_radii
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    ClosedRegularChartEntropyReference E N := by
  intro _ _ dim h L hh Q full pole conc P F ε pos φ p t ht _ z
  obtain ⟨s,hs,hsp,_,mean⟩ := Closing.original_regular_pole_exists_small_age_potential_mean
    P dim full pole conc h17 hthree φ p t ht zero_lt_one pos
  refine ⟨⟨s,φ.times_subset hs.1⟩,hsp,?_⟩
  have clock : ((φ.toSpaceTime (p,t)).time : ℝ) = (t : ℝ) := rfl
  simpa only [F,z,clock,dim,Nat.cast_ofNat,show (4 : ℝ) / 2 = 2 by norm_num] using mean

end RicciFlow.VolumeDichotomy
