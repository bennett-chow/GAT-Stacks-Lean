/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedIntrinsicNashAtZeroAge
import RicciFlow.VolumeDichotomy.ClosedAmbientPoleRegularityFromNash

/-! # A uniform gap in zero-age entropy at singular poles of the original closed limit -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u v
namespace RicciFlow.VolumeDichotomy

/-- A singular interior pole has a fixed entropy deficit at age zero. The constant precedes
the presentation and pole. Both closed regularity inputs stay explicit. -/
theorem exists_original_zero_age_entropy_gap_at_singular_poles
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] :
    ∃ δ > (0 : ℝ), ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
      (_ : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
      (_ : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (_ : Q.HasSingletonSlice h)
      (_ : Q.flow.IsHConcentrated (bamlerHn 4)) (_ : BamlerUnitSplitStaticStatement E N)
      (_ : ClosedPastThreeSplitUnitRegularity E N)
      (z : Q.flow.SpaceTime) (_ : (z.time : ℝ) < h), ¬ Q.flow.IsRegularPoint z →
        (⨆ r, ambientPointedNashBefore Q full z r) ≤ -δ := by
  obtain ⟨ε,hε,detect⟩ := exists_closed_pole_regular_threshold_of_ambient_entropy E N
  refine ⟨ε / 2,by positivity,?_⟩
  intro h L hh Q P dim full pole conc h17 hthree z hz singular
  apply ciSup_le
  intro r
  by_contra! high
  let s : Q.times := ⟨r,full.ge ((show (r : ℝ) < z.time from r.2).le.trans (Q.subset z.time.2))⟩
  have bound : -ε / 2 ≤ ambientPointedNashBefore Q full z r := by linarith
  exact singular (isRegularPoint_iff_exists_hasLocalDimension.mpr
    ⟨4,detect P dim full pole conc h17 hthree z hz s r.2 bound⟩)

end RicciFlow.VolumeDichotomy
