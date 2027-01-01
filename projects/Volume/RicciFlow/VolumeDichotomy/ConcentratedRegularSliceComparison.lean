/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAllRegularChartHeatComparisons
import RicciFlow.VolumeDichotomy.ClosedRegularChartEntropyReference

/-! # Physical regular-chart comparisons for concentrated selected limits -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
/-- Same original source, charts, and distinguished masses, only on actual concentrated limits. -/
def ClosedConcentratedRegularSliceComparison (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : Type u)
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {h : ℝ} (hh : 0 ≤ h) (b : ℝ) (Q : MetricFlowPair.{u} (Iic h))
      (full : Q.times = Iic h), Q.flow.IsFutureContinuous → Q.HasSingletonSlice h →
    Q.flow.IsHConcentrated (bamlerHn 4) →
    ∀ D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q,
      let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
      let F := Q.flow.restrict ι
      ∀ (φ : F.RegularChart) (t : ℝ) (ht : t ∈ φ.openTimes) (x : φ.Carrier),
        let τ : Q.times := ⟨t,ι (φ.times_subset ht.1)⟩
        Nonempty (RegularSliceComparison (φ.metric t) x (fun i => D.metric i t) (D.sliceKernel t)
          (fun C => (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)).real
            (φ.slice ⟨t,ht.1⟩ '' C)))

/-- Original-row chart convergence supplies comparisons on each selected concentrated limit. -/
theorem closedConcentratedRegularSliceComparison_of_regular_pole_ages
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N]
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (ages : ClosedRegularChartEntropyReference E N) :
    ClosedConcentratedRegularSliceComparison E N := by
  intro _ _ dim h hh b Q full _ pole conc D ι F φ t ht x
  obtain ⟨σ, hσ, compare⟩ := D.original_regular_comparisons_of_chart_entropy
    dim full pole conc h17 hthree (ages dim full pole conc D)
  obtain ⟨c, _, _⟩ := compare φ ht x
  exact ⟨c⟩

end RicciFlow.VolumeDichotomy
