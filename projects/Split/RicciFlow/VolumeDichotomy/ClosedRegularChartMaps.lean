/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceDistinguishedDensity

/-! # Local closed-flow chart convergence at the regular-slice consumer -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- Local geometric input from regular-set convergence. On a neighborhood of
each chart point the actual distinguished densities converge to the intrinsic
density of this chart, on the same maps and rows as the pullback metrics. -/
def ClosedRegularChartMapConvergence (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : Type u)
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {h : ℝ} (hh : 0 ≤ h) (b : ℝ) (Q : MetricFlowPair.{u} (Iic h))
      (full : Q.times = Iic h), Q.flow.IsFutureContinuous → Q.HasSingletonSlice h →
    ∀ D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q,
      let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
      let F := Q.flow.restrict ι
      ∀ (φ : F.RegularChart) (t : ℝ) (ht : t ∈ φ.openTimes) (x : φ.Carrier),
        ∃ U : Opens φ.Carrier, x ∈ U ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
          ∃ embed : ℕ → U → N,
          ∃ hd : ∀ i, IsLocalDiffeomorph (𝓡 φ.dim) 𝓘(ℝ, E) ∞ (embed i),
            (∀ i, Injective (embed i)) ∧
            MetricCInfConvergenceOnCompacts
              (fun i => localPullMetric (D.metric (s i) t) (embed i) (hd i))
              ((φ.metric t).restrictOpen U) ((φ.metric t).restrictOpen U) ∧
            TendstoLocallyUniformly (fun i y => D.sliceKernelDensity t (s i) (embed i y))
              (fun y : U => distinguishedStrictPastDensity full
                (φ.toSpaceTime (y.val, ⟨t, ht.1⟩))) atTop

/-- The same local maps supply the original compact-mass comparison, including
compact sets whose boundary carries mass. Chart exhaustion is separate. -/
theorem closedRegularSliceComparison_of_chart_maps
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] (H : ClosedRegularChartMapConvergence E N) :
    ClosedFourDimensionalRegularSliceComparison E N := by
  intro _ _ hdim h hh b Q full hcont hpole D ι F φ t ht x τ
  obtain ⟨U, hx, s, hs, emb, hd, hi, hg, hk⟩ := H hdim hh b Q full hcont hpole D φ t ht x
  exact ⟨D.regularSliceComparison_of_distinguished_density full φ t ht x U hx s hs emb
    hd hi hg hk⟩

end RicciFlow.VolumeDichotomy
