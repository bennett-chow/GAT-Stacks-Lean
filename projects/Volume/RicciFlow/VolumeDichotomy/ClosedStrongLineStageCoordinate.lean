/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceHeatChart
import RicciFlow.VolumeDichotomy.ClosedTimeIndependentHeatPullback
import RicciFlow.Bamler.Structure.Splitting
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # The original strong coordinate solves heat on each comparison member

First use the time-dependent stage chart of its source flow, then pull
back by the fixed spatial map from the limit chart carrier. The metric
in the resulting heat equation is the actual pulled-back stage metric.
-/
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow
open DifferentialGeometry.Analysis.Parabolic ProbabilityTheory
open RicciFlow.Bamler.Structure DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
  (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
  (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace N] in
/-- A component of the strong splitting map is a classical heat solution on
every closed subband, with ordinary interior time derivatives. -/
theorem strongSplitting_component_classical_on_subband
    {T η r a b : ℝ} {K : KernelFunction N} {k : ℕ} {y : Fin k → ℝ → N → ℝ}
    (hy : IsStrongSplittingMap g K T η r p y) (c : Fin k) (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc (splittingStart T η r) (splittingEnd T η r)) :
    IsHeatOn (RealTimeInterval.closed a b hab) (leviCivitaFamily g) (y c) := by
  classical
  have sm := hy.smooth c
  constructor
  · exact sm.mono (prod_mono (Ioo_subset_Icc_self.trans hsub) subset_rfl)
  · exact sm.continuousOn.mono (prod_mono hsub subset_rfl)
  · exact fun t ht => splitting_component_contMDiff sm (hsub ht)
  · intro t ht x
    have tt : t ∈ Ioo a b := ht
    have left := (hsub (left_mem_Icc.mpr hab)).1
    have right := (hsub (right_mem_Icc.mpr hab)).2
    have hd := (hy.heat c t (hsub (Ioo_subset_Icc_self tt)) x).hasDerivAt
      (Icc_mem_nhds (left.trans_lt tt.1) (tt.2.trans_le right))
    simpa only [laplacianAt_leviCivitaFamily, zero_mul, add_zero] using hd

open Classical in
/-- In a time-preserving comparison chart the signed coordinate obeys the
heat equation for the actual stage metric on the limit carrier. -/
theorem closedStrongLine_original_chart_coordinate_heat
    (φ : (closedPoleHeatPair hh n g hg p).flow.RegularChart) {a b : ℝ} (hab : a ≤ b)
    (hφ : Ioo a b ⊆ φ.times) {T η r : ℝ} {K : KernelFunction N}
    {k : ℕ} {y : Fin k → ℝ → N → ℝ} (hy : IsStrongSplittingMap g K T η r p y) (i : Fin k)
    (hsub : Icc a b ⊆ Icc (splittingStart T η r) (splittingEnd T η r))
    {j : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin j)) M]
    [IsManifold (𝓡 j) ∞ M] [T2Space M] (e : M → φ.Carrier)
    (he : IsLocalDiffeomorph (𝓡 j) (𝓡 φ.dim) ∞ e) :
    let u (t : ℝ) (x : M) := if ht : t ∈ φ.times then
      y i t ((φ.slice ⟨t, ht⟩ (e x)).val) else 0
    ∀ c ∈ Ioo a b, ∀ d ∈ Ioo a b, ∀ hcd : c ≤ d, IsHeatOn (RealTimeInterval.closed c d hcd)
      (leviCivitaFamily (fun t => localPullMetric (φ.metric t) e he)) u := by
  classical
  intro u c hc d hd hcd
  have hsol := strongSplitting_component_classical_on_subband g p hy i hab hsub
  have hstage := closedActualSlice_heat_pullback_on_chart hh n g hg p φ hab hφ
    (y i) hsol c hc d hd hcd
  exact closedLine_heat_pullback_on_slab (RealTimeInterval.closed c d hcd)
    (fun t => localPullMetric (φ.metric t) e he) φ.metric e he
    (fun t _ x v w => (localPullMetric_inner (φ.metric t) e he x v w).symm) _ hstage

end RicciFlow.VolumeDichotomy
