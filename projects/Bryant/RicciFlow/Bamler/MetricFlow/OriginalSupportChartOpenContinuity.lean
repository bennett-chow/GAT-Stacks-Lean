/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalSupportChartContinuity
/-! # Original support-chart continuity on the full relative-open time domain
Chart worldlines have a fixed original spatial projection throughout the admitted
interval before the pole. The actual original radius is jointly continuous there,
with the analytic solution law derived from the original source hypotheses.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u
namespace Bamler.SmoothFlow
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- The original projection is jointly continuous on the full relative-open chart
domain strictly before the terminal pole, with no extra absolute-interior restriction. -/
theorem continuous_original_support_chart_projection_open
    {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}
    (hJ : OrdConnected J) (hleft : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) (hK : IsEvolvingHeatKernelOn g J K)
    {T : ℝ} (hT : IsGreatest J T) (pole : M)
    (φ : (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hf hK).conjugateHeatKernelOfGreatest hT
        pole)).flow.RegularChart)
    : Continuous (fun z : ↥(φ.openTimes ∩ Iio T) × φ.Carrier =>
      (φ.slice ⟨z.1, z.1.2.1.1⟩ z.2).val) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc : Continuous (fun w : ↥(φ.openTimes ∩ Iio T) × φ.Carrier =>
      (φ.slice ⟨z.1, z.1.2.1.1⟩ w.2).val) :=
    (continuous_subtype_val.comp (φ.continuous_slice _)).comp continuous_snd
  apply hc.continuousAt.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro w
  have hw : Icc (min (w.1 : ℝ) z.1) (max (w.1 : ℝ) z.1) ⊆ φ.openTimes :=
    φ.ordConnected_openTimes.uIcc_subset w.1.2.1 z.1.2.1
  have hb : max (w.1 : ℝ) z.1 < T := max_lt_iff.mpr ⟨w.1.2.2, z.1.2.2⟩
  exact original_support_worldline hJ hleft hf hK hT pole φ hw hb w.2
    ⟨w.1, min_le_left _ _, le_max_left _ _⟩ ⟨z.1, min_le_right _ _, le_max_right _ _⟩

/-- The actual original extended curvature radius is jointly continuous on the
full relative-open support-chart domain strictly before the terminal pole. -/
theorem continuous_original_support_chart_curvatureRadius_open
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
    : Continuous (fun z : ↥(φ.openTimes ∩ Iio T) × φ.Carrier =>
      curvatureRadius S (φ.slice ⟨z.1, z.1.2.1.1⟩ z.2).val z.1) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have ht : (z.1 : ℝ) ∈ D.carrier := φ.times_subset z.1.2.1.1
  obtain ⟨a, ha, hat⟩ := hleft z.1 ht
  have hS : IsSolutionOn S := hf.isSolutionOn_of_ordConnected hi hat (hi.out ha ht)
  have hc := continuous_original_support_chart_projection_open hi hleft hf hK hT pole φ
  have hr : Continuous (fun w : ↥(φ.openTimes ∩ Iio T) × φ.Carrier =>
      curvatureRadius S (φ.slice ⟨w.1, w.1.2.1.1⟩ w.2).val w.1) :=
    (continuousOn_curvatureRadius S hS hi hreg).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk hc)
      (fun w => ⟨φ.times_subset w.1.2.1.1, mem_univ _⟩)
  exact hr.continuousAt

end Bamler.SmoothFlow
