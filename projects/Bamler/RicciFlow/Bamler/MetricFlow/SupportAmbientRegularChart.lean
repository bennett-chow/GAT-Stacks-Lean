/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.SupportPastRegularChart

/-! # Ambient regularity of the original terminal-kernel support pair

The strict-past chart is open in the ambient support flow's natural topology.
It retains the original manifold, metric and dimension; no terminal assertion
is inferred from the single terminal support point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.SmoothFlow
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- The original strict-past identity chart, now in the ambient support flow. -/
def ricciFlowHeatKernelSupportRegularChart (hJ : OrdConnected J)
    (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (x₀ : M) :
    (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hflow hK).conjugateHeatKernelOfGreatest
        hT x₀)).flow.RegularChart := by
  apply MetricFlow.RegularChart.liftTimeRestrictionOfLeftAccumulation
    (ricciFlowHeatKernelSupportPastRegularChart hJ hJl hflow hK hT x₀)
  · have he : (Subtype.val ⁻¹' (J ∩ Iio T) : Set J) = {t : J | (t : ℝ) < T} := by
      apply Set.ext
      intro t
      exact ⟨fun h => h.2, fun h => ⟨t.2, h⟩⟩
    exact he.symm ▸ (isOpen_lt continuous_subtype_val continuous_const)
  · intro t
    apply MetricFlow.isLeftAccumulationTime_of_ordConnected (hJ.inter ordConnected_Iio) t
    obtain ⟨s, hs, hst⟩ := hJl t t.2.1
    exact ⟨⟨s, hs, hst.trans t.2.2⟩, hst⟩

/-- Every strict-past support point has an ambient chart of the original dimension. -/
theorem hasLocalDimension_ricciFlowHeatKernelSupport_of_lt (hJ : OrdConnected J)
    (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (x₀ : M)
    (x : (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hflow hK).conjugateHeatKernelOfGreatest hT x₀)).flow.SpaceTime)
    (hx : (x.time : ℝ) < T) :
    (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hflow hK).conjugateHeatKernelOfGreatest
        hT x₀)).flow.HasLocalDimension x n := by
  refine ⟨ricciFlowHeatKernelSupportRegularChart hJ hJl hflow hK hT x₀, rfl, ?_,
    (x.point.val, ⟨x.time, x.time.2, hx⟩), ?_⟩
  · exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hx))
  · cases x
    rfl

/-- The entire strict past lies in the ambient regular part. -/
theorem isRegularPoint_ricciFlowHeatKernelSupport_of_lt (hJ : OrdConnected J)
    (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (x₀ : M)
    (x : (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hflow hK).conjugateHeatKernelOfGreatest hT x₀)).flow.SpaceTime)
    (hx : (x.time : ℝ) < T) :
    (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hflow hK).conjugateHeatKernelOfGreatest
        hT x₀)).flow.IsRegularPoint x :=
  MetricFlow.isRegularPoint_iff_exists_hasLocalDimension.mpr
    ⟨n, hasLocalDimension_ricciFlowHeatKernelSupport_of_lt hJ hJl hflow hK hT x₀ x hx⟩

end Bamler.SmoothFlow
