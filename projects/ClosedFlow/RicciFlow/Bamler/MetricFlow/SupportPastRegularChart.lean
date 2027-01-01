/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.OriginalRegularChart

/-! # The original Ricci flow on the strict past of its kernel support pair

The terminal support slice is a single point. Only the strict past is identified
with the original full flow, retaining its actual manifold, metrics and kernel.
The chart and full-regular-part conclusions here concern the restricted flow;
ambient support-flow regularity needs the additional open-time embedding.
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

/-- The original terminal-kernel support pair equals the original Ricci flow on
its strict past, through the actual inclusion on every slice. -/
def ricciFlowHeatKernelSupportPastIsometry (hJ : OrdConnected J)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (x₀ : M) :
    MetricFlow.FlowIsometry
      ((MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn hJ hflow hK).conjugateHeatKernelOfGreatest hT x₀)).flow.restrict
          (inter_subset_left : J ∩ Iio T ⊆ J))
      (metricFlowOfRicciFlowOn (hJ.inter ordConnected_Iio)
        (hflow.mono inter_subset_left) (hK.mono inter_subset_left)) := by
  exact MetricFlowPair.ofConjugateHeatFlowSupportFlowIsometry
    ((metricFlowOfRicciFlowOn hJ hflow hK).conjugateHeatKernelOfGreatest hT x₀)
    inter_subset_left (fun s => by
      rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _
        ⟨s, s.2.1⟩ ⟨T, hT.1⟩ s.2.2]
      exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ hJ _ _ _
        (t := ⟨T, hT.1⟩) s.2.2)

/-- The identity chart of the original Ricci flow, carried to its strict-past
terminal-kernel support restriction with the same manifold and metrics. -/
def ricciFlowHeatKernelSupportPastRegularChart (hJ : OrdConnected J)
    (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (x₀ : M) :
    ((MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hflow hK).conjugateHeatKernelOfGreatest hT x₀)).flow.restrict
        (inter_subset_left : J ∩ Iio T ⊆ J)).RegularChart :=
  (regularChartOfRicciFlowOn (hJ.inter ordConnected_Iio)
    (fun t ht => by
      obtain ⟨s, hs, hst⟩ := hJl t ht.1
      exact ⟨s, ⟨hs, hst.trans ht.2⟩, hst⟩)
    (hflow.mono inter_subset_left) (hK.mono inter_subset_left)).mapFlowIsometry
      (ricciFlowHeatKernelSupportPastIsometry hJ hflow hK hT x₀).symm

/-- Every point of the strict-past support restriction is regular for its own
natural topology, with the actual original identity chart as producer. -/
theorem regularPart_ricciFlowHeatKernelSupportPast_eq_univ (hJ : OrdConnected J)
    (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (x₀ : M) :
    ((MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hflow hK).conjugateHeatKernelOfGreatest hT x₀)).flow.restrict
        (inter_subset_left : J ∩ Iio T ⊆ J)).regularPart = univ := by
  apply eq_univ_of_forall
  intro x
  let c := ricciFlowHeatKernelSupportPastRegularChart hJ hJl hflow hK hT x₀
  refine ⟨c, self_mem_nhdsWithin, (x.point.val, x.time), ?_⟩
  cases x
  rfl

end Bamler.SmoothFlow
