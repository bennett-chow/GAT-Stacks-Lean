/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularSliceDistanceRestriction
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDerived
import RicciFlow.Bamler.MetricFlow.HeatFlowCrossRestrict
/-! # Original chart densities through open time restrictions
Actual chart lifting preserves metric, slice maps and admissible chart times.
Original kernel poles need not belong to the restricted flow.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.MetricFlow.SmoothConvergence
variable {I J : Set ℝ} {F : MetricFlow.{u} I}
/-- Chart densities restrict along the actual time-slab inclusion. -/
theorem IsChartDensityBefore.restrictFlowTime {τ : ℝ}
    {μ : (F.restrict (inter_subset_left : I ∩ Iio τ ⊆ I)).ConjugateHeatFlow}
    {v : F.SpaceTime → ℝ} (hv : IsChartDensityBefore F τ μ v)
    (hJI : J ⊆ I) (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) :
    IsChartDensityBefore (F.restrict hJI) τ
      (μ.crossRestrict (inter_subset_left.trans hJI) (fun _ h => ⟨hJI h.1, h.2⟩))
      (fun z => v (F.restrictSpaceTimeEquiv hJI z).val) := by
  intro φ s hs hsτ
  let φ' := φ.liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hs' : s ∈ φ'.openTimes := by
    rw [RegularChart.liftTimeRestrictionOfLeftAccumulation_openTimes]
    exact hs
  exact hv φ' s hs' hsτ

/-- The original heat kernel remains a chart density, including poles excluded by the cut. -/
theorem isChartDensityBefore_originalHeatKernel_restrictFlowTime
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (hJI : J ⊆ I) (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) (x : F.SpaceTime) :
    IsChartDensityBefore (F.restrict hJI) x.time
      ((MetricFlow.kernelFlowFrom F x.time x.point inter_subset_left
          fun _ hs => hs.2.le).crossRestrict
        (inter_subset_left.trans hJI) (fun _ h => ⟨hJI h.1, h.2⟩))
      (fun z => F.regularPartHeatKernel x (F.restrictSpaceTimeEquiv hJI z).val) := by
  exact (isChartDensityBefore_regularPartHeatKernel hI hIl x).restrictFlowTime hJI hopen hleft
end Bamler.MetricFlow.SmoothConvergence
