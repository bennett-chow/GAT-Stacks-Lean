/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalClockFootpointKernel
import RicciFlow.VolumeDichotomy.ClosedPastPoleCoverWindow
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas

/-! # The same prescribed terminal-pole window retains the clock footpoint -/
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.Closing

/-- Enlarge only the spatial transport radius of the ORIGINAL terminal-pole
window. The original earlier base, terminal pole and both transition laws are
retained, so the existing localized fixed-slice volume estimate applies. -/
theorem closedPastPoleCoverWindow_transport_of_common_base_cost
    {h : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h)
    (x y : (closedLimitStrictPast Q full).SpaceTime)
    (hsx : s ≤ x.time) (hsy : s ≤ y.time) {A : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (inside : x ∈ closedPastPoleCoverWindow Q full p s A)
    (cost : wassersteinOnePrimal
      ((closedLimitStrictPast Q full).kernelProbability s x.time hsx x.point)
      ((closedLimitStrictPast Q full).kernelProbability s y.time hsy y.point) ≤
        ENNReal.ofReal B) :
    y ∈ closedPastPoleCoverWindow Q full p s (A + ⟨B,hB⟩) := by
  let F := closedLimitStrictPast Q full
  let a : Q.times := ⟨s, full.ge (mem_Iic.mpr s.2.le)⟩
  let t : Q.times := ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩
  let reference : ProbabilityMeasure (F.Slice s) := Q.flow.kernelProbability a t s.2.le p
  obtain ⟨_,bound⟩ := inside
  have enlarged := common_base_window_transport_lt F s x.time y.time hsx hsy
    reference x.point y.point hB bound cost
  refine ⟨hsy,?_⟩
  rw [ENNReal.ofReal_eq_coe_nnreal (add_nonneg A.coe_nonneg hB)] at enlarged
  exact enlarged

namespace ClosedPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Passing from the prescribed open pair to the fully defined strict past
changes only membership proofs. These are the SAME original transition laws. -/
theorem original_open_kernel_probability_eq_strict_past (full : Q.times = Iic h)
    (s t : (P.originalOpenPairs none).times) (hst : s ≤ t)
    (x : (P.originalOpenPairs none).flow.Slice t) :
    (P.originalOpenPairs none).flow.kernelProbability s t hst x =
      (closedLimitStrictPast Q full).kernelProbability
        ⟨s, s.property.1⟩ ⟨t, t.property.1⟩ hst x := by
  rfl

end ClosedPresentation

end RicciFlow.VolumeDichotomy.Closing
