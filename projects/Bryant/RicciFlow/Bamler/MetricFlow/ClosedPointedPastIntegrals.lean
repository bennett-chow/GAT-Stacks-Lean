/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ClosedPointedPastKernel

/-! # Heat-kernel tests on a pointed past with an almost everywhere regular earlier slice -/
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open Bamler.MetricFlow
open scoped Topology ENNReal
universe u
namespace Bamler.MetricFlowPair
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {I : Set ℝ} (P : MetricFlowPair.{u} I) {a b : ℝ} (hb : b ∈ P.times)
  (q : P.flow.Slice ⟨b, hb⟩) (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT

/-- Restricting to the completed pointed past preserves every earlier-row integral.
The identity holds for arbitrary real tests because the projection in the strict past
is a measurable equivalence. -/
theorem integral_kernel_closedPointedPast (x : (Q).flow.SpaceTime)
    (s : Ioc a b) (hsx : s < x.time) (v : P.flow.Slice ⟨s, hW s.2⟩ → ℝ) :
    (∫ y, v y.val ∂(Q).flow.kernel s x.time hsx.le x.point) =
      ∫ y, v y ∂P.flow.kernel ⟨s, hW s.2⟩ ⟨x.time, hW x.time.2⟩ hsx.le x.point.val := by
  let μ := (Q).flow.kernel s x.time hsx.le x.point
  have hsW : (s : ℝ) ∈ Ioo a b :=
    ⟨s.2.1, lt_of_lt_of_le (show (s : ℝ) < x.time from hsx) x.time.2.2⟩
  let j := P.closedPointedPastFlowIsometry ⟨b, hb⟩ q hW hT Ioo_subset_Ioc_self Ioo_subset_Iio_self
  let i := (j.slice ⟨s, hsW⟩).toHomeomorph.toMeasurableEquiv
  have hm : μ.map i = P.flow.kernel ⟨s, hW s.2⟩ ⟨x.time, hW x.time.2⟩ hsx.le x.point.val :=
    ofConjugateHeatFlowSupport_map_kernel (P.closedPointedPastMeasure ⟨b, hb⟩ q hW hT)
      s x.time hsx.le x.point
  exact (integral_map_equiv (μ := μ) i v).symm.trans (congrArg (fun m => ∫ y, v y ∂m) hm)

/-- An exceptional set of earlier points with zero heat probability may contain
singular points. The pole itself may also be singular. -/
theorem integral_regularPartHeatKernel_closedPointedPast_of_ae (hI : P.times.OrdConnected)
    (hl : ∀ t ∈ P.times, ∃ s ∈ P.times, s < t) (x : (Q).flow.SpaceTime)
    (s : Ioc a b) (hsx : s < x.time)
    (hy : ∀ᵐ y ∂P.flow.kernel ⟨s, hW s.2⟩ ⟨x.time, hW x.time.2⟩ hsx.le x.point.val,
      P.flow.IsRegularPoint ⟨⟨s, hW s.2⟩, y⟩) (v : P.flow.Slice ⟨s, hW s.2⟩ → ℝ → ℝ) :
    (∫ y, v y.val ((Q).flow.regularPartHeatKernel x ⟨s, y⟩)
      ∂(Q).flow.kernel s x.time hsx.le x.point) =
    ∫ y, v y (P.flow.regularPartHeatKernel ⟨⟨x.time, hW x.time.2⟩, x.point.val⟩ ⟨⟨s, hW s.2⟩, y⟩)
      ∂P.flow.kernel ⟨s, hW s.2⟩ ⟨x.time, hW x.time.2⟩ hsx.le x.point.val := by
  let ν := (Q).flow.kernel s x.time hsx.le x.point
  have hsW : (s : ℝ) ∈ Ioo a b :=
    ⟨s.2.1, lt_of_lt_of_le (show (s : ℝ) < x.time from hsx) x.time.2.2⟩
  let j := P.closedPointedPastFlowIsometry ⟨b, hb⟩ q hW hT Ioo_subset_Ioc_self Ioo_subset_Iio_self
  let i := (j.slice ⟨s, hsW⟩).toHomeomorph.toMeasurableEquiv
  have hm : ν.map i = P.flow.kernel ⟨s, hW s.2⟩ ⟨x.time, hW x.time.2⟩ hsx.le x.point.val :=
    ofConjugateHeatFlowSupport_map_kernel (P.closedPointedPastMeasure ⟨b, hb⟩ q hW hT)
      s x.time hsx.le x.point
  rw [← hm] at hy
  refine Eq.trans (integral_congr_ae ?_) (P.integral_kernel_closedPointedPast hb q hW hT x s hsx _)
  filter_upwards [ae_of_ae_map i.measurable.aemeasurable hy] with y h
  exact congrArg (v y.val) (P.regularPartHeatKernel_closedPointedPast hb q hW hT hI hl x s hsx y h)

end Bamler.MetricFlowPair
