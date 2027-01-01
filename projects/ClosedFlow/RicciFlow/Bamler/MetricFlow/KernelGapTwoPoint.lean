/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TransportGap
import RicciFlow.MeasureTheory.MetricVariance.TwoPoint
/-! # Two-point tests for kernel transport gaps -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Equal terminal points have zero kernel transport gap. -/
theorem kernelTransportGap_self (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    (x : F.Slice t) : F.kernelTransportGap s t hst (x, x) = 0 := by
  simp [kernelTransportGap]
/-- The terminal kernel transport gap is symmetric. -/
theorem kernelTransportGap_comm (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    (x y : F.Slice t) : F.kernelTransportGap s t hst (x, y) =
      F.kernelTransportGap s t hst (y, x) := by
  simp only [kernelTransportGap, dist_comm x y,
    wassersteinOnePrimal_comm (F.kernelProbability s t hst x)]
/-- A two-point test detects exactly half the pointwise kernel gap. -/
theorem integral_kernelTransportGap_uniformPair
    (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t) (x y : F.Slice t) :
    (∫ z, ∫ w, F.kernelTransportGap s t hst (z, w)
      ∂(uniformPair x y : Measure (F.Slice t)) ∂(uniformPair x y : Measure (F.Slice t))) =
      F.kernelTransportGap s t hst (x, y) / 2 := by
  simp only [integral_uniformPair, F.kernelTransportGap_self,
    ← F.kernelTransportGap_comm s t hst x y]
  ring
end Bamler.MetricFlow
