/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportClosedSliceCompatibility
import RicciFlow.Bamler.MetricFlow.SupportConjugateEquivalence

/-!
# Conjugate heat flows on closed slices containing intrinsic support

The existing support lift and canonical support comparison give the lift to
any closed-slice restriction containing intrinsic support. This reuses the
existing constructors and proves the actual inclusion law and uniqueness.
The conjugate heat flows have the entire original time domain.
-/

open MeasureTheory ProbabilityTheory Set

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}
variable (S : ∀ t : I, Set (F.Slice t)) (hS : ∀ t, IsClosed (S t))
variable (hSupport : ∀ t, F.sliceSupport t ⊆ S t)

/-- Lift the actual conjugate probabilities to any closed slices containing
intrinsic support, using the existing support equivalence and flow isometry. -/
noncomputable def ConjugateHeatFlow.toClosedSlices (μ : F.ConjugateHeatFlow) :
    (F.restrictClosedSlices S hS hSupport).ConjugateHeatFlow :=
  ((F.restrictClosedSlicesSupportFlowIsometry S hS hSupport).symm.mapConjugateHeatFlow
    μ.toIntrinsicSupport).fromIntrinsicSupport

/-- Inclusion recovers the original probabilities at every original time. -/
theorem ConjugateHeatFlow.toClosedSlices_map_probability (μ : F.ConjugateHeatFlow) (t : I) :
    ((μ.toClosedSlices S hS hSupport).probability t).toMeasure.map Subtype.val =
      (μ.probability t).toMeasure := by
  let G := F.restrictClosedSlices S hS hSupport
  let e := F.restrictClosedSlicesSupportFlowIsometry S hS hSupport
  change (((μ.toIntrinsicSupport.probability t).toMeasure.map (e.symm.slice t)).map
      (Subtype.val : G.supportFlow.Slice t → G.Slice t)).map
        (Subtype.val : G.Slice t → F.Slice t) = _
  refine (Measure.map_map
    (F.restrictClosedSlices_measurableEmbedding S hS t).measurable
    (G.supportFlow_measurableEmbedding t).measurable).trans ?_
  refine (Measure.map_map
    ((F.restrictClosedSlices_measurableEmbedding S hS t).measurable.comp
      (G.supportFlow_measurableEmbedding t).measurable)
    (e.symm.slice t).continuous.measurable).trans ?_
  exact μ.toIntrinsicSupport_map_probability t

/-- The lift is uniquely determined by the actual original probabilities. -/
theorem ConjugateHeatFlow.toClosedSlices_eq_iff (μ : F.ConjugateHeatFlow)
    (ν : (F.restrictClosedSlices S hS hSupport).ConjugateHeatFlow) :
    μ.toClosedSlices S hS hSupport = ν ↔
      ∀ t, (ν.probability t).toMeasure.map Subtype.val = (μ.probability t).toMeasure := by
  constructor
  · rintro rfl
    exact μ.toClosedSlices_map_probability S hS hSupport
  · intro hν
    apply ConjugateHeatFlow.ext
    intro t
    apply Subtype.ext
    apply (F.restrictClosedSlices_measurableEmbedding S hS t).map_injective
    exact (μ.toClosedSlices_map_probability S hS hSupport t).trans (hν t).symm

/-- Closed-slice restriction containing intrinsic support preserves exactly
the conjugate heat flows on the same time domain. The inverse is inclusion. -/
noncomputable def closedSliceConjugateHeatFlowEquiv :
    F.ConjugateHeatFlow ≃ (F.restrictClosedSlices S hS hSupport).ConjugateHeatFlow where
  toFun μ := μ.toClosedSlices S hS hSupport
  invFun ν := F.restrictClosedSlicesMapConjugateHeatFlow S hS hSupport Subset.rfl ν
  left_inv μ := by
    apply ConjugateHeatFlow.ext
    intro t
    exact Subtype.ext (μ.toClosedSlices_map_probability S hS hSupport t)
  right_inv ν := by
    apply (ConjugateHeatFlow.toClosedSlices_eq_iff S hS hSupport _ ν).mpr
    intro t
    rfl

end Bamler.MetricFlow
