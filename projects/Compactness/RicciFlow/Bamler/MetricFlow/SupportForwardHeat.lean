/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ClosedSliceConjugateEquivalence
import RicciFlow.Bamler.MetricFlow.ForwardHeat

/-!
# Forward heat flows on intrinsic support

Forward heat flows restrict using the original kernels, and the heat/conjugate
heat pairing is preserved by the actual slice inclusions. If each time has a
strictly earlier time, agreement on intrinsic support determines the entire
forward heat flow. The past-time condition cannot be omitted at an initial time.
-/

open MeasureTheory ProbabilityTheory Set Filter

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Restrict a forward heat flow to closed slices containing intrinsic support.
The original rowwise integrability and reproduction laws are retained. -/
def HeatFlow.toClosedSlices (v : F.HeatFlow)
    (S : ∀ t : I, Set (F.Slice t)) (hS : ∀ t, IsClosed (S t))
    (hSupport : ∀ t, F.sliceSupport t ⊆ S t) :
    (F.restrictClosedSlices S hS hSupport).HeatFlow where
  value t x := v.value t x.val
  integrable s t hst x := by
    have h := v.integrable s t hst x.val
    rw [← F.restrictClosedSlices_map_kernel S hS hSupport s t hst x] at h
    exact (integrable_map_measure h.aestronglyMeasurable
      (F.restrictClosedSlices_measurableEmbedding S hS s).measurable.aemeasurable).mp h
  reproduction s t hst x := by
    exact (v.reproduction s t hst x.val).trans
      ((congrArg (fun η : Measure (F.Slice s) => ∫ y, v.value s y ∂η)
        (F.restrictClosedSlices_map_kernel S hS hSupport s t hst x)).symm.trans
          ((F.restrictClosedSlices_measurableEmbedding S hS s).integral_map (v.value s)))

/-- Forward-heat restriction keeps the value at the original point. -/
theorem HeatFlow.toClosedSlices_value (v : F.HeatFlow)
    (S : ∀ t : I, Set (F.Slice t)) (hS : ∀ t, IsClosed (S t))
    (hSupport : ∀ t, F.sliceSupport t ⊆ S t) (t : I)
    (x : (F.restrictClosedSlices S hS hSupport).Slice t) :
    (v.toClosedSlices S hS hSupport).value t x = v.value t x.val := rfl

/-- The forward heat flow on intrinsic support, with its actual inherited kernels. -/
def HeatFlow.toIntrinsicSupport (v : F.HeatFlow) : F.supportFlow.HeatFlow :=
  v.toClosedSlices F.sliceSupport F.isClosed_sliceSupport (fun _ => Subset.rfl)

/-- Restricting a forward heat flow keeps the original pointwise values. -/
theorem HeatFlow.toIntrinsicSupport_value (v : F.HeatFlow) (t : I)
    (x : F.supportFlow.Slice t) : v.toIntrinsicSupport.value t x = v.value t x.val := rfl

/-- Agreement on intrinsic support at one time determines every strictly
later heat value, including at ambient points outside intrinsic support. -/
theorem HeatFlow.value_eq_of_eqOn_intrinsicSupport (u v : F.HeatFlow)
    (s t : I) (hst : s < t)
    (huv : EqOn (u.value s) (v.value s) (F.sliceSupport s)) : u.value t = v.value t := by
  funext x
  rw [u.reproduction s t hst.le x, v.reproduction s t hst.le x]
  apply integral_congr_ae
  filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hst x)] with y hy
  exact huv hy

/-- Away from an initial time, forward heat evolution is determined by its
values on intrinsic support. No boundedness or concentration assumption is needed. -/
theorem HeatFlow.eq_of_eqOn_intrinsicSupport
    (hI : ∀ t : I, ∃ s : I, s < t) (u v : F.HeatFlow)
    (huv : ∀ s : I, EqOn (u.value s) (v.value s) (F.sliceSupport s)) : u = v := by
  apply HeatFlow.ext F
  intro t
  obtain ⟨s, hst⟩ := hI t
  exact u.value_eq_of_eqOn_intrinsicSupport v s t hst (huv s)

/-- When every time has a strictly earlier time, restricting forward heat
flows to closed slices containing intrinsic support is injective. -/
theorem HeatFlow.toClosedSlices_injective
    (S : ∀ t : I, Set (F.Slice t)) (hS : ∀ t, IsClosed (S t))
    (hSupport : ∀ t, F.sliceSupport t ⊆ S t)
    (hI : ∀ t : I, ∃ s : I, s < t) :
    Function.Injective (HeatFlow.toClosedSlices (F := F) · S hS hSupport) := by
  intro u v huv
  apply HeatFlow.eq_of_eqOn_intrinsicSupport hI u v
  intro s x hx
  exact congrArg (fun w : (F.restrictClosedSlices S hS hSupport).HeatFlow =>
    w.value s ⟨x, hSupport s hx⟩) huv

/-- With a strictly earlier time available at every time, restriction of
forward heat flows to intrinsic support is injective. -/
theorem HeatFlow.toIntrinsicSupport_injective (hI : ∀ t : I, ∃ s : I, s < t) :
    Function.Injective (HeatFlow.toIntrinsicSupport (F := F)) :=
  HeatFlow.toClosedSlices_injective F.sliceSupport F.isClosed_sliceSupport
    (fun _ => Subset.rfl) hI

/-- Integrability of the actual heat/conjugate-heat pairing is preserved by
closed-slice restriction, in both directions. -/
theorem HeatFlow.integrable_toClosedSlices_iff (v : F.HeatFlow) (μ : F.ConjugateHeatFlow)
    (S : ∀ t : I, Set (F.Slice t)) (hS : ∀ t, IsClosed (S t))
    (hSupport : ∀ t, F.sliceSupport t ⊆ S t) (t : I) :
    Integrable ((v.toClosedSlices S hS hSupport).value t)
      ((μ.toClosedSlices S hS hSupport).probability t).toMeasure ↔
        Integrable (v.value t) (μ.probability t).toMeasure := by
  exact (F.restrictClosedSlices_measurableEmbedding S hS t).integrable_map_iff.symm.trans
    (iff_of_eq (congrArg (fun η : Measure (F.Slice t) => Integrable (v.value t) η)
      (μ.toClosedSlices_map_probability S hS hSupport t)))

/-- The actual integral pairing is unchanged by closed-slice restriction.
The companion integrability equivalence identifies its finite-integral domain. -/
theorem HeatFlow.integral_toClosedSlices (v : F.HeatFlow) (μ : F.ConjugateHeatFlow)
    (S : ∀ t : I, Set (F.Slice t)) (hS : ∀ t, IsClosed (S t))
    (hSupport : ∀ t, F.sliceSupport t ⊆ S t) (t : I) :
    (∫ x, (v.toClosedSlices S hS hSupport).value t x
      ∂((μ.toClosedSlices S hS hSupport).probability t).toMeasure) =
        ∫ x, v.value t x ∂(μ.probability t).toMeasure := by
  exact ((F.restrictClosedSlices_measurableEmbedding S hS t).integral_map
    (v.value t)).symm.trans
      (congrArg (fun η : Measure (F.Slice t) => ∫ x, v.value t x ∂η)
        (μ.toClosedSlices_map_probability S hS hSupport t))

end Bamler.MetricFlow
