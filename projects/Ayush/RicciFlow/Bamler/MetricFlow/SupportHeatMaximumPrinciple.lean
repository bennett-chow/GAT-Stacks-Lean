/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportBoundedHeatExtension

/-!
# Heat-flow comparison from intrinsic support

An inequality on intrinsic support at one time controls the actual forward heat
values at every strictly later time. With an earlier time available everywhere,
support restriction reflects pointwise order and the exact uniform bound. In
particular the constructed bounded extension preserves order.
-/

open MeasureTheory Set Filter
open scoped NNReal

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Comparison on intrinsic support at one time propagates to every ambient
point at a strictly later time. -/
theorem HeatFlow.le_of_leOn_intrinsicSupport (u v : F.HeatFlow)
    (s t : I) (hst : s < t)
    (huv : ∀ y ∈ F.sliceSupport s, u.value s y ≤ v.value s y) (x : F.Slice t) :
    u.value t x ≤ v.value t x := by
  rw [u.reproduction s t hst.le x, v.reproduction s t hst.le x]
  apply integral_mono_ae (u.integrable s t hst.le x) (v.integrable s t hst.le x)
  filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hst x)] with y hy
  exact huv y hy

/-- With a strictly earlier time at every time, restriction to intrinsic
support reflects pointwise order on actual forward heat flows. -/
theorem HeatFlow.le_iff_le_onIntrinsicSupport
    (hI : ∀ t : I, ∃ s : I, s < t) (u v : F.HeatFlow) :
    (∀ t x, u.value t x ≤ v.value t x) ↔
      ∀ t x, u.toIntrinsicSupport.value t x ≤ v.toIntrinsicSupport.value t x := by
  constructor
  · exact fun h t x => h t x.val
  · intro h t x
    obtain ⟨s, hst⟩ := hI t
    exact u.le_of_leOn_intrinsicSupport v s t hst (fun y hy => h s ⟨y, hy⟩) x

/-- A norm bound on intrinsic support at one time controls all later ambient
heat values. The bound is transported without a loss in the constant. -/
theorem HeatFlow.norm_le_of_boundOn_intrinsicSupport (u : F.HeatFlow)
    (s t : I) (hst : s < t) (C : ℝ)
    (hu : ∀ y ∈ F.sliceSupport s, ‖u.value s y‖ ≤ C) (x : F.Slice t) :
    ‖u.value t x‖ ≤ C := by
  rw [u.reproduction s t hst.le x]
  have hb : ∀ᵐ y ∂F.kernel s t hst.le x, ‖u.value s y‖ ≤ C := by
    filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hst x)] with y hy
    exact hu y hy
  simpa using norm_integral_le_of_norm_le_const hb

/-- The exact uniform bound of an ambient heat flow can be tested on intrinsic
support when there is a strictly earlier time at every time. -/
theorem HeatFlow.bound_iff_bound_onIntrinsicSupport
    (hI : ∀ t : I, ∃ s : I, s < t) (u : F.HeatFlow) (C : ℝ) :
    (∀ t x, ‖u.value t x‖ ≤ C) ↔ ∀ t x, ‖u.toIntrinsicSupport.value t x‖ ≤ C := by
  constructor
  · exact fun h t x => h t x.val
  · intro h t x
    obtain ⟨s, hst⟩ := hI t
    exact u.norm_le_of_boundOn_intrinsicSupport s t hst C (fun y hy => h s ⟨y, hy⟩) x

/-- The actual bounded extension from support preserves pointwise order,
including when the two input flows have different uniform bounds. -/
theorem HeatFlow.fromIntrinsicSupportOfBounded_mono
    (hI : ∀ t : I, ∃ s : I, s < t) (u v : F.supportFlow.HeatFlow)
    (C D : ℝ≥0) (hu : ∀ t x, ‖u.value t x‖ ≤ C) (hv : ∀ t x, ‖v.value t x‖ ≤ D)
    (huv : ∀ t x, u.value t x ≤ v.value t x) :
    ∀ t x, (u.fromIntrinsicSupportOfBounded hI C hu).value t x ≤
      (v.fromIntrinsicSupportOfBounded hI D hv).value t x := by
  apply (HeatFlow.le_iff_le_onIntrinsicSupport hI _ _).mpr
  rw [u.toIntrinsicSupport_fromIntrinsicSupportOfBounded hI C hu,
    v.toIntrinsicSupport_fromIntrinsicSupportOfBounded hI D hv]
  exact huv

end Bamler.MetricFlow
