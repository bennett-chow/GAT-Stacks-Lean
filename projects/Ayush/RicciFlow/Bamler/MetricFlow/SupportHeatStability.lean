/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportHeatMaximumPrinciple

/-!
# Stability of bounded heat extension from intrinsic support

A difference bound on one support slice controls the two ambient heat flows at
all strictly later times. The arbitrary-time bounded extension preserves order
and uniform difference bounds, including at a first time, where both extensions
assign zero to the discarded points.
-/

open MeasureTheory Set Filter
open scoped NNReal
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A difference bound on intrinsic support propagates to all ambient points at
any strictly later time, without increasing the constant. -/
theorem HeatFlow.norm_sub_le_of_boundOn_intrinsicSupport (u v : F.HeatFlow)
    (s t : I) (hst : s < t) (C : ℝ)
    (huv : ∀ y ∈ F.sliceSupport s, ‖u.value s y - v.value s y‖ ≤ C)
    (x : F.Slice t) : ‖u.value t x - v.value t x‖ ≤ C := by
  rw [u.reproduction s t hst.le x, v.reproduction s t hst.le x,
    ← integral_sub (u.integrable s t hst.le x) (v.integrable s t hst.le x)]
  have hb : ∀ᵐ y ∂F.kernel s t hst.le x, ‖u.value s y - v.value s y‖ ≤ C := by
    filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hst x)] with y hy
    exact huv y hy
  simpa using norm_integral_le_of_norm_le_const hb

/-- The bounded ambient extension preserves uniform difference bounds, including
on time sets with a first time. The two inputs may have different bounds. -/
theorem HeatFlow.boundedAmbientExtension_norm_sub_le (u v : F.supportFlow.HeatFlow)
    (C D : ℝ≥0) (hu : ∀ t x, ‖u.value t x‖ ≤ C) (hv : ∀ t x, ‖v.value t x‖ ≤ D)
    (ε : ℝ≥0) (huv : ∀ t x, ‖u.value t x - v.value t x‖ ≤ ε) (t : I) (x : F.Slice t) :
    ‖(u.boundedAmbientExtension C hu).value t x -
      (v.boundedAmbientExtension D hv).value t x‖ ≤ ε := by
  by_cases ht : ∃ s : I, s < t
  · obtain ⟨s, hst⟩ := ht
    apply HeatFlow.norm_sub_le_of_boundOn_intrinsicSupport _ _ s t hst ε
    intro y hy
    rw [u.boundedAmbientExtension_value_onSupport C hu s ⟨y, hy⟩,
      v.boundedAmbientExtension_value_onSupport D hv s ⟨y, hy⟩]
    exact huv s ⟨y, hy⟩
  · have hleast : ∀ s : I, t ≤ s := fun s => le_of_not_gt (fun hst => ht ⟨s, hst⟩)
    by_cases hx : x ∈ F.sliceSupport t
    · rw [u.boundedAmbientExtension_value_onSupport C hu t ⟨x, hx⟩,
        v.boundedAmbientExtension_value_onSupport D hv t ⟨x, hx⟩]
      exact huv t ⟨x, hx⟩
    · rw [u.boundedAmbientExtension_initial_value C hu t hleast x hx,
        v.boundedAmbientExtension_initial_value D hv t hleast x hx, sub_self, norm_zero]
      exact ε.property

/-- The arbitrary-time bounded extension preserves pointwise order, including
at an initial time. No full-support or past-time hypothesis is required. -/
theorem HeatFlow.boundedAmbientExtension_mono (u v : F.supportFlow.HeatFlow)
    (C D : ℝ≥0) (hu : ∀ t x, ‖u.value t x‖ ≤ C) (hv : ∀ t x, ‖v.value t x‖ ≤ D)
    (huv : ∀ t x, u.value t x ≤ v.value t x) (t : I) (x : F.Slice t) :
    (u.boundedAmbientExtension C hu).value t x ≤
      (v.boundedAmbientExtension D hv).value t x := by
  by_cases ht : ∃ s : I, s < t
  · obtain ⟨s, hst⟩ := ht
    apply HeatFlow.le_of_leOn_intrinsicSupport _ _ s t hst
    intro y hy
    rw [u.boundedAmbientExtension_value_onSupport C hu s ⟨y, hy⟩,
      v.boundedAmbientExtension_value_onSupport D hv s ⟨y, hy⟩]
    exact huv s ⟨y, hy⟩
  · have hleast : ∀ s : I, t ≤ s := fun s => le_of_not_gt (fun hst => ht ⟨s, hst⟩)
    by_cases hx : x ∈ F.sliceSupport t
    · rw [u.boundedAmbientExtension_value_onSupport C hu t ⟨x, hx⟩,
        v.boundedAmbientExtension_value_onSupport D hv t ⟨x, hx⟩]
      exact huv t ⟨x, hx⟩
    · rw [u.boundedAmbientExtension_initial_value C hu t hleast x hx,
        v.boundedAmbientExtension_initial_value D hv t hleast x hx]

/-- Uniform convergence on one intrinsic-support slice implies uniform
convergence of the actual heat flows on the whole strict future slab. No
boundedness assumption on the individual flows is necessary. -/
theorem HeatFlow.tendstoUniformlyOn_strictFuture_of_support {α : Type*}
    (u : α → F.HeatFlow) (v : F.HeatFlow) (l : Filter α) (s : I)
    (h : TendstoUniformly (fun a => (u a).toIntrinsicSupport.value s)
      (v.toIntrinsicSupport.value s) l) :
    TendstoUniformlyOn (fun a (x : F.SpaceTime) => (u a).value x.time x.point)
      (fun x : F.SpaceTime => v.value x.time x.point) l {x | s < x.time} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε / 2) (half_pos hε)] with a ha
  intro x hx
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (v.norm_sub_le_of_boundOn_intrinsicSupport (u a) s x.time hx
    (ε / 2) ?_ x.point) (half_lt_self hε)
  intro y hy
  have hh := (ha ⟨y, hy⟩).le
  change dist (v.value s y) ((u a).value s y) ≤ ε / 2 at hh
  rw [dist_eq_norm] at hh
  exact hh

/-- Uniform convergence of bounded supported heat flows is retained by their
actual ambient extensions. Bounds may depend on the member of the family;
no common bound or restriction on initial times is required. -/
theorem HeatFlow.tendstoUniformly_boundedAmbientExtension {α : Type*}
    (u : α → F.supportFlow.HeatFlow) (v : F.supportFlow.HeatFlow) (l : Filter α)
    (C : α → ℝ≥0) (D : ℝ≥0) (hu : ∀ a t x, ‖(u a).value t x‖ ≤ C a)
    (hv : ∀ t x, ‖v.value t x‖ ≤ D)
    (h : TendstoUniformly (fun a (x : F.supportFlow.SpaceTime) => (u a).value x.time x.point)
      (fun x : F.supportFlow.SpaceTime => v.value x.time x.point) l) :
    TendstoUniformly
      (fun a (x : F.SpaceTime) => ((u a).boundedAmbientExtension (C a) (hu a)).value
        x.time x.point)
      (fun x : F.SpaceTime => (v.boundedAmbientExtension D hv).value x.time x.point) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε / 2) (half_pos hε)] with a ha
  intro x
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (v.boundedAmbientExtension_norm_sub_le (u a) D (C a) hv (hu a)
    ⟨ε / 2, (half_pos hε).le⟩ ?_ x.time x.point) (half_lt_self hε)
  intro t y
  have hh := (ha ⟨t, y⟩).le
  rw [dist_eq_norm] at hh
  exact hh

end Bamler.MetricFlow
