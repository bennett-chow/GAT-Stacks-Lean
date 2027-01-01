/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportForwardHeat
import RicciFlow.Bamler.MetricFlow.HeatTopology

/-!
# Extending bounded heat flows from intrinsic support

When every time has a strictly earlier time, a uniformly bounded forward heat
flow on intrinsic support extends uniquely to the original flow with the same
bound. The construction uses the actual ambient transition kernels and is
independent of the earlier time used to evaluate them.
-/

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

private noncomputable def extendedSupportHeatSlice (v : F.supportFlow.HeatFlow) (s : I) :
    F.Slice s → ℝ :=
  Function.extend (Subtype.val : F.supportFlow.Slice s → F.Slice s) (v.value s) (fun _ => 0)

private theorem extendedSupportHeatSlice_coe (v : F.supportFlow.HeatFlow) (s : I)
    (x : F.supportFlow.Slice s) : extendedSupportHeatSlice v s x.val = v.value s x :=
  Subtype.val_injective.extend_apply _ _ _

private theorem extendedSupportHeatSlice_bound (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (s : I) (x : F.Slice s) :
    ‖extendedSupportHeatSlice v s x‖ ≤ C := by
  classical
  by_cases hx : x ∈ F.sliceSupport s
  · exact (congrArg norm (extendedSupportHeatSlice_coe v s ⟨x, hx⟩)).le.trans (hb s ⟨x, hx⟩)
  · have hn : ¬ ∃ y : F.supportFlow.Slice s, y.val = x := by
      rintro ⟨y, rfl⟩
      exact hx y.property
    calc
      ‖extendedSupportHeatSlice v s x‖ = ‖(0 : ℝ)‖ := congrArg norm
        (Function.extend_apply' (f := (Subtype.val : F.supportFlow.Slice s → F.Slice s))
          (v.value s) (fun _ => 0) x hn)
      _ ≤ C := (norm_zero : ‖(0 : ℝ)‖ = 0).le.trans C.property

private theorem extendedSupportHeatSlice_measurable
    (hI : ∀ t : I, ∃ s : I, s < t) (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (s : I) :
    Measurable (extendedSupportHeatSlice v s) := by
  obtain ⟨r, hrs⟩ := hI s
  have hv := v.continuous_value_of_bounded_past F.supportFlow r s hrs C (hb r)
  exact (F.supportFlow_measurableEmbedding s).measurable_extend hv.measurable measurable_const

private theorem integral_extendedSupportHeatSlice_onSupport (v : F.supportFlow.HeatFlow)
    (s t : I) (hst : s ≤ t) (x : F.supportFlow.Slice t) :
    (∫ y, extendedSupportHeatSlice v s y ∂F.kernel s t hst x.val) = v.value t x := by
  refine ((congrArg (fun η : Measure (F.Slice s) =>
    ∫ y, extendedSupportHeatSlice v s y ∂η)
    (F.supportFlow_map_kernel s t hst x)).symm.trans ?_).trans (v.reproduction s t hst x).symm
  refine ((F.supportFlow_measurableEmbedding s).integral_map
    (extendedSupportHeatSlice v s)).trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall (extendedSupportHeatSlice_coe v s)

private theorem integral_extendedSupportHeatSlice_of_le
    (hI : ∀ t : I, ∃ s : I, s < t) (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (r s t : I) (hrs : r ≤ s) (hst : s < t)
    (x : F.Slice t) :
    (∫ y, extendedSupportHeatSlice v r y ∂F.kernel r t (hrs.trans hst.le) x) =
      ∫ y, extendedSupportHeatSlice v s y ∂F.kernel s t hst.le x := by
  have hi : Integrable (extendedSupportHeatSlice v r)
      (F.kernel r t (hrs.trans hst.le) x) :=
    Integrable.of_bound
      (extendedSupportHeatSlice_measurable hI v C hb r).aestronglyMeasurable C
      (Eventually.of_forall (extendedSupportHeatSlice_bound v C hb r))
  rw [← F.kernel_comp r s t hrs hst.le] at hi ⊢
  rw [Kernel.integral_comp hi]
  apply integral_congr_ae
  filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hst x)] with y hy
  exact (integral_extendedSupportHeatSlice_onSupport v r s hrs ⟨y, hy⟩).trans
    (extendedSupportHeatSlice_coe v s ⟨y, hy⟩).symm

private theorem integral_extendedSupportHeatSlice_independent
    (hI : ∀ t : I, ∃ s : I, s < t) (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (r s t : I) (hrt : r < t) (hst : s < t)
    (x : F.Slice t) :
    (∫ y, extendedSupportHeatSlice v r y ∂F.kernel r t hrt.le x) =
      ∫ y, extendedSupportHeatSlice v s y ∂F.kernel s t hst.le x :=
  (integral_extendedSupportHeatSlice_of_le hI v C hb (min r s) r t
    (min_le_left _ _) hrt x).symm.trans
      (integral_extendedSupportHeatSlice_of_le hI v C hb (min r s) s t
        (min_le_right _ _) hst x)

private noncomputable def extendedSupportHeatValue
    (hI : ∀ t : I, ∃ s : I, s < t) (v : F.supportFlow.HeatFlow)
    (t : I) (x : F.Slice t) : ℝ :=
  ∫ y, extendedSupportHeatSlice v (hI t).choose y
    ∂F.kernel (hI t).choose t (hI t).choose_spec.le x

private theorem extendedSupportHeatValue_onSupport
    (hI : ∀ t : I, ∃ s : I, s < t) (v : F.supportFlow.HeatFlow)
    (t : I) (x : F.supportFlow.Slice t) :
    extendedSupportHeatValue hI v t x.val = v.value t x :=
  integral_extendedSupportHeatSlice_onSupport v (hI t).choose t (hI t).choose_spec.le x

private theorem extendedSupportHeatValue_bound
    (hI : ∀ t : I, ∃ s : I, s < t) (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (t : I) (x : F.Slice t) :
    ‖extendedSupportHeatValue hI v t x‖ ≤ C := by
  simpa [extendedSupportHeatValue] using
    (norm_integral_le_of_norm_le_const
      (μ := F.kernel (hI t).choose t (hI t).choose_spec.le x)
      (Eventually.of_forall (extendedSupportHeatSlice_bound v C hb (hI t).choose)))

private theorem extendedSupportHeatValue_measurable
    (hI : ∀ t : I, ∃ s : I, s < t) (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (t : I) :
    Measurable (extendedSupportHeatValue hI v t) := by
  have h := extendedSupportHeatSlice_measurable hI v C hb (hI t).choose
  exact h.stronglyMeasurable.integral_kernel.measurable

private theorem extendedSupportHeatValue_eq_integral
    (hI : ∀ t : I, ∃ s : I, s < t) (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (s t : I) (hst : s < t) (x : F.Slice t) :
    extendedSupportHeatValue hI v t x =
      ∫ y, extendedSupportHeatSlice v s y ∂F.kernel s t hst.le x :=
  integral_extendedSupportHeatSlice_independent hI v C hb (hI t).choose s t
    (hI t).choose_spec hst x

/-- A bounded heat flow on intrinsic support extends to the actual ambient
flow whenever every time has a strictly earlier time. -/
noncomputable def HeatFlow.fromIntrinsicSupportOfBounded (v : F.supportFlow.HeatFlow)
    (hI : ∀ t : I, ∃ s : I, s < t) (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    F.HeatFlow where
  value := extendedSupportHeatValue hI v
  integrable s t hst x := Integrable.of_bound
    (extendedSupportHeatValue_measurable hI v C hb s).aestronglyMeasurable C
    (Eventually.of_forall (extendedSupportHeatValue_bound hI v C hb s))
  reproduction s t hst x := by
    rcases lt_or_eq_of_le hst with hlt | rfl
    · refine (extendedSupportHeatValue_eq_integral hI v C hb s t hlt x).trans ?_
      apply integral_congr_ae
      filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hlt x)] with y hy
      exact (extendedSupportHeatSlice_coe v s ⟨y, hy⟩).trans
        (extendedSupportHeatValue_onSupport hI v s ⟨y, hy⟩).symm
    · rw [F.kernel_refl, Kernel.id_apply]
      simp

/-- The extension has the original value at each actual intrinsic-support point. -/
theorem HeatFlow.fromIntrinsicSupportOfBounded_value_onSupport (v : F.supportFlow.HeatFlow)
    (hI : ∀ t : I, ∃ s : I, s < t) (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C)
    (t : I) (x : F.supportFlow.Slice t) :
    (v.fromIntrinsicSupportOfBounded hI C hb).value t x.val = v.value t x :=
  extendedSupportHeatValue_onSupport hI v t x

/-- Any strictly earlier time gives the same ambient value through the original
transition kernel. The support function is extended by zero only for integration. -/
theorem HeatFlow.fromIntrinsicSupportOfBounded_value_eq_integral (v : F.supportFlow.HeatFlow)
    (hI : ∀ t : I, ∃ s : I, s < t) (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C)
    (s t : I) (hst : s < t) (x : F.Slice t) :
    (v.fromIntrinsicSupportOfBounded hI C hb).value t x =
      ∫ y, Function.extend (Subtype.val : F.supportFlow.Slice s → F.Slice s)
        (v.value s) (fun _ => 0) y ∂F.kernel s t hst.le x :=
  extendedSupportHeatValue_eq_integral hI v C hb s t hst x

/-- The actual extension keeps the same uniform bound. -/
theorem HeatFlow.fromIntrinsicSupportOfBounded_bound (v : F.supportFlow.HeatFlow)
    (hI : ∀ t : I, ∃ s : I, s < t) (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C)
    (t : I) (x : F.Slice t) :
    ‖(v.fromIntrinsicSupportOfBounded hI C hb).value t x‖ ≤ C :=
  extendedSupportHeatValue_bound hI v C hb t x

/-- Restricting the constructed ambient heat flow recovers the original
bundled heat flow on intrinsic support. -/
theorem HeatFlow.toIntrinsicSupport_fromIntrinsicSupportOfBounded
    (v : F.supportFlow.HeatFlow) (hI : ∀ t : I, ∃ s : I, s < t)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    (v.fromIntrinsicSupportOfBounded hI C hb).toIntrinsicSupport = v := by
  apply HeatFlow.ext
  intro t
  funext x
  exact v.fromIntrinsicSupportOfBounded_value_onSupport hI C hb t x

/-- Restricting and then extending an already bounded ambient heat flow
recovers that exact bundled flow. -/
theorem HeatFlow.fromIntrinsicSupportOfBounded_toIntrinsicSupport (v : F.HeatFlow)
    (hI : ∀ t : I, ∃ s : I, s < t) (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    v.toIntrinsicSupport.fromIntrinsicSupportOfBounded hI C
      (fun t x => hb t x.val) = v := by
  apply HeatFlow.toIntrinsicSupport_injective hI
  exact v.toIntrinsicSupport.toIntrinsicSupport_fromIntrinsicSupportOfBounded hI C
    (fun t x => hb t x.val)

/-- There is a unique actual ambient heat-flow extension, with the same bound.
No interval, concentration, nonempty-slice or full-support assumption is imposed. -/
theorem HeatFlow.existsUnique_ambientExtension_of_bounded
    (v : F.supportFlow.HeatFlow) (hI : ∀ t : I, ∃ s : I, s < t)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    ∃! u : F.HeatFlow, u.toIntrinsicSupport = v ∧ ∀ t x, ‖u.value t x‖ ≤ C := by
  refine ⟨v.fromIntrinsicSupportOfBounded hI C hb,
    ⟨v.toIntrinsicSupport_fromIntrinsicSupportOfBounded hI C hb,
      v.fromIntrinsicSupportOfBounded_bound hI C hb⟩, ?_⟩
  intro u hu
  apply HeatFlow.toIntrinsicSupport_injective hI
  exact hu.1.trans (v.toIntrinsicSupport_fromIntrinsicSupportOfBounded hI C hb).symm

end Bamler.MetricFlow
