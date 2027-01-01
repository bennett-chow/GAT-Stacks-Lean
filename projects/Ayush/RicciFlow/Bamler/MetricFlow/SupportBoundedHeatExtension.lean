/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportForwardHeat
import RicciFlow.Bamler.MetricFlow.HeatTopology

/-!
# Extending bounded heat flows from intrinsic support

Every uniformly bounded forward heat flow on intrinsic support extends to the
original flow with the same bound, on arbitrary time sets. The construction uses
the actual ambient transition kernels, and assigns zero only to unsupported
points at a least time. Rowwise integrability is sufficient; global measurability
of the initial function is not assumed. The previous interface for time sets
without a least time is preserved, with a proved compatibility law.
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

private theorem extendedSupportHeatSlice_integrable
    (v : F.supportFlow.HeatFlow) (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C)
    (s t : I) (hst : s ≤ t) (x : F.Slice t) :
    Integrable (extendedSupportHeatSlice v s) (F.kernel s t hst x) := by
  rcases lt_or_eq_of_le hst with hlt | rfl
  · obtain ⟨y⟩ := (F.supportFlow_nonempty_iff t).mpr ⟨x⟩
    have hi : Integrable (extendedSupportHeatSlice v s) (F.kernel s t hst y.val) := by
      rw [← F.supportFlow_map_kernel s t hst y]
      apply (F.supportFlow_measurableEmbedding s).integrable_map_iff.mpr
      exact (v.integrable s t hst y).congr
        (Eventually.of_forall (fun z => (extendedSupportHeatSlice_coe v s z).symm))
    exact Integrable.of_bound
      (hi.aestronglyMeasurable.mono_ac (F.kernel_absolutelyContinuous s t hlt x y.val)) C
      (Eventually.of_forall (extendedSupportHeatSlice_bound v C hb s))
  · rw [F.kernel_refl, Kernel.id_apply]
    exact integrable_dirac (by simp)

private theorem integral_extendedSupportHeatSlice_of_le
    (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (r s t : I) (hrs : r ≤ s) (hst : s < t)
    (x : F.Slice t) :
    (∫ y, extendedSupportHeatSlice v r y ∂F.kernel r t (hrs.trans hst.le) x) =
      ∫ y, extendedSupportHeatSlice v s y ∂F.kernel s t hst.le x := by
  have hi : Integrable (extendedSupportHeatSlice v r)
      (F.kernel r t (hrs.trans hst.le) x) :=
    extendedSupportHeatSlice_integrable v C hb r t (hrs.trans hst.le) x
  rw [← F.kernel_comp r s t hrs hst.le] at hi ⊢
  rw [Kernel.integral_comp hi]
  apply integral_congr_ae
  filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hst x)] with y hy
  exact (integral_extendedSupportHeatSlice_onSupport v r s hrs ⟨y, hy⟩).trans
    (extendedSupportHeatSlice_coe v s ⟨y, hy⟩).symm

private theorem integral_extendedSupportHeatSlice_independent
    (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (r s t : I) (hrt : r < t) (hst : s < t)
    (x : F.Slice t) :
    (∫ y, extendedSupportHeatSlice v r y ∂F.kernel r t hrt.le x) =
      ∫ y, extendedSupportHeatSlice v s y ∂F.kernel s t hst.le x :=
  (integral_extendedSupportHeatSlice_of_le v C hb (min r s) r t
    (min_le_left _ _) hrt x).symm.trans
      (integral_extendedSupportHeatSlice_of_le v C hb (min r s) s t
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
  integral_extendedSupportHeatSlice_independent v C hb (hI t).choose s t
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

private noncomputable def boundedSupportHeatValue (v : F.supportFlow.HeatFlow)
    (t : I) (x : F.Slice t) : ℝ := by
  classical
  exact if h : ∃ s : I, s < t then
    ∫ y, extendedSupportHeatSlice v h.choose y ∂F.kernel h.choose t h.choose_spec.le x
  else extendedSupportHeatSlice v t x

private theorem boundedSupportHeatValue_onSupport (v : F.supportFlow.HeatFlow)
    (t : I) (x : F.supportFlow.Slice t) :
    boundedSupportHeatValue v t x.val = v.value t x := by
  classical
  unfold boundedSupportHeatValue
  split
  · exact integral_extendedSupportHeatSlice_onSupport v _ t _ x
  · exact extendedSupportHeatSlice_coe v t x

private theorem boundedSupportHeatValue_bound (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (t : I) (x : F.Slice t) :
    ‖boundedSupportHeatValue v t x‖ ≤ C := by
  classical
  unfold boundedSupportHeatValue
  split
  · simpa using norm_integral_le_of_norm_le_const
      (μ := F.kernel _ t _ x)
      (Eventually.of_forall (extendedSupportHeatSlice_bound v C hb _))
  · exact extendedSupportHeatSlice_bound v C hb t x

private theorem boundedSupportHeatValue_eq_integral (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (s t : I) (hst : s < t) (x : F.Slice t) :
    boundedSupportHeatValue v t x =
      ∫ y, extendedSupportHeatSlice v s y ∂F.kernel s t hst.le x := by
  classical
  have ht : ∃ r : I, r < t := ⟨s, hst⟩
  simp only [boundedSupportHeatValue, dite_eq_left ht]
  exact integral_extendedSupportHeatSlice_independent v C hb ht.choose s t ht.choose_spec hst x

private theorem boundedSupportHeatValue_integrable (v : F.supportFlow.HeatFlow) (C : ℝ≥0)
    (hb : ∀ t x, ‖v.value t x‖ ≤ C) (s t : I) (hst : s ≤ t) (x : F.Slice t) :
    Integrable (boundedSupportHeatValue v s) (F.kernel s t hst x) := by
  classical
  by_cases hs : ∃ r : I, r < s
  · obtain ⟨r, hrs⟩ := hs
    have hc : Continuous (boundedSupportHeatValue v s) := by
      have he := funext (boundedSupportHeatValue_eq_integral v C hb r s hrs)
      rw [he]
      exact F.continuous_heat_of_bounded_integrable r s hrs (extendedSupportHeatSlice v r)
        (extendedSupportHeatSlice_integrable v C hb r s hrs.le) C
        (extendedSupportHeatSlice_bound v C hb r)
    exact Integrable.of_bound hc.measurable.aestronglyMeasurable C
      (Eventually.of_forall (boundedSupportHeatValue_bound v C hb s))
  · have he : boundedSupportHeatValue v s = extendedSupportHeatSlice v s := by
      funext y
      simp only [boundedSupportHeatValue, dite_eq_right hs]
    rw [he]
    exact extendedSupportHeatSlice_integrable v C hb s t hst x

/-- Every bounded heat flow on intrinsic support has an actual bounded ambient
extension on an arbitrary time set. At a least time the function is extended by
zero off intrinsic support; at all later times it uses the original kernels. -/
noncomputable def HeatFlow.boundedAmbientExtension (v : F.supportFlow.HeatFlow)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) : F.HeatFlow where
  value := boundedSupportHeatValue v
  integrable := boundedSupportHeatValue_integrable v C hb
  reproduction s t hst x := by
    rcases lt_or_eq_of_le hst with hlt | rfl
    · refine (boundedSupportHeatValue_eq_integral v C hb s t hlt x).trans ?_
      apply integral_congr_ae
      filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hlt x)] with y hy
      exact (extendedSupportHeatSlice_coe v s ⟨y, hy⟩).trans
        (boundedSupportHeatValue_onSupport v s ⟨y, hy⟩).symm
    · rw [F.kernel_refl, Kernel.id_apply]
      simp

/-- The arbitrary-time extension retains the given value at every support point. -/
theorem HeatFlow.boundedAmbientExtension_value_onSupport (v : F.supportFlow.HeatFlow)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) (t : I) (x : F.supportFlow.Slice t) :
    (v.boundedAmbientExtension C hb).value t x.val = v.value t x :=
  boundedSupportHeatValue_onSupport v t x

/-- Every strictly earlier time evaluates the same extension through the actual
ambient transition kernel, even when the chosen earlier time is the first time. -/
theorem HeatFlow.boundedAmbientExtension_value_eq_integral (v : F.supportFlow.HeatFlow)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) (s t : I) (hst : s < t) (x : F.Slice t) :
    (v.boundedAmbientExtension C hb).value t x =
      ∫ y, Function.extend (Subtype.val : F.supportFlow.Slice s → F.Slice s)
        (v.value s) (fun _ => 0) y ∂F.kernel s t hst.le x :=
  boundedSupportHeatValue_eq_integral v C hb s t hst x

/-- The arbitrary-time extension has the same uniform norm bound. -/
theorem HeatFlow.boundedAmbientExtension_bound (v : F.supportFlow.HeatFlow)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) (t : I) (x : F.Slice t) :
    ‖(v.boundedAmbientExtension C hb).value t x‖ ≤ C :=
  boundedSupportHeatValue_bound v C hb t x

/-- The initial values outside intrinsic support are fixed to zero by this
construction; other ambient extensions may have different such initial values. -/
theorem HeatFlow.boundedAmbientExtension_initial_value (v : F.supportFlow.HeatFlow)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) (t : I) (ht : ∀ s : I, t ≤ s)
    (x : F.Slice t) (hx : x ∉ F.sliceSupport t) :
    (v.boundedAmbientExtension C hb).value t x = 0 := by
  classical
  have hn : ¬ ∃ s : I, s < t := by
    rintro ⟨s, hs⟩
    exact (not_lt_of_ge (ht s)) hs
  change boundedSupportHeatValue v t x = 0
  simp only [boundedSupportHeatValue, dite_eq_right hn]
  apply Function.extend_apply'
  rintro ⟨y, rfl⟩
  exact hx y.property

/-- Restricting the actual arbitrary-time extension recovers the input heat flow. -/
theorem HeatFlow.toIntrinsicSupport_boundedAmbientExtension (v : F.supportFlow.HeatFlow)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    (v.boundedAmbientExtension C hb).toIntrinsicSupport = v := by
  apply HeatFlow.ext
  intro t
  funext x
  exact v.boundedAmbientExtension_value_onSupport C hb t x

/-- Bounded extension exists on every time set, including one with a first time.
No global measurability, moment or nonempty-slice assumption is added. -/
theorem HeatFlow.exists_ambientExtension_of_bounded (v : F.supportFlow.HeatFlow)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    ∃ u : F.HeatFlow, u.toIntrinsicSupport = v ∧ ∀ t x, ‖u.value t x‖ ≤ C :=
  ⟨v.boundedAmbientExtension C hb, v.toIntrinsicSupport_boundedAmbientExtension C hb,
    v.boundedAmbientExtension_bound C hb⟩

/-- On a time set without a first time, the general construction agrees with the
previous bounded extension as an actual bundled heat flow. -/
theorem HeatFlow.boundedAmbientExtension_eq_fromIntrinsicSupportOfBounded
    (v : F.supportFlow.HeatFlow) (hI : ∀ t : I, ∃ s : I, s < t)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    v.boundedAmbientExtension C hb = v.fromIntrinsicSupportOfBounded hI C hb := by
  apply HeatFlow.toIntrinsicSupport_injective hI
  exact (v.toIntrinsicSupport_boundedAmbientExtension C hb).trans
    (v.toIntrinsicSupport_fromIntrinsicSupportOfBounded hI C hb).symm

end Bamler.MetricFlow
