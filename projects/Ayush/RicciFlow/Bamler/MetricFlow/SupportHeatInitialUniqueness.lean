/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportBoundedHeatExtension

/-!
# The exact initial-time boundary for support heat-flow uniqueness

Restriction determines an ambient forward heat flow exactly when intrinsic
support is full at every least time. At any other time an earlier kernel row
already determines the value. An unsupported initial point gives an actual
bounded counterexample, using the existing initial-value heat-flow constructor.
-/

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}

private def zeroHeatFlow (F : MetricFlow.{u} I) : F.HeatFlow where
  value _ _ := 0
  integrable _ _ _ _ := integrable_zero _ _ _
  reproduction _ _ _ _ := by simp

private theorem support_full_at_least_of_injective
    (hi : Function.Injective (HeatFlow.toIntrinsicSupport (F := F)))
    (t : I) (ht : ∀ s : I, t ≤ s) : F.sliceSupport t = univ := by
  classical
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  let f : F.Slice t → ℝ := fun y => if y = x then 1 else 0
  have hf : Measurable f :=
    measurable_const.piecewise (measurableSet_singleton x) measurable_const
  have hb (y : F.Slice t) : ‖f y‖ ≤ 1 := by
    by_cases hy : y = x <;> simp [f, hy]
  let u := F.heatFlowOfInitial t ht f hf 1 hb
  have hz : u.toIntrinsicSupport = (zeroHeatFlow F).toIntrinsicSupport := by
    apply HeatFlow.ext
    intro s
    funext y
    change u.value s y.val = 0
    rcases lt_or_eq_of_le (ht s) with hts | rfl
    · change (∫ z, f z ∂F.kernel t s (ht s) y.val) = 0
      apply integral_eq_zero_of_ae
      filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl t s hts y.val)] with z hz
      have hzx : z ≠ x := by
        rintro rfl
        exact hx hz
      simp only [f, ite_eq_right hzx, Pi.zero_apply]
    · have hxy : y.val ≠ x := by
        intro h
        exact hx (h ▸ y.property)
      have he := congrFun (F.heatFlowOfInitial_initial t ht f hf 1 hb) y.val
      exact he.trans (ite_eq_right hxy)
  have he := congrArg (fun w : F.HeatFlow => w.value t x) (hi hz)
  have hu := congrFun (F.heatFlowOfInitial_initial t ht f hf 1 hb) x
  change u.value t x = 0 at he
  have h1 : u.value t x = 1 := hu.trans (ite_eq_left rfl)
  linarith

/-- Restriction of all forward heat flows to intrinsic support is injective
exactly when support is full at each least time. No interval or boundedness
hypothesis is imposed; a proper initial support gives a bounded counterexample. -/
theorem HeatFlow.toIntrinsicSupport_injective_iff :
    Function.Injective (HeatFlow.toIntrinsicSupport (F := F)) ↔
      ∀ t : I, (∀ s : I, t ≤ s) → F.sliceSupport t = univ := by
  constructor
  · exact support_full_at_least_of_injective
  · intro h u v huv
    apply HeatFlow.ext
    intro t
    by_cases ht : ∃ s : I, s < t
    · obtain ⟨s, hst⟩ := ht
      apply u.value_eq_of_eqOn_intrinsicSupport v s t hst
      intro x hx
      exact congrArg (fun w : F.supportFlow.HeatFlow => w.value s ⟨x, hx⟩) huv
    · have hs := h t (fun s => le_of_not_gt (fun hst => ht ⟨s, hst⟩))
      funext x
      exact congrArg (fun w : F.supportFlow.HeatFlow =>
        w.value t ⟨x, hs.symm ▸ mem_univ x⟩) huv

/-- If intrinsic support is full at each least time, every bounded supported
heat flow has a unique ambient extension with the same bound, even when the
time set has a first time. -/
theorem HeatFlow.existsUnique_ambientExtension_of_bounded_of_fullSupportAtLeast
    (v : F.supportFlow.HeatFlow)
    (h : ∀ t : I, (∀ s : I, t ≤ s) → F.sliceSupport t = univ)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    ∃! u : F.HeatFlow, u.toIntrinsicSupport = v ∧ ∀ t x, ‖u.value t x‖ ≤ C := by
  refine ⟨v.boundedAmbientExtension C hb,
    ⟨v.toIntrinsicSupport_boundedAmbientExtension C hb,
      v.boundedAmbientExtension_bound C hb⟩, ?_⟩
  intro u hu
  apply HeatFlow.toIntrinsicSupport_injective_iff.mpr h
  exact hu.1.trans (v.toIntrinsicSupport_boundedAmbientExtension C hb).symm

/-- An ambient heat flow is determined by its support restriction and its values
at discarded points of the initial slice. The reproduction law determines all
strictly later ambient values, without a boundedness hypothesis. -/
theorem HeatFlow.eq_iff_toIntrinsicSupport_and_initial (u v : F.HeatFlow) :
    u = v ↔ u.toIntrinsicSupport = v.toIntrinsicSupport ∧
      ∀ t : I, (∀ s : I, t ≤ s) → ∀ x : F.Slice t, x ∉ F.sliceSupport t →
        u.value t x = v.value t x := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ _ _ => rfl⟩
  · rintro ⟨hs, hi⟩
    apply HeatFlow.ext
    intro t
    funext x
    by_cases ht : ∃ s : I, s < t
    · obtain ⟨s, hst⟩ := ht
      apply congrFun (u.value_eq_of_eqOn_intrinsicSupport v s t hst ?_) x
      intro y hy
      exact congrArg (fun w : F.supportFlow.HeatFlow => w.value s ⟨y, hy⟩) hs
    · by_cases hx : x ∈ F.sliceSupport t
      · exact congrArg (fun w : F.supportFlow.HeatFlow => w.value t ⟨x, hx⟩) hs
      · exact hi t (fun s => le_of_not_gt (fun hst => ht ⟨s, hst⟩)) x hx

end Bamler.MetricFlow
