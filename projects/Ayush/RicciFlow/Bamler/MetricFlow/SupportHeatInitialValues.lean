/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportHeatInitialUniqueness

/-!
# Prescribed initial values outside intrinsic support

The strict-past kernels ignore the complement of intrinsic support. An actual
forward heat flow can therefore have its least-time values replaced by any
function that agrees on support, without a global measurability or boundedness
assumption on the replacement. This constructs the initial freedom described
by the exact support-restriction uniqueness criterion.
-/

open MeasureTheory Set Filter
open scoped NNReal
universe u
noncomputable section

namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}

private theorem initialUpdate_ae (v : F.HeatFlow) (t₀ : I) (g : F.Slice t₀ → ℝ)
    (hg : ∀ x ∈ F.sliceSupport t₀, g x = v.value t₀ x)
    (s t : I) (hst : s < t) (x : F.Slice t) :
    Function.update v.value t₀ g s =ᵐ[F.kernel s t hst.le x] v.value s := by
  classical
  by_cases hs : s = t₀
  · subst s
    filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl t₀ t hst x)] with y hy
    simpa only [Function.update_self] using hg y hy
  · simp only [Function.update_of_ne hs, Filter.EventuallyEq.rfl]

/-- Replace an actual heat flow's values at its least time by any function
agreeing on intrinsic support. No global regularity or bound on the replacement
is needed: strict future rows ignore the changed points. -/
noncomputable def HeatFlow.withInitialValues (v : F.HeatFlow) (t₀ : I)
    (hmin : ∀ s : I, t₀ ≤ s) (g : F.Slice t₀ → ℝ)
    (hg : ∀ x ∈ F.sliceSupport t₀, g x = v.value t₀ x) : F.HeatFlow where
  value := Function.update v.value t₀ g
  integrable s t hst x := by
    rcases lt_or_eq_of_le hst with hlt | rfl
    · exact (v.integrable s t hst x).congr (initialUpdate_ae v t₀ g hg s t hlt x).symm
    · rw [F.kernel_refl, ProbabilityTheory.Kernel.id_apply]
      exact integrable_dirac (by simp)
  reproduction s t hst x := by
    classical
    rcases lt_or_eq_of_le hst with hlt | rfl
    · have ht : t ≠ t₀ := by
        rintro rfl
        exact (not_lt_of_ge (hmin s)) hlt
      rw [Function.update_of_ne ht, v.reproduction s t hst x]
      exact integral_congr_ae (initialUpdate_ae v t₀ g hg s t hlt x).symm
    · rw [F.kernel_refl, ProbabilityTheory.Kernel.id_apply]
      simp

/-- The prescribed function is realized exactly at the initial time. -/
@[simp] theorem HeatFlow.withInitialValues_initial (v : F.HeatFlow) (t₀ : I)
    (hmin : ∀ s : I, t₀ ≤ s) (g : F.Slice t₀ → ℝ)
    (hg : ∀ x ∈ F.sliceSupport t₀, g x = v.value t₀ x) :
    (v.withInitialValues t₀ hmin g hg).value t₀ = g := by
  classical
  exact Function.update_self t₀ g v.value

/-- Every other slice keeps the original values. -/
theorem HeatFlow.withInitialValues_value_of_ne (v : F.HeatFlow) (t₀ : I)
    (hmin : ∀ s : I, t₀ ≤ s) (g : F.Slice t₀ → ℝ)
    (hg : ∀ x ∈ F.sliceSupport t₀, g x = v.value t₀ x) (t : I) (ht : t ≠ t₀) :
    (v.withInitialValues t₀ hmin g hg).value t = v.value t := by
  classical
  exact Function.update_of_ne ht g v.value

/-- Initial replacement changes no value on intrinsic support at any time. -/
theorem HeatFlow.toIntrinsicSupport_withInitialValues (v : F.HeatFlow) (t₀ : I)
    (hmin : ∀ s : I, t₀ ≤ s) (g : F.Slice t₀ → ℝ)
    (hg : ∀ x ∈ F.sliceSupport t₀, g x = v.value t₀ x) :
    (v.withInitialValues t₀ hmin g hg).toIntrinsicSupport = v.toIntrinsicSupport := by
  apply HeatFlow.ext
  intro t
  funext x
  by_cases ht : t = t₀
  · subst t
    exact (congrFun (v.withInitialValues_initial t₀ hmin g hg) x.val).trans (hg x.val x.property)
  · exact congrFun (v.withInitialValues_value_of_ne t₀ hmin g hg t ht) x.val

/-- A bounded supported heat flow has a unique ambient extension with any
compatible prescribed initial function. Only its strictly later values are
required to retain the bound; the prescribed values outside initial support
may be unbounded and need not be globally measurable. -/
theorem HeatFlow.existsUnique_ambientExtension_with_initial_of_bounded
    (v : F.supportFlow.HeatFlow) (t₀ : I) (hmin : ∀ s : I, t₀ ≤ s)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) (g : F.Slice t₀ → ℝ)
    (hg : ∀ x : F.supportFlow.Slice t₀, g x.val = v.value t₀ x) :
    ∃! u : F.HeatFlow, u.toIntrinsicSupport = v ∧ u.value t₀ = g ∧
      ∀ t : I, t₀ < t → ∀ x : F.Slice t, ‖u.value t x‖ ≤ C := by
  let e := v.boundedAmbientExtension C hb
  have hg' : ∀ x ∈ F.sliceSupport t₀, g x = e.value t₀ x := by
    intro x hx
    exact (hg ⟨x, hx⟩).trans
      (v.boundedAmbientExtension_value_onSupport C hb t₀ ⟨x, hx⟩).symm
  let w := e.withInitialValues t₀ hmin g hg'
  have hs : w.toIntrinsicSupport = v :=
    (e.toIntrinsicSupport_withInitialValues t₀ hmin g hg').trans
      (v.toIntrinsicSupport_boundedAmbientExtension C hb)
  have hi : w.value t₀ = g := e.withInitialValues_initial t₀ hmin g hg'
  refine ⟨w, ⟨hs, hi, ?_⟩, ?_⟩
  · intro t ht x
    calc
      ‖w.value t x‖ = ‖e.value t x‖ := congrArg norm
        (congrFun (e.withInitialValues_value_of_ne t₀ hmin g hg' t ht.ne') x)
      _ ≤ C := v.boundedAmbientExtension_bound C hb t x
  · intro u hu
    apply (HeatFlow.eq_iff_toIntrinsicSupport_and_initial _ _).mpr
    refine ⟨hu.1.trans hs.symm, ?_⟩
    intro t ht x hx
    have he : t = t₀ := le_antisymm (ht t₀) (hmin t)
    subst t
    exact (congrFun hu.2.1 x).trans (congrFun hi x).symm

end Bamler.MetricFlow
