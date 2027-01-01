/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportHeatInitialUniqueness
import RicciFlow.Bamler.MetricFlow.SupportHeatTimeRestriction

/-!
# Time restriction of the arbitrary-time bounded extension

Even when time restriction preserves intrinsic support, it can introduce a new
first time. The bounded extension after restriction sets discarded initial
values to zero, which may differ from the original extension at that time.
The exact compatibility criterion checks these initial values. A structural
sufficient condition preserves the original first time or has full support at
the new first time.
-/

open Set
open scoped NNReal
universe u

namespace Bamler.MetricFlow
variable {I J : Set ℝ} {F : MetricFlow.{u} I}

/-- Bounded extension commutes with support-preserving time restriction exactly
when the original extension vanishes at the new discarded initial points. -/
theorem HeatFlow.boundedAmbientExtension_restrict_iff
    (v : F.supportFlow.HeatFlow) (hJI : J ⊆ I)
    (h : ∀ s : J, (∃ t : J, s < t ∧ Nonempty ((F.restrict hJI).Slice t)) ∨
      F.sliceSupport ⟨s, hJI s.property⟩ = univ)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    let φ := F.supportFlowRestrictIsometry hJI h
    let w := φ.symm.comapHeatFlow (v.restrict F.supportFlow hJI)
    w.boundedAmbientExtension C (fun t x => hb ⟨t, hJI t.property⟩ (φ.symm.slice t x)) =
      (v.boundedAmbientExtension C hb).restrict F hJI ↔
        ∀ t : J, (∀ s : J, t ≤ s) → ∀ x : (F.restrict hJI).Slice t,
          x ∉ (F.restrict hJI).sliceSupport t →
            (v.boundedAmbientExtension C hb).value ⟨t, hJI t.property⟩ x = 0 := by
  dsimp only
  let φ := F.supportFlowRestrictIsometry hJI h
  let w := φ.symm.comapHeatFlow (v.restrict F.supportFlow hJI)
  let hw : ∀ t x, ‖w.value t x‖ ≤ C :=
    fun t x => hb ⟨t, hJI t.property⟩ (φ.symm.slice t x)
  have hs : (w.boundedAmbientExtension C hw).toIntrinsicSupport =
      ((v.boundedAmbientExtension C hb).restrict F hJI).toIntrinsicSupport := by
    refine (w.toIntrinsicSupport_boundedAmbientExtension C hw).trans ?_
    apply HeatFlow.ext
    intro t
    funext x
    exact (v.boundedAmbientExtension_value_onSupport C hb ⟨t, hJI t.property⟩
      (φ.symm.slice t x)).symm
  constructor
  · intro he t ht x hx
    have hi := w.boundedAmbientExtension_initial_value C hw t ht x hx
    rw [he] at hi
    exact hi
  · intro hi
    apply (HeatFlow.eq_iff_toIntrinsicSupport_and_initial _ _).mpr
    refine ⟨hs, ?_⟩
    intro t ht x hx
    exact (w.boundedAmbientExtension_initial_value C hw t ht x hx).trans (hi t ht x hx).symm

/-- Compatibility holds if a newly least time is already least in the original
time set, or if the restricted slice has full intrinsic support there. -/
theorem HeatFlow.boundedAmbientExtension_restrict
    (v : F.supportFlow.HeatFlow) (hJI : J ⊆ I)
    (h : ∀ s : J, (∃ t : J, s < t ∧ Nonempty ((F.restrict hJI).Slice t)) ∨
      F.sliceSupport ⟨s, hJI s.property⟩ = univ)
    (hfirst : ∀ t : J, (∀ s : J, t ≤ s) →
      (∀ s : I, (⟨t, hJI t.property⟩ : I) ≤ s) ∨
        (F.restrict hJI).sliceSupport t = univ)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    let φ := F.supportFlowRestrictIsometry hJI h
    let w := φ.symm.comapHeatFlow (v.restrict F.supportFlow hJI)
    w.boundedAmbientExtension C (fun t x => hb ⟨t, hJI t.property⟩ (φ.symm.slice t x)) =
      (v.boundedAmbientExtension C hb).restrict F hJI := by
  apply (v.boundedAmbientExtension_restrict_iff hJI h C hb).mpr
  intro t ht x hx
  rcases hfirst t ht with hi | hf
  · apply v.boundedAmbientExtension_initial_value C hb ⟨t, hJI t.property⟩ hi x
    intro hs
    exact hx (F.sliceSupport_subset_restrict hJI t hs)
  · exact (hx (hf.symm ▸ mem_univ x)).elim

end Bamler.MetricFlow
