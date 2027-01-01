/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlowRestrict
import RicciFlow.Bamler.MetricFlow.SupportBoundedHeatExtension
import RicciFlow.Bamler.MetricFlow.SupportTimeRestriction

/-!
# Intrinsic-support heat flows under time restriction

The existing time-restriction operations commute with support restriction for
forward and conjugate heat flows, and with the bounded ambient extension. The
exact support-preservation criterion remains explicit: discarding a terminal
future can enlarge support, so arbitrary closed cutoffs do not satisfy it.

The time-restriction definitions are the existing upstream operations, not
another heat-flow structure. Both sides of each identity use the same kernels
and the support comparison that fixes the original ambient slice point.
-/

open MeasureTheory Set
open scoped NNReal

universe u

namespace Bamler.MetricFlow
variable {I J : Set ℝ} {F : MetricFlow.{u} I}

/-- Time restriction and intrinsic-support restriction commute on actual forward
heat flows under the exact support-preservation criterion. -/
theorem HeatFlow.toIntrinsicSupport_restrict (u : F.HeatFlow) (hJI : J ⊆ I)
    (h : ∀ s : J, (∃ t : J, s < t ∧ Nonempty ((F.restrict hJI).Slice t)) ∨
      F.sliceSupport ⟨s, hJI s.property⟩ = univ) :
    (F.supportFlowRestrictIsometry hJI h).comapHeatFlow
      (u.restrict F hJI).toIntrinsicSupport =
        u.toIntrinsicSupport.restrict F.supportFlow hJI := by
  apply HeatFlow.ext
  intro t
  funext x
  rfl

/-- Restricting the bounded ambient extension is the bounded extension after
restriction, transported by the actual support-comparison isometry. -/
theorem HeatFlow.fromIntrinsicSupportOfBounded_restrict
    (v : F.supportFlow.HeatFlow) (hI : ∀ t : I, ∃ s : I, s < t)
    (hJI : J ⊆ I) (hJ : ∀ t : J, ∃ s : J, s < t)
    (h : ∀ s : J, (∃ t : J, s < t ∧ Nonempty ((F.restrict hJI).Slice t)) ∨
      F.sliceSupport ⟨s, hJI s.property⟩ = univ)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    let φ := F.supportFlowRestrictIsometry hJI h
    let w := φ.symm.comapHeatFlow (v.restrict F.supportFlow hJI)
    w.fromIntrinsicSupportOfBounded hJ C
      (fun t x => hb ⟨t, hJI t.property⟩ (φ.symm.slice t x)) =
        (v.fromIntrinsicSupportOfBounded hI C hb).restrict F hJI := by
  dsimp only
  apply HeatFlow.toIntrinsicSupport_injective hJ
  refine (HeatFlow.toIntrinsicSupport_fromIntrinsicSupportOfBounded
    (F := F.restrict hJI)
    ((F.supportFlowRestrictIsometry hJI h).symm.comapHeatFlow
      (v.restrict F.supportFlow hJI)) hJ C
    (fun t x => hb ⟨t, hJI t.property⟩
      ((F.supportFlowRestrictIsometry hJI h).symm.slice t x))).trans ?_
  apply HeatFlow.ext
  intro t
  funext x
  exact (v.fromIntrinsicSupportOfBounded_value_onSupport hI C hb
    ⟨t, hJI t.property⟩ ((F.supportFlowRestrictIsometry hJI h).symm.slice t x)).symm

/-- Time restriction and lifting conjugate heat flows to intrinsic support
commute through the actual support-comparison isometry. -/
theorem ConjugateHeatFlow.toIntrinsicSupport_restrict (μ : F.ConjugateHeatFlow)
    (hJI : J ⊆ I)
    (h : ∀ s : J, (∃ t : J, s < t ∧ Nonempty ((F.restrict hJI).Slice t)) ∨
      F.sliceSupport ⟨s, hJI s.property⟩ = univ) :
    (F.supportFlowRestrictIsometry hJI h).mapConjugateHeatFlow
        (μ.toIntrinsicSupport.restrict F.supportFlow hJI) =
      (μ.restrict F hJI).toIntrinsicSupport := by
  apply ConjugateHeatFlow.ext
  intro t
  apply Subtype.ext
  apply ((F.restrict hJI).supportFlow_measurableEmbedding t).map_injective
  refine Eq.trans ?_ ((μ.restrict F hJI).toIntrinsicSupport_map_probability t).symm
  change (((μ.toIntrinsicSupport.probability ⟨t, hJI t.property⟩).toMeasure.map
      ((F.supportFlowRestrictIsometry hJI h).slice t)).map Subtype.val) =
    (μ.probability ⟨t, hJI t.property⟩).toMeasure
  refine (Measure.map_map ((F.restrict hJI).supportFlow_measurableEmbedding t).measurable
    ((F.supportFlowRestrictIsometry hJI h).slice t).continuous.measurable).trans ?_
  exact μ.toIntrinsicSupport_map_probability ⟨t, hJI t.property⟩

end Bamler.MetricFlow
