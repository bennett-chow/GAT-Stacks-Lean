/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportHeatInitialUniqueness
import RicciFlow.Bamler.MetricFlow.SupportConjugateEquivalence

/-!
# Intrinsic-support heat transport under flow isometries

The original slice maps commute with restricting forward heat flows and lifting
conjugate heat flows to support. They also commute with the bounded ambient
extension, including its zero convention outside support at an initial time.
No absence of a first time or full-support hypothesis is needed.
-/

open MeasureTheory Set
open scoped NNReal
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ} {F G : MetricFlow.{u} I}

/-- Restricting a pulled-back forward heat flow agrees with pulling back its
support restriction along the original isometry's support restriction. -/
theorem HeatFlow.toIntrinsicSupport_comap (φ : FlowIsometry F G) (v : G.HeatFlow) :
    (φ.comapHeatFlow v).toIntrinsicSupport =
      φ.supportFlow.comapHeatFlow v.toIntrinsicSupport := by
  apply HeatFlow.ext
  intro t
  funext x
  rfl

/-- Bounded ambient extension is natural under the actual flow isometry,
including initial times with proper support. -/
theorem HeatFlow.boundedAmbientExtension_comap (φ : FlowIsometry F G)
    (v : G.supportFlow.HeatFlow) (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    (φ.supportFlow.comapHeatFlow v).boundedAmbientExtension C
      (fun t x => hb t (φ.supportFlow.slice t x)) =
        φ.comapHeatFlow (v.boundedAmbientExtension C hb) := by
  apply (HeatFlow.eq_iff_toIntrinsicSupport_and_initial _ _).mpr
  constructor
  · refine ((φ.supportFlow.comapHeatFlow v).toIntrinsicSupport_boundedAmbientExtension C
      (fun t x => hb t (φ.supportFlow.slice t x))).trans ?_
    rw [HeatFlow.toIntrinsicSupport_comap, v.toIntrinsicSupport_boundedAmbientExtension]
  · intro t ht x hx
    exact ((φ.supportFlow.comapHeatFlow v).boundedAmbientExtension_initial_value C
      (fun t x => hb t (φ.supportFlow.slice t x)) t ht x hx).trans
        (v.boundedAmbientExtension_initial_value C hb t ht (φ.slice t x)
          (fun h => hx ((φ.mem_sliceSupport_iff t x).mp h))).symm

/-- Lifting a pushed-forward conjugate heat flow to support agrees with pushing
its actual support lift along the restricted slice maps. -/
theorem ConjugateHeatFlow.toIntrinsicSupport_map (φ : FlowIsometry F G)
    (μ : F.ConjugateHeatFlow) :
    (φ.mapConjugateHeatFlow μ).toIntrinsicSupport =
      φ.supportFlow.mapConjugateHeatFlow μ.toIntrinsicSupport := by
  apply ConjugateHeatFlow.ext
  intro t
  apply Subtype.ext
  apply (G.supportFlow_measurableEmbedding t).map_injective
  refine ((φ.mapConjugateHeatFlow μ).toIntrinsicSupport_map_probability t).trans ?_
  refine (φ.mapConjugateHeatFlow_probability μ t).trans ?_
  change (μ.probability t).toMeasure.map (φ.slice t) =
    ((μ.toIntrinsicSupport.probability t).toMeasure.map (φ.supportFlow.slice t)).map
      (Subtype.val : G.supportFlow.Slice t → G.Slice t)
  refine Eq.trans ?_ (Measure.map_map (G.supportFlow_measurableEmbedding t).measurable
    (φ.supportFlow.measurable_slice t)).symm
  change (μ.probability t).toMeasure.map (φ.slice t) =
    (μ.toIntrinsicSupport.probability t).toMeasure.map (φ.slice t ∘ Subtype.val)
  exact (congrArg (fun ν : Measure (F.Slice t) => ν.map (φ.slice t))
    (μ.toIntrinsicSupport_map_probability t)).symm.trans
      (Measure.map_map (φ.measurable_slice t) (F.supportFlow_measurableEmbedding t).measurable)

end Bamler.MetricFlow
