/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAdapter
import RicciFlow.Bamler.MetricFlow.Lemma923ChartAssemblyExamples
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationSmoothExamples

/-!
# Non-vacuity of the adapter from the chart `φ_∞` of Lemma 9.23 to an atlas member

Examples for `ConvergenceChartAdapter` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, Theorem 9.21 in the atlas form, for the objects of the proof of
Lemma 9.23), on the `0`-dimensional realization `pointRealization` of
`Lemma923MapRealizationExamples`, which is smooth (`pointRealization_isSmooth`), its limit maps
(`pointRealization_exists_limitMap`) and their extensions (`LimitMap.exists_kernelExtension`),
with `HeatField` and `ConjugateField` discharged (`pointRealization_heatField`,
`pointRealization_conjugateField`).

- `pointRealization_embedding_metricTendsto`: the embedding field and Theorem 9.21(a), metric
  line, hold for `φ_∞`, the stage charts and the stage maps, with every hypothesis discharged.
- `pointRealization_exists_convergenceChart`: the atlas member exists as soon as the hereditary
  Theorem 9.21(f) holds; (c) is discharged by Air's CP-c4.

In dimension `0` all derivative norms vanish, so these examples show that the hypotheses of the
adapter are jointly satisfiable; they do not exercise the metric estimate. The hypothesis (f) of
the assembly (the lead's L6c (f)) is not discharged here, so the second example is conditional
on it.
-/

open Set Filter Topology
open DifferentialGeometry RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-- **The embedding field and Theorem 9.21(a), metric line, for `pointRealization`**: there are
limit maps and an extension of them, with `HeatField` and `ConjugateField` proved, for which the
stage maps `stageMap` are eventually injective local diffeomorphisms whose chart times contain
those of `φ_∞`, and the stage metrics pulled back along them converge to the chart metric of
`φ_∞` in the sense of `MetricTendsto`, along `idx ∘ d`. Non-vacuity (P) of scout S-L9's A0
suppliers, every hypothesis discharged. -/
theorem pointRealization_embedding_metricTendsto :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∃ hheat : X.HeatField, ∃ hconj : X.ConjugateField,
        (∀ᶠ k in atTop, (X.toRegularChart hheat hconj).times ⊆
            (pointRealization.chart (Φ.d k)).times ∧
          Function.Injective (X.stageMap hheat hconj k) ∧
          IsLocalDiffeomorph (𝓡 (X.toRegularChart hheat hconj).dim)
            (𝓡 (pointRealization.chart (Φ.d k)).dim) ∞ (X.stageMap hheat hconj k)) ∧
        MetricTendsto (fun _ : Option ℕ => pointPair) (X.toRegularChart hheat hconj)
          (fun k => pointRealization.chart (Φ.d k)) (X.stageMap hheat hconj) := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  have hheat := pointRealization_heatField X
  have hconj := pointRealization_conjugateField X
  exact ⟨Φ, Cs, X, hheat, hconj,
    X.eventually_embedding_stageMap hheat hconj pointRealization_isSmooth,
    X.metricTendsto_toRegularChart hheat hconj pointRealization_isSmooth⟩

/-- **The atlas member for `pointRealization`, given (f)**: there are limit maps and an extension
of them, with `HeatField` and `ConjugateField` proved, such that whenever the hereditary Theorem
9.21(f) holds for `φ_∞`, the stage charts and the stage maps, there is an atlas member of the data
reindexed along `idx ∘ d` with limit chart `φ_∞` and stage charts `pointRealization.chart ∘ d`;
(c) is Air's CP-c4. Non-vacuity (P) of scout S-L9's A0 assembly, conditional on (f). -/
theorem pointRealization_exists_convergenceChart :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∃ hheat : X.HeatField, ∃ hconj : X.ConjugateField,
        (∀ κ : ℕ → ℕ, StrictMono κ →
          ConjugateTendsto (fun _ : Option ℕ => pointPair)
            ((pointCorrespondence.reindex (Option.map (pointRealization.idx ∘ Φ.d))).reindex
              (Option.map κ))
            (X.toRegularChart hheat hconj) (fun k => pointRealization.chart (Φ.d (κ k)))
            (fun k => X.stageMap hheat hconj (κ k))) →
        ∃ K : ConvergenceChart (fun _ : Option ℕ => pointPair)
            (pointCorrespondence.reindex (Option.map (pointRealization.idx ∘ Φ.d))) univ,
          K.lim = X.toRegularChart hheat hconj ∧
            ∀ k, K.chart k = pointRealization.chart (Φ.d k) := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  have hheat := pointRealization_heatField X
  have hconj := pointRealization_conjugateField X
  exact ⟨Φ, Cs, X, hheat, hconj, fun hf =>
    X.exists_convergenceChart_of_conjugateTendsto hheat hconj pointRealization_isSmooth hf⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
