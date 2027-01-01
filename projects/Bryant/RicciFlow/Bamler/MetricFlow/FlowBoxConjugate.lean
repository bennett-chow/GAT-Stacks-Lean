/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugateMeasure
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugatePDE

/-!
# Definition 9.11(5) for a flow-box pre-chart

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition
9.11(5), Theorem 9.12(d) and the proof of Theorem 9.12 ("any inclusion map of a product domain on
`R` satisfies the properties of Definition 9.11"). Lane FB-8 of the flow-box plan (scout
S-FLOWBOX) toward the named hypothesis `UnscathedChartRealizationK`
(`Bamler.MetricFlow.ChartRealization`).

For a pre-chart `(M', T, g', σ)` that is locally a regular chart read through time-independent
isometric local diffeomorphisms (`FlowBoxLocalRep`), with injective slice maps, every conjugate heat
flow `μ` over a right-open subinterval `J ⊆ T` has `σ_t^* μ_t = v_t dg'_t` at **every** `t ∈ J`,
with `v ≥ 0` a classical solution of the conjugate heat equation of `g'` on every `[c, d] ⊆ J`.
The density is the intrinsic conjugate density of `μ` on the regular part
(`regularPartConjugateDensity`, journal Theorem 9.12(d)) read along the slices.

## Main results

- `flowBox_conjugate`: exactly the type of the field `RegularChart.conjugate` with
  `(Carrier, dim, times, times_subset, metric, slice) := (M', n, T, hTI, g', σ)`, from
  `∀ r ∈ T, ∀ y, FlowBoxLocalRep hTI g' σ y r` and injectivity of the slice maps. No Ricci flow
  hypothesis on `g'` is needed: the conjugate heat equation transfers along the representing
  charts, whose metrics are Ricci flows.

The measure identity is `comap_eq_withDensity_flowBoxRead` (`FlowBoxConjugateMeasure`), the
equation is `isConjugateHeatOn_flowBoxRead` (`FlowBoxConjugatePDE`) fed by
`isConjugateHeatOn_regularPartConjugateDensity`, and nonnegativity is
`regularPartConjugateDensity_nonneg`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

variable {n : ℕ} {M' : Type u} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M'] [T2Space M'] [SigmaCompactSpace M'] {T : Set ℝ} {hTI : T ⊆ I}
  {g' : ℝ → SmoothRiemannianMetric (𝓡 n) M'} {σ : ∀ r : T, M' → F.Slice ⟨r, hTI r.2⟩}

/-- **Definition 9.11(5) for a flow-box pre-chart** (lane FB-8): if the pre-chart
`(M', T, g', σ)` is near every point and time a regular chart read through a time-independent
isometric local diffeomorphism, and its slice maps are injective, then every conjugate heat flow
`μ` on `X` over a right-open subinterval `J ⊆ T` pulls back to `v_t dg'_t` at every `t ∈ J`, with
`v ≥ 0` solving `□* v = 0` classically on every `[c, d] ⊆ J`. This is exactly the type of the
field `RegularChart.conjugate` for the pre-chart. -/
theorem flowBox_conjugate (hrep : ∀ r ∈ T, ∀ y : M', FlowBoxLocalRep hTI g' σ y r)
    (hσ : ∀ r : T, Function.Injective (σ r)) :
    ∀ (J : Set ℝ) (hJ : J ⊆ T), J.OrdConnected → (∀ s ∈ J, ∃ t ∈ J, s < t) →
      ∀ μ : (F.restrict (hJ.trans hTI)).ConjugateHeatFlow,
      ∃ v : ℝ → M' → ℝ, (∀ t ∈ J, ∀ y, 0 ≤ v t y) ∧
        (∀ (t : ℝ) (ht : t ∈ J),
          Measure.comap (σ ⟨t, hJ ht⟩) (μ.probability ⟨t, ht⟩).toMeasure =
            (riemannianVolumeMeasure (𝓡 n) M' (g' t)).withDensity
              fun y => ENNReal.ofReal (v t y)) ∧
        ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsConjugateHeatOn g' c d v := by
  classical
  intro J hJ hJc hJr μ
  refine ⟨fun r y => if hr : r ∈ T then
      regularPartConjugateDensity (hJ.trans hTI) hJc μ ⟨⟨r, hTI hr⟩, σ ⟨r, hr⟩ y⟩ else 0,
    fun t _ y => ?_, fun t ht => ?_, fun c hc d hd _ => ?_⟩
  · dsimp only
    split_ifs
    · exact regularPartConjugateDensity_nonneg (hJ.trans hTI) hJc μ hJr _
    · exact le_rfl
  · rw [comap_eq_withDensity_flowBoxRead hrep hσ hJ hJc hJr μ ht]
    congr 1
    funext y
    simp only [hJ ht, ↓reduceDIte]
  · exact isConjugateHeatOn_flowBoxRead hrep hJ hJc hJr _
      (isConjugateHeatOn_regularPartConjugateDensity (hJ.trans hTI) hJc μ) hc hd

end Bamler.MetricFlow

end
