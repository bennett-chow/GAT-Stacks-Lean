/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure

/-!
# Slice maps of regular charts are measurable embeddings at every chart time

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition 9.11
(5) and Theorem 9.12(d). A prerequisite of lane FB-8 of the flow-box plan (scout S-FLOWBOX, missing
piece 9, risk 4, decision D4) toward the named hypothesis `UnscathedChartRealizationK`.

`RegularChart.measurableEmbedding_slice` (`RegularChartMeasure`) proves that a slice map
`φ_t : M' → X_t` is a measurable embedding when `t` is a left-accumulation time of `I`, through
the openness of `φ_t`. Decision D4 asks for every chart time. Here measurability comes from the
topology of `M'` alone: `φ_t` is continuous (condition (3)) and injective (condition (2)), and
`M'` is σ-compact.

## Main results

- `measurableEmbedding_of_continuous_of_injective_of_sigmaCompact`: a continuous injective map
  from a σ-compact space into a Hausdorff space is a measurable embedding, for Borel structures.
  On each compact piece `compactCovering X k` it is a closed embedding, and a Borel set is the
  countable union of its traces on the pieces. This is the σ-compact case of the Lusin–Souslin
  theorem (`Continuous.measurableEmbedding`, which needs a Polish domain).
- `RegularChart.measurableEmbedding_slice_of_sigmaCompact`: every slice map of a regular chart is a
  measurable embedding, at every chart time, with no left-accumulation hypothesis.
- `RegularChart.measure_image_slice_of_sigmaCompact`,
  `RegularChart.lintegral_eq_lintegral_slice_of_sigmaCompact`,
  `RegularChart.restrict_range_slice_of_sigmaCompact`: if `φ_t^* ν = w dg'_t`, then
  `ν(φ_t(B)) = ∫_B w dg'_t`, the integral transfer, and `ν` restricted to `φ_t(M')` is the push
  forward of `w dg'_t`, at every chart time.

## Encoding notes

- The measurable structures are those of Definition 9.11 (5): the named Borel structure `borelOf`
  on `M'` (local instance) and the structure `F.measurableSpace` of the metric flow on `X_t`
  (a Borel structure by `F.borelSpace`).
- `PolishSpace` is not used: Mathlib provides no instance for a locally compact, second countable
  Hausdorff space (nor for a manifold), and σ-compactness suffices.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

/-- **A continuous injective map from a σ-compact space into a Hausdorff space is a measurable
embedding** (Borel structures; the σ-compact case of the Lusin–Souslin theorem). On each compact
piece of the covering of the domain the map is a closed embedding, and the image of a Borel set is
the countable union of the images of its traces on the pieces. -/
theorem measurableEmbedding_of_continuous_of_injective_of_sigmaCompact {X Y : Type*}
    [TopologicalSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) : MeasurableEmbedding f := by
  have hK : ∀ k, MeasurableEmbedding (f ∘ ((↑) : compactCovering X k → X)) := fun k =>
    haveI : CompactSpace (compactCovering X k) :=
      isCompact_iff_compactSpace.1 (isCompact_compactCovering X k)
    ((hf.comp continuous_subtype_val).isClosedEmbedding
      (hinj.comp Subtype.val_injective)).measurableEmbedding
  refine ⟨hinj, hf.measurable, fun B hB => ?_⟩
  have himage : f '' B = ⋃ k, (f ∘ ((↑) : compactCovering X k → X)) '' ((↑) ⁻¹' B) := by
    ext y
    simp only [mem_iUnion, mem_image, mem_preimage, Function.comp_apply, Subtype.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_compactCovering X).symm ▸ mem_univ x)
      exact ⟨k, x, hk, hx, rfl⟩
    · rintro ⟨k, x, -, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himage]
  exact MeasurableSet.iUnion fun k => (hK k).measurableSet_image.2 (measurable_subtype_coe hB)

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

namespace RegularChart

variable (φ : F.RegularChart)

/-- **Slice maps of a regular chart are measurable embeddings at every chart time** (decision D4),
for the Borel structures of `M'` and of `X_t`: `φ_t` is continuous and injective, and `M'` is
σ-compact. No left-accumulation hypothesis (compare `RegularChart.measurableEmbedding_slice`). -/
theorem measurableEmbedding_slice_of_sigmaCompact {t : ℝ} (ht : t ∈ φ.times) :
    MeasurableEmbedding (φ.slice ⟨t, ht⟩) :=
  haveI := borelSpace_borelOf φ.Carrier
  measurableEmbedding_of_continuous_of_injective_of_sigmaCompact (φ.continuous_slice _)
    (φ.injective_slice _)

variable {φ} {t : ℝ} (ht : t ∈ φ.times) {ν : Measure (F.Slice ⟨t, φ.times_subset ht⟩)}

/-- **The mass of a chart image at every chart time** (the analogue of
`RegularChart.measure_image_slice` without a left-accumulation hypothesis): if
`φ_t^* ν = w dg'_t`, then `ν(φ_t(B)) = ∫_B w dg'_t` for every Borel `B ⊆ M'`. -/
theorem measure_image_slice_of_sigmaCompact {w : φ.Carrier → ℝ≥0∞}
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity w)
    {B : Set φ.Carrier} (hB : MeasurableSet B) :
    ν (φ.slice ⟨t, ht⟩ '' B) =
      ∫⁻ a in B, w a ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  rw [← (φ.measurableEmbedding_slice_of_sigmaCompact ht).comap_apply, hν, withDensity_apply _ hB]

/-- **The chart/metric-flow integral transfer at every chart time** (the analogue of
`RegularChart.lintegral_eq_lintegral_slice` without a left-accumulation hypothesis): if
`φ_t^* ν = w dg'_t` with `w` Borel, then `∫ f dν = ∫ w (f ∘ φ_t) dg'_t` for every Borel
`f : X_t → [0, ∞]` vanishing off the chart image `φ_t(M')`. -/
theorem lintegral_eq_lintegral_slice_of_sigmaCompact {w : φ.Carrier → ℝ≥0∞} (hw : Measurable w)
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity w)
    {f : F.Slice ⟨t, φ.times_subset ht⟩ → ℝ≥0∞} (hf : Measurable f)
    (hf0 : ∀ y ∉ range (φ.slice ⟨t, ht⟩), f y = 0) :
    ∫⁻ y, f y ∂ν =
      ∫⁻ a, w a * f (φ.slice ⟨t, ht⟩ a)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  have he := φ.measurableEmbedding_slice_of_sigmaCompact ht
  have hsupp : Function.support f ⊆ range (φ.slice ⟨t, ht⟩) := fun y hy => by
    by_contra h
    exact hy (hf0 y h)
  have hfm : Measurable fun a => f (φ.slice ⟨t, ht⟩ a) := hf.comp he.measurable
  rw [← setLIntegral_eq_of_support_subset hsupp, ← he.map_comap, he.lintegral_map, hν,
    lintegral_withDensity_eq_lintegral_mul _ hw hfm]
  rfl

/-- **The measure on a chart image at every chart time**: if `φ_t^* ν = w dg'_t`, then `ν`
restricted to the chart image `φ_t(M')` is the push forward of `w dg'_t` by `φ_t`. -/
theorem restrict_range_slice_of_sigmaCompact {w : φ.Carrier → ℝ≥0∞}
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity w) :
    ν.restrict (range (φ.slice ⟨t, ht⟩)) =
      Measure.map (φ.slice ⟨t, ht⟩)
        ((riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity w) := by
  rw [← hν, (φ.measurableEmbedding_slice_of_sigmaCompact ht).map_comap]

end RegularChart

end Bamler.MetricFlow

end
