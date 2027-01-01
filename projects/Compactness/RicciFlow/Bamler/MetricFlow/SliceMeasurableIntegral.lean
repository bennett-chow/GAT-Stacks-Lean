/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding

/-!
# The chart/metric-flow integral transfer at every chart time

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition 9.11
(5) and Theorem 9.12(d). A prerequisite of lane FB-8 of the flow-box plan (scout S-FLOWBOX) toward
the named hypothesis `UnscathedChartRealizationK` (R-FBP advisory A3).

`RegularChartMeasure` proves the integral transfer `integral_eq_integral_slice`, its form
`integral_sliceData` for transported chart functions, and (in `TimeIndependence`) the measurability
`measurable_sliceData`, at a left-accumulation time `t` of `I`. IC-53's
`RegularChart.measurableEmbedding_slice_of_sigmaCompact` makes every slice map a measurable
embedding at every chart time; here are the three statements at every chart time, without the
left-accumulation hypothesis. Each is the statement of its counterpart with the
`IsLeftAccumulationTime` binder dropped.

## Main results

- `RegularChart.integral_eq_integral_slice_of_sigmaCompact`: if `φ_t^* ν = v dg'_t` with `v ≥ 0`
  Borel, then `∫ f dν = ∫ v (f ∘ φ_t) dg'_t` for every Borel `f ≥ 0` on `X_t` vanishing off the
  chart image.
- `RegularChart.measurable_sliceData_of_sigmaCompact`: the transport `ũ = u ∘ φ_t⁻¹`, extended by
  `0`, of a continuous chart function is Borel. Without openness of the chart image, `ũ` is
  `Function.extend φ_t u 0`, measurable because `φ_t` is a measurable embedding.
- `RegularChart.integral_sliceData_of_sigmaCompact`: `∫ ũ dν = ∫ v u dg'_t` for continuous
  `u ≥ 0`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

namespace RegularChart

/-- **The transported function is Borel at every chart time** (the analogue of
`RegularChart.measurable_sliceData` without a left-accumulation hypothesis): for a continuous
`f` on `M'`, the transport `f ∘ φ_t⁻¹` to `X_t`, extended by `0`, is measurable. It is
`Function.extend φ_t f 0`, and `φ_t` is a measurable embedding
(`measurableEmbedding_slice_of_sigmaCompact`). -/
theorem measurable_sliceData_of_sigmaCompact (ψ : F.RegularChart) {t : ℝ} (ht : t ∈ ψ.times)
    {f : ψ.Carrier → ℝ} (hf : Continuous f) : Measurable (ψ.sliceData ht f) := by
  have := borelSpace_borelOf ψ.Carrier
  have heq : ψ.sliceData ht f = Function.extend (ψ.slice ⟨t, ht⟩) f 0 := by
    funext q
    by_cases hq : q ∈ range (ψ.slice ⟨t, ht⟩)
    · obtain ⟨a, rfl⟩ := hq
      rw [sliceData_slice, (ψ.injective_slice _).extend_apply]
    · rw [sliceData, dite_eq_right hq, Function.extend_apply' _ _ _ hq]
      rfl
  rw [heq]
  exact (ψ.measurableEmbedding_slice_of_sigmaCompact ht).measurable_extend hf.measurable
    measurable_const

section Transfer

variable {φ : F.RegularChart} {t : ℝ} (ht : t ∈ φ.times)
  {ν : Measure (F.Slice ⟨t, φ.times_subset ht⟩)}

/-- **The integral transfer for real functions at every chart time** (the analogue of
`RegularChart.integral_eq_integral_slice` without a left-accumulation hypothesis): if
`φ_t^* ν = v dg'_t` with `v ≥ 0` Borel, then `∫ f dν = ∫ v (f ∘ φ_t) dg'_t` for every Borel
`f ≥ 0` on `X_t` vanishing off the chart image `φ_t(M')`. -/
theorem integral_eq_integral_slice_of_sigmaCompact {v : φ.Carrier → ℝ} (hv : Measurable v)
    (hv0 : ∀ a, 0 ≤ v a)
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
        fun a => ENNReal.ofReal (v a))
    {f : F.Slice ⟨t, φ.times_subset ht⟩ → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hfr : ∀ y ∉ range (φ.slice ⟨t, ht⟩), f y = 0) :
    ∫ y, f y ∂ν =
      ∫ a, v a * f (φ.slice ⟨t, ht⟩ a)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  have he := φ.measurableEmbedding_slice_of_sigmaCompact ht
  have h₁ : ∫ y, f y ∂ν = (∫⁻ y, ENNReal.ofReal (f y) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf.aestronglyMeasurable
  have h₂ : ∫ a, v a * f (φ.slice ⟨t, ht⟩ a)
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) =
      (∫⁻ a, ENNReal.ofReal (v a * f (φ.slice ⟨t, ht⟩ a))
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun a => mul_nonneg (hv0 a) (hf0 _))
      (hv.mul (hf.comp he.measurable)).aestronglyMeasurable
  rw [h₁, h₂, lintegral_eq_lintegral_slice_of_sigmaCompact ht hv.ennreal_ofReal hν
    hf.ennreal_ofReal fun y hy => by simp [hfr y hy]]
  congr 1
  exact lintegral_congr fun a => (ENNReal.ofReal_mul (hv0 a)).symm

/-- **The pairing with a transported chart function at every chart time** (the analogue of
`RegularChart.integral_sliceData` without a left-accumulation hypothesis): if `φ_t^* ν = v dg'_t`
with `v ≥ 0` Borel, then for every continuous `u ≥ 0` on `M'`, its transport `ũ = u ∘ φ_t⁻¹` to
`X_t`, extended by `0` (`sliceData`), has `∫ ũ dν = ∫ v u dg'_t`. -/
theorem integral_sliceData_of_sigmaCompact {v : φ.Carrier → ℝ} (hv : Measurable v)
    (hv0 : ∀ a, 0 ≤ v a)
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
        fun a => ENNReal.ofReal (v a))
    {f : φ.Carrier → ℝ} (hf : Continuous f) (hf0 : ∀ a, 0 ≤ f a) :
    ∫ y, φ.sliceData ht f y ∂ν =
      ∫ a, v a * f a ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  have hnn : ∀ y, 0 ≤ φ.sliceData ht f y := fun y => by
    unfold sliceData
    split_ifs
    · exact hf0 _
    · exact le_rfl
  rw [integral_eq_integral_slice_of_sigmaCompact ht hv hv0 hν
    (φ.measurable_sliceData_of_sigmaCompact ht hf) hnn
    fun y hy => by rw [sliceData, dite_eq_right hy]]
  simp only [sliceData_slice]

end Transfer

end RegularChart

end Bamler.MetricFlow

end
