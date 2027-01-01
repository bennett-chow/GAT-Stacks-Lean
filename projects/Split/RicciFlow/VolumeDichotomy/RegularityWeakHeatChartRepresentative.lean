/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationRepresentative
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Identifying an almost-everywhere regular representative on an open chart cylinder -/
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- On an open product, separate continuity identifies the original values at
every point from agreement with a local representative almost everywhere.
Only the open subsets of the underlying time and space measures need positive mass. -/
theorem eqOn_open_product_of_ae_eq_separate
    {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [MeasurableSpace T] [MeasurableSpace X] [OpensMeasurableSpace T]
    (μ : Measure T) (ν : Measure X) [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] [SFinite ν]
    {J : Set T} (hJ : IsOpen J) {Ω : Set X} (hΩ : IsOpen Ω) (u v : T → X → ℝ)
    (hu : ∀ t ∈ J, ContinuousOn (u t) Ω) (hv : ∀ t ∈ J, ContinuousOn (v t) Ω)
    (hut : ∀ x ∈ Ω, ContinuousOn (fun t => u t x) J)
    (hvt : ∀ x ∈ Ω, ContinuousOn (fun t => v t x) J)
    (hae : Function.uncurry u =ᵐ[(μ.restrict J).prod (ν.restrict Ω)] Function.uncurry v) :
    EqOn (Function.uncurry u) (Function.uncurry v) (J ×ˢ Ω) := by
  have hslice : ∀ᵐ t ∂μ.restrict J, EqOn (u t) (v t) Ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae,ae_restrict_mem hJ.measurableSet] with t he ht
    exact Measure.eqOn_open_of_ae_eq he hΩ (hu t ht) (hv t ht)
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  apply Measure.eqOn_open_of_ae_eq (μ := μ) _ hJ (hut x hx) (hvt x hx) ht
  exact hslice.mono fun s hs => hs hx

/-- A local smooth distributional representative in Euclidean coordinates
gives classical joint smoothness of the original separately continuous family. -/
theorem contDiffOn_of_ae_chart_heat_representative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (ν : Measure E) [ν.IsOpenPosMeasure] [SFinite ν]
    {J : Set ℝ} (hJ : IsOpen J) {Ω : Set E} (hΩ : IsOpen Ω) (u : ℝ → E → ℝ)
    (hu : ∀ t ∈ J, ContinuousOn (u t) Ω) (hut : ∀ x ∈ Ω, ContinuousOn (fun t => u t x) J)
    {w : ℝ × E → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (J ×ˢ Ω))
    (hae : Function.uncurry u =ᵐ[(volume.restrict J).prod (ν.restrict Ω)] w) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry u) (J ×ˢ Ω) := by
  have hc := hw.continuousOn
  apply hw.congr
  exact eqOn_open_product_of_ae_eq_separate volume ν hJ hΩ u (fun t x => w (t,x)) hu
    (fun t ht => hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht,hx⟩))
    hut (fun x hx => hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht,hx⟩)) hae

end RicciFlow.VolumeDichotomy
