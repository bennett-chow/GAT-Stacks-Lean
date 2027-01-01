/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.WeakIdentification
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.LimitEntries

/-! # Strong first-order Sobolev convergence to the actual chart metric -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Curvature
  Tensor0SBundle Tensor.Coordinates

private theorem strongL2_of_continuous_bounded {n : ℕ} {V K U : Set (Coordinates n)}
    (hV : IsOpen V) (hK : IsCompact K) (hVK : V ⊆ K) (hKU : K ⊆ U)
    {u : ℕ → Coordinates n → ℝ} {v : Coordinates n → ℝ} {B : ℝ} (hu : ∀ i, ContinuousOn (u i) U)
    (hB : ∀ i x, x ∈ V → |u i x| ≤ B) (hc : ∀ x ∈ V, Tendsto (fun i => u i x) atTop (𝓝 (v x))) :
    StrongL2 (volume.restrict V) u v := by
  let : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hVK).trans_lt hK.measure_lt_top).ne
  have hs (i) : MemLp (u i) 2 (volume.restrict V) :=
    (MeasureTheory.ContinuousOn.memLp_restrict_compact hK ((hu i).mono hKU) 2).mono_measure
      (Measure.restrict_mono_set _ hVK)
  have hpt := (ae_restrict_mem (μ := volume) hV.measurableSet).mono hc
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hs i).aestronglyMeasurable) hpt
  have hb : ∀ᵐ x ∂volume.restrict V, |v x| ≤ B :=
    (ae_restrict_mem hV.measurableSet).mono fun x hx => le_of_tendsto (hc x hx).abs
      (Eventually.of_forall fun i => hB i x hx)
  exact StrongL2.of_bounded_pointwise hs (MemLp.of_bound hm B hb)
    (fun i => (ae_restrict_mem hV.measurableSet).mono (hB i)) hb hpt

variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}

/-- All limits use the same parameter domain, bilinear metric and subsequence.
The derivatives in the third clause are derivatives of that metric itself. -/
structure IsSobolevChartLimit (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    (σ : ℕ → ℕ) (G : C(coordinateBall n r, MetricCoefficients n)) : Prop where
  strictMono : StrictMono σ
  locallyUniform : ∀ K : Set (coordinateBall n r), IsCompact K → TendstoUniformlyOn
    (fun i (z : coordinateBall n r) =>
      pullbackMetricCoefficients (g (σ i)) (φ (σ i)) (z : Coordinates n)) G atTop K
  lipschitz : LipschitzWith (coefficientLipschitzConstant n r) G
  symmetric : ∀ z v w, G z v w = G z w v
  elliptic : ∀ z v, m ^ 2 * ‖v‖ ^ 2 ≤ G z v v ∧ G z v v ≤ L ^ 2 * ‖v‖ ^ 2
  strong : ∀ V K : Set (Coordinates n), IsOpen V → IsCompact K → V ⊆ K → K ⊆ ball 0 r →
    ∀ l t, StrongL2 (volume.restrict V) (fun i => parameterScalar ((h (σ i)).chart.metricEntry l t))
      (limitEntry G l t) ∧
    StrongL2 (volume.restrict V) (fun i => parameterScalar ((h (σ i)).chart.inverseEntry l t))
      (limitInverseEntry G l t) ∧
    ∀ k, StrongL2 (volume.restrict V)
      (fun i => partialDeriv k (parameterScalar ((h (σ i)).chart.metricEntry l t)))
      (partialDeriv k (limitEntry G l t))

/-- Genuine local strong W¹,² convergence in a single harmonic chart. -/
theorem exists_sobolevChartLimit [NeZero (Module.finrank ℝ (Coordinates n))]
    [∀ i, SigmaCompactSpace (M i)] {R : ℝ} (hr : r ≤ 1)
    (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    (hR : ∀ i (z : coordinateBall n r),
      Real.sqrt (normSq0S (g i) (φ i z) 2 (metricRicciAt (g i) (φ i z))) ≤ R) :
    ∃ (σ : ℕ → ℕ) (G : C(coordinateBall n r, MetricCoefficients n)), IsSobolevChartLimit h σ G := by
  obtain ⟨σ, G, hσ, hc, hL, hs, he, hd⟩ := exists_chartMetric_energy_limit hr M g o φ h hR
  refine ⟨σ, G, hσ, hc, hL, hs, he, fun V K hV hK hVK hKU l t => ?_⟩
  let u (i : ℕ) := parameterScalar ((h (σ i)).chart.metricEntry l t)
  let a (i : ℕ) := parameterScalar ((h (σ i)).chart.inverseEntry l t)
  have hu (i) := contDiffOn_parameterScalar ((h (σ i)).chart.contMDiff_metricEntry l t)
  have ha (i) := contDiffOn_parameterScalar ((h (σ i)).chart.contMDiff_inverseEntry l t)
  have hpt (x) (hx : x ∈ V) := tendsto_chartEntries_at h hc (hKU (hVK hx)) l t
  have hp : StrongL2 (volume.restrict V) u (limitEntry G l t) := by
    apply strongL2_of_continuous_bounded hV hK hVK hKU (B := coordinateMetricBound n L)
      (fun i => (hu i).continuousOn) _ (fun x hx => (hpt x hx).1)
    intro i x hx
    let z : coordinateBall n r := ⟨x, hKU (hVK hx)⟩
    change |parameterScalar _ (z : Coordinates n)| ≤ _
    simpa only [parameterScalar_apply, IsChart.metricEntry, chartGramMatrix_apply,
      chartBasisVecFiber_coordinateBall] using
      (h (σ i)).chart.chartGram_bound (h (σ i)).ellipticity z l t
  refine ⟨hp, ?_, fun k => ?_⟩
  · apply strongL2_of_continuous_bounded hV hK hVK hKU (B := coordinateInverseBound n m)
      (fun i => (ha i).continuousOn) _ (fun x hx => (hpt x hx).2)
    intro i x hx
    exact ((h (σ i)).chart.scalarFluxBounds (h (σ i)).ellipticity hr (hR _) l t).coefficient_bound
      x (hKU (hVK hx)) l t
  · obtain ⟨hf, D, hD⟩ := exists_strong_partial_limit hK isOpen_ball hKU hu (hd K hK hKU l t) k
    have hD' := StrongL2.of_toLp hf (Lp.memLp D) (by rwa [Lp.toLp_coeFn])
    exact StrongL2.identify_partial hV k (fun i => (hu i).mono (hVK.trans hKU))
      ((lipschitzOnWith_limitEntry hL l t).mono (hVK.trans hKU)) hp
      (hD'.mono_measure (Measure.restrict_mono_set _ hVK))

end DifferentialGeometry.HarmonicRadius
