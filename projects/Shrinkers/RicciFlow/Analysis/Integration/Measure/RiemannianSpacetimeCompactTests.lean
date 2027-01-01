/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeIntegral
import RicciFlow.Analysis.Integration.Measure.MovingVolumeCompactTests
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Compact tests against noncompact evolving spacetime volume -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical spacetime measure is carried by its original closed time slab. -/
theorem ae_mem_riemannianSpacetimeMeasure
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) :
    ∀ᵐ p ∂riemannianSpacetimeMeasure q g a b, p.1 ∈ Icc a b := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) q
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite q
  apply ((withDensity_absolutelyContinuous _ _).ae_le)
  change ∀ᵐ p ∂(volume.restrict (Icc a b)).prod μ, p.1 ∈ Icc a b
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono (fun _ hp => hp.1)

/-- Jointly continuous tests supported in one compact spatial set are
integrable against the actual evolving spacetime volume on a compact slab.
Neither total spatial volume nor global bounds on the density are needed. -/
theorem integrable_riemannianSpacetimeMeasure_of_compact_support
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    {a b : ℝ} (hKU : Icc a b ⊆ U)
    {F : ℝ × M → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ univ))
    {K : Set M} (hK : IsCompact K)
    (hFK : ∀ t ∈ Icc a b, ∀ x ∉ K, F (t, x) = 0) :
    Integrable F (riemannianSpacetimeMeasure q g a b) := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) q
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite q
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let ρ := riemannianSpacetimeDensity q g a b
  have hρ := (measurable_riemannianSpacetimeDensity q g hU hg hKU).coe_nnreal_ennreal
  change Integrable F (((volume.restrict (Icc a b)).prod μ).withDensity (fun p => (ρ p : ℝ≥0∞)))
  rw [integrable_withDensity_iff_integrable_smul' hρ
    (Eventually.of_forall (fun _ => ENNReal.coe_lt_top))]
  simp only [ENNReal.coe_toReal, smul_eq_mul]
  rw [Measure.restrict_prod_eq_prod_univ]
  have hc : ContinuousOn (fun p : ℝ × M => riemannianVolumeDensity q (g p.1) p.2 * F p)
      (Icc a b ×ˢ K) :=
    ((contMDiffOn_riemannianVolumeDensity_fixed q g hU hg).continuousOn.mono
      (Set.prod_mono hKU (subset_univ K))).mul
        (hF.mono (Set.prod_mono Subset.rfl (subset_univ K)))
  have hi := hc.integrableOn_compact (μ := volume.prod μ) (isCompact_Icc.prod hK)
  have hi' := (integrable_indicator_iff (measurableSet_Icc.prod hK.measurableSet)).mpr hi
  apply (hi'.mono_measure Measure.restrict_le_self).congr
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
  by_cases hx : p.2 ∈ K
  · rw [indicator_of_mem (show p ∈ Icc a b ×ˢ K from ⟨hp.1, hx⟩)]
    exact congrArg (fun z : ℝ => z * F p) (riemannianSpacetimeDensity_eq q g hp.1 p.2).symm
  · rw [indicator_of_notMem (show p ∉ Icc a b ×ˢ K from fun hh => hx hh.2)]
    rw [show F p = 0 from hFK p.1 hp.1 p.2 hx, mul_zero]
/-- Integrating actual compactly supported moving-volume derivatives gives
the endpoint difference on the original closed slab. -/
theorem integral_riemannianSpacetimeMeasure_eq_sub_of_hasDerivAt
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    {a b : ℝ} (hab : a ≤ b) (hKU : Icc a b ⊆ U)
    {F : ℝ × M → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ univ))
    {K : Set M} (hK : IsCompact K)
    (hFK : ∀ t ∈ Icc a b, ∀ x ∉ K, F (t, x) = 0)
    {A : ℝ → ℝ} (hA : ∀ t ∈ Icc a b,
      HasDerivAt A (∫ x, F (t, x) ∂riemannianVolumeMeasure I M (g t)) t) :
    (∫ p, F p ∂riemannianSpacetimeMeasure q g a b) = A b - A a := by
  have hloc : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g U := by
    intro p hp
    exact ⟨U ×ˢ univ, (hU.prod isOpen_univ).mem_nhds hp,
      fun z => (g z.1).inner z.2, hg, fun _ _ _ => rfl⟩
  have hcont : ContinuousOn (fun t => ∫ x, F (t, x)
      ∂riemannianVolumeMeasure I M (g t)) (Icc a b) :=
    RicciFlow.Analysis.Integration.Measure.continuousOn_integral_moving_volume_compact
      hloc q (τ := id) continuousOn_id hKU hF hK hFK
  have hint : IntervalIntegrable (fun t => ∫ x, F (t, x)
      ∂riemannianVolumeMeasure I M (g t)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using hcont
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hA t (by rwa [uIcc_of_le hab] at ht)) hint
  have hFi := integrable_riemannianSpacetimeMeasure_of_compact_support q g hU hg hKU hF hK hFK
  rw [integral_riemannianSpacetimeMeasure q g hU hg hKU _ hFi]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hFTC
  exact hFTC
end DifferentialGeometry.Integral.Measure
