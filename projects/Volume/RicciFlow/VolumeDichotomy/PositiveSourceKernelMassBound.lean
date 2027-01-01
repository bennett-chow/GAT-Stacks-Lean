/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceKernelEndpoint
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationIntegral

/-! # The compact comparison in the nonnegative-integral form used by Fatou -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem IsMinimalConjugateDensity.compact_forced_lintegral
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l a h : ℝ} {p : M} {ν : ℝ → Measure M}
    {k : ℝ → M → ℝ} (H : IsMinimalConjugateDensity G l h p ν k)
    (hla : l < a) (hah : a < h) (hflow : IsRicciFlowOn G (Icc a h))
    (hIshii : IshiiHeatSupersolutionStatement (E := E) (M := M))
    (hprob : ∀ t ∈ Ioo l h, IsProbabilityMeasure (ν t)) {V A : ℝ → M → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hV : ContinuousOn (uncurry V) (Icc a h ×ˢ univ))
    (hA : ContinuousOn (uncurry A) (Icc a h ×ˢ univ))
    (hV0 : ∀ x, 0 ≤ V a x) (hA0 : ∀ t ∈ Icc a h, ∀ x, 0 ≤ A t x)
    (hs : ∀ t ∈ Ioo a h, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (V t))
    (hd : ∀ t ∈ Ioo a h, ∀ x : M, DifferentiableAt ℝ (fun s => V s x) t)
    (hpde : ∀ t ∈ Ioo a h, ∀ x : M, A t x-C ≤ deriv (fun s => V s x) t -
      laplacian (LeviCivita (G t)) (G t) (V t) x) {K : Set M} (hK : IsCompact K)
    (hzV : ∀ t ∈ Icc a h, ∀ x ∉ K, V t x = 0) (hzA : ∀ t ∈ Icc a h, ∀ x ∉ K, A t x = 0) :
    (∫⁻ x, ENNReal.ofReal (V a x) ∂ν a) +
      (∫⁻ t in Icc a h, ∫⁻ x, ENNReal.ofReal (A t x) ∂ν t) ≤ ENNReal.ofReal (V h p+C*(h-a)) := by
  obtain ⟨hAi,hineq⟩ := H.compact_forced_endpoint hla hah hflow hIshii hprob hC hV hA hs hd hpde
    hK hzV hzA
  let := hprob a ⟨hla,hah⟩
  have hVa : Continuous (V a) := continuousOn_univ.mp (hV.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨⟨le_rfl,hah.le⟩,mem_univ x⟩))
  have hVi := hVa.integrable_of_hasCompactSupport (μ := ν a)
    (HasCompactSupport.intro hK (hzV a ⟨le_rfl,hah.le⟩))
  have hae : ∀ᵐ t ∂volume.restrict (Icc a h), t ∈ Ioo a h := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := a) (b := h))]
    exact ae_restrict_mem measurableSet_Ioo
  apply positiveSourceSaturation_compact_lintegral_of_integral_bound (ν a) ν
    (volume.restrict (Icc a h)) (V a) A hVi ?_ hAi hV0
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hA0 t ht) hineq
  filter_upwards [hae] with t ht
  let := hprob t ⟨hla.trans ht.1,ht.2⟩
  have hc : Continuous (A t) := continuousOn_univ.mp (hA.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨Ioo_subset_Icc_self
      ht,mem_univ x⟩))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK (hzA t
    (Ioo_subset_Icc_self ht)))

end RicciFlow.VolumeDichotomy
