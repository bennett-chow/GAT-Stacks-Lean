/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceKernelDistribution
import RicciFlow.VolumeDichotomy.PositiveSourceTimePrimitive

/-! # Compact positive-source comparison up to the terminal pole -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact, spatially smooth supersolution of the forced heat equation
is paired with the prescribed conjugate row all the way to its terminal
Dirac pole. Uniform residual error is paid for exactly the slab length. -/
theorem IsMinimalConjugateDensity.compact_forced_endpoint
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l a h : ℝ} {p : M} {ν : ℝ → Measure M}
    {k : ℝ → M → ℝ} (H : IsMinimalConjugateDensity G l h p ν k)
    (hla : l < a) (hah : a < h) (hflow : IsRicciFlowOn G (Icc a h))
    (hIshii : IshiiHeatSupersolutionStatement (E := E) (M := M))
    (hprob : ∀ t ∈ Ioo l h, IsProbabilityMeasure (ν t)) {V A : ℝ → M → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hV : ContinuousOn (uncurry V) (Icc a h ×ˢ univ))
    (hA : ContinuousOn (uncurry A) (Icc a h ×ˢ univ))
    (hs : ∀ t ∈ Ioo a h, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (V t))
    (hd : ∀ t ∈ Ioo a h, ∀ x : M, DifferentiableAt ℝ (fun s => V s x) t)
    (hpde : ∀ t ∈ Ioo a h, ∀ x : M, A t x-C ≤ deriv (fun s => V s x) t -
      DifferentialGeometry.Geometry.Operator.laplacian
        (DifferentialGeometry.Geometry.Connection.LeviCivita (G t))
        (G t) (V t) x) {K : Set M} (hK : IsCompact K)
    (hzV : ∀ t ∈ Icc a h, ∀ x ∉ K, V t x = 0) (hzA : ∀ t ∈ Icc a h, ∀ x ∉ K, A t x = 0) :
    IntegrableOn (fun t => ∫ x, A t x ∂ν t) (Icc a h) ∧
      (∫ x, V a x ∂ν a) + (∫ t in Icc a h, ∫ x, A t x ∂ν t) ≤ V h p + C*(h-a) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K',hK',hKin,_⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨χ,hχ,hχz,hχr⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, E)
    hK.isClosed hKin
  let P := positiveSourcePolePairing h p ν
  let μ := (volume : Measure ℝ).restrict (Icc a h)
  have hm (t : ℝ) (ht : t ∈ Ioo l h) : ν t univ ≤ 1 := (hprob t ht).measure_univ.le
  have hpV := H.continuousOn_positiveSourcePolePairing hla hah hflow hm hV hK hzV
  have hpA := H.continuousOn_positiveSourcePolePairing hla hah hflow hm hA hK hzA
  have hpχ := H.continuousOn_positiveSourcePolePairing hla hah hflow hm
    (V := fun _ x => χ x) ((χ.contMDiff.continuous.comp continuous_snd).continuousOn) hK'
      (fun _ _ => hχz)
  have hvis := viscosityHeatSupersolutionOn_of_pointwise G hs hd hpde
  have hQ : ContinuousOn (fun t => P A t - C * P (fun _ x => χ x) t)
      (Icc a h) := hpA.sub (continuousOn_const.mul hpχ)
  have hbound := positiveSource_endpoints_of_distributional_derivative hah hpV
    (hQ.mono Ioo_subset_Icc_self) (hQ.integrableOn_compact isCompact_Icc)
    (H.compact_forced_distributional_pairing hla hah hflow hIshii hprob hV hA hvis
      hK hK' hzV hzA χ hχ hχz (fun x => (hχr x).1))
  have hae : ∀ᵐ t ∂μ, t ∈ Ioo a h := by
    dsimp only [μ]
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := a) (b := h))]
    exact ae_restrict_mem measurableSet_Ioo
  have heq : (fun t => ∫ x, A t x ∂ν t) =ᵐ[μ] P A := by
    filter_upwards [hae] with t ht
    exact (ite_eq_right ht.2.ne).symm
  have hχle : (∫ t in Icc a h, P (fun _ x => χ x) t) ≤ h-a := by
    have hle := integral_mono_ae (hpχ.integrableOn_compact isCompact_Icc)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := (1 : ℝ))) (by
        filter_upwards [hae] with t ht
        let := hprob t ⟨hla.trans ht.1,ht.2⟩
        change (if t = h then χ p else ∫ x, χ x ∂ν t) ≤ 1
        rw [ite_eq_right ht.2.ne]
        have hi := χ.contMDiff.continuous.integrable_of_hasCompactSupport (μ := ν t)
          (HasCompactSupport.intro hK' hχz)
        simpa using integral_mono hi (integrable_const (1 : ℝ)) (fun x => (hχr x).2))
    simpa only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hah.le,
      intervalIntegral.integral_const,smul_eq_mul,mul_one] using hle
  change P V a+(∫ t in Icc a h, P A t-C*P (fun _ x => χ x) t) ≤ P V h at hbound
  rw [show P V a = ∫ x, V a x ∂ν a from ite_eq_right hah.ne,
    show P V h = V h p from ite_eq_left rfl] at hbound
  rw [integral_sub (hpA.integrableOn_compact isCompact_Icc)
    ((hpχ.integrableOn_compact isCompact_Icc).const_mul C),integral_const_mul] at hbound
  refine ⟨(hpA.integrableOn_compact isCompact_Icc).congr heq.symm,?_⟩
  rw [integral_congr_ae heq]
  linarith only [hbound,mul_le_mul_of_nonneg_left hχle hC]

end RicciFlow.VolumeDichotomy
