/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Measure.ChartMass
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelBounds

/-! # Exact local physical mass of the actual regular kernel

The earlier volume measure and moving-pole transition law are related by
the native density identity on the same chart. Compact coordinate sets
retain the literal physical Jacobian and Haar normalization.
-/
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Analysis.Schauder
namespace RicciFlow.VolumeDichotomy.Closing
universe u
attribute [local instance] borelOf

/-- Exact Euclidean chart integration, including the specified model Haar
normalization. Only the displayed compact coordinate set is integrated. -/
theorem lintegral_euclidean_chartDensity_comp_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hK : IsCompact K) (hKt : (toEuclidean (E := E)) ⁻¹' K ⊆ (extChartAt I p).target)
    (u : M → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ z in K,
      ENNReal.ofReal (chartDensityOnE g p ((toEuclidean (E := E)).symm z)) *
        u ((extChartAt I p).symm ((toEuclidean (E := E)).symm z))) =
      ∫⁻ x in (extChartAt I p).symm '' ((toEuclidean (E := E)) ⁻¹' K), u x
        ∂riemannianVolumeMeasure I M g := by
  let : BorelSpace E := borelSpace_borelOf E
  let : BorelSpace M := borelSpace_borelOf M
  let e := toEuclidean (E := E)
  have he : MeasurePreserving e (modelHaar (E := E)) volume :=
    ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩
  have hchange := he.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun z => ENNReal.ofReal (chartDensityOnE g p (e.symm z)) *
      u ((extChartAt I p).symm (e.symm z))) K
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hchange
  rw [← hchange]
  exact RicciFlow.Geometry.Measure.lintegral_chartDensity_comp_eq g p
    (e.toHomeomorph.isCompact_preimage.mpr hK) hKt u hu

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The exact compact coordinate mass is the mass of its actual earlier
slice image under the very same moving-pole transition law. -/
theorem regular_kernel_compact_coordinate_mass_eq
    {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (pole : F.SpaceTime) {s : ℝ}
    (hs : s ∈ φ.openTimes) (hsp : s < (pole.time : ℝ))
    {K : Set φ.Coord} (hK : IsCompact K)
    (hKt : (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))) ⁻¹' K ⊆
      (extChartAt (𝓡 φ.dim) p).target) :
    (∫⁻ z in K, ENNReal.ofReal
      (φ.reflectedKernelChart p pole (-s) z *
        chartDensityOnE (I := 𝓡 φ.dim) (φ.metric s) p
          ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm z))) =
      F.kernel ⟨s,φ.times_subset hs.1⟩ pole.time hsp.le pole.point
        (φ.slice ⟨s,hs.1⟩ '' ((extChartAt (𝓡 φ.dim) p).symm ''
          ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))) ⁻¹' K))) := by
  let : BorelSpace φ.Carrier := borelSpace_borelOf φ.Carrier
  let e := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
  let Q : Set φ.Carrier := (extChartAt (𝓡 φ.dim) p).symm '' (e ⁻¹' K)
  have hraw : IsCompact (e ⁻¹' K) := e.toHomeomorph.isCompact_preimage.mpr hK
  have hQ : IsCompact Q := hraw.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := 𝓡 φ.dim) p).mono hKt)
  have hkt := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2
    (φ.times_subset hs.1) pole.time.2 hsp
  have hu : Measurable (fun q : φ.Carrier => ENNReal.ofReal (φ.kernelDensity pole s q)) :=
    (φ.continuous_kernelDensity pole hkt).measurable.ennreal_ofReal
  have heq := lintegral_euclidean_chartDensity_comp_eq (φ.metric s) p hK hKt
    (fun q => ENNReal.ofReal (φ.kernelDensity pole s q)) hu
  have hval (z : φ.Coord) :
      φ.reflectedKernelChart p pole (-s) z =
        φ.kernelDensity pole s ((extChartAt (𝓡 φ.dim) p).symm (e.symm z)) := by
    rw [φ.reflectedKernelChart_apply, neg_neg,
      chartValue_regularPartHeatKernel hI hIl φ pole hs hsp]
  simp_rw [hval, mul_comm (φ.kernelDensity pole s _),
    ENNReal.ofReal_mul (show 0 ≤ chartDensityOnE (I := 𝓡 φ.dim) (φ.metric s) p _ from
      Real.sqrt_nonneg _)]
  rw [heq]
  have hd := φ.comap_kernel_eq_withDensity_kernelDensity pole hkt
  rw [← withDensity_apply _ hQ.measurableSet, ← hd]
  exact (φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hs.1⟩
    (isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset hs.1))).comap_apply
    _ Q

end RicciFlow.VolumeDichotomy.Closing
