/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashChartMass

/-! # Compact weighted tests for the same actual native transition row -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
attribute [local instance] borelOf

/-- Pullback integration preserves the literal test on the actual image. -/
theorem measurableEmbedding_setLIntegral_comap
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {e : X → Y}
    (he : MeasurableEmbedding e) (μ : Measure Y) (A : Set X) (f : Y → ℝ≥0∞) :
    (∫⁻ x in A, f (e x) ∂μ.comap e) = ∫⁻ y in e '' A, f y ∂μ := by
  rw [← he.lintegral_map f,he.restrict_comap,he.map_comap,
    Measure.restrict_restrict he.measurableSet_range,
    Set.inter_eq_right.mpr (Set.image_subset_range e A)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The weighted compact coordinate integral uses the same moving-pole
transition law and its actual earlier slice image. -/
theorem regular_kernel_compact_coordinate_test_eq
    {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (pole : F.SpaceTime) {s : ℝ}
    (hs : s ∈ φ.openTimes) (hsp : s < (pole.time : ℝ))
    {K : Set φ.Coord} (hK : IsCompact K)
    (hKt : (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))) ⁻¹' K ⊆
      (extChartAt (𝓡 φ.dim) p).target)
    (ψ : F.Slice ⟨s, φ.times_subset hs.1⟩ → ℝ≥0∞)
    (hψ : Measurable (fun q => ψ (φ.slice ⟨s, hs.1⟩ q))) :
    let e := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
    (∫⁻ z in K,
      ENNReal.ofReal (φ.reflectedKernelChart p pole (-s) z *
        chartDensityOnE (I := 𝓡 φ.dim) (φ.metric s) p (e.symm z)) *
        ψ (φ.slice ⟨s, hs.1⟩ ((extChartAt (𝓡 φ.dim) p).symm (e.symm z)))) =
      ∫⁻ y in φ.slice ⟨s, hs.1⟩ '' ((extChartAt (𝓡 φ.dim) p).symm '' (e ⁻¹' K)),
        ψ y ∂F.kernel ⟨s, φ.times_subset hs.1⟩ pole.time hsp.le pole.point := by
  let : BorelSpace φ.Carrier := borelSpace_borelOf φ.Carrier
  intro e
  let A : Set φ.Carrier := (extChartAt (𝓡 φ.dim) p).symm '' (e ⁻¹' K)
  have hraw : IsCompact (e ⁻¹' K) := e.toHomeomorph.isCompact_preimage.mpr hK
  have hA : IsCompact A := hraw.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := 𝓡 φ.dim) p).mono hKt)
  have hkt := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2
    (φ.times_subset hs.1) pole.time.2 hsp
  have hkd : Measurable (fun q : φ.Carrier => ENNReal.ofReal (φ.kernelDensity pole s q)) :=
    (φ.continuous_kernelDensity pole hkt).measurable.ennreal_ofReal
  have heq := lintegral_euclidean_chartDensity_comp_eq (φ.metric s) p hK hKt
    (fun q => ENNReal.ofReal (φ.kernelDensity pole s q) * ψ (φ.slice ⟨s, hs.1⟩ q))
    (hkd.mul hψ)
  have hval (z : φ.Coord) :
      φ.reflectedKernelChart p pole (-s) z =
        φ.kernelDensity pole s ((extChartAt (𝓡 φ.dim) p).symm (e.symm z)) := by
    rw [φ.reflectedKernelChart_apply,neg_neg,
      chartValue_regularPartHeatKernel hI hIl φ pole hs hsp]
  have hswap :
      (∫⁻ z in K,
        ENNReal.ofReal (φ.reflectedKernelChart p pole (-s) z *
          chartDensityOnE (I := 𝓡 φ.dim) (φ.metric s) p (e.symm z)) *
          ψ (φ.slice ⟨s, hs.1⟩ ((extChartAt (𝓡 φ.dim) p).symm (e.symm z)))) =
      ∫⁻ z in K, ENNReal.ofReal (chartDensityOnE (I := 𝓡 φ.dim) (φ.metric s) p (e.symm z)) *
        (ENNReal.ofReal (φ.kernelDensity pole s
          ((extChartAt (𝓡 φ.dim) p).symm (e.symm z))) *
          ψ (φ.slice ⟨s, hs.1⟩ ((extChartAt (𝓡 φ.dim) p).symm (e.symm z)))) := by
    apply lintegral_congr
    intro z
    rw [hval,mul_comm (φ.kernelDensity pole s _) _,
      ENNReal.ofReal_mul (show 0 ≤ chartDensityOnE (I := 𝓡 φ.dim)
        (φ.metric s) p (e.symm z) from Real.sqrt_nonneg _)]
    exact mul_assoc _ _ _
  rw [hswap,heq]
  have hbridge := measurableEmbedding_setLIntegral_comap
    (φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hs.1⟩
      (isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset hs.1)))
    (F.kernel ⟨s, φ.times_subset hs.1⟩ pole.time hsp.le pole.point) A ψ
  rw [φ.comap_kernel_eq_withDensity_kernelDensity pole hkt] at hbridge
  have hdensity := setLIntegral_withDensity_eq_setLIntegral_mul
    (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)) hkd hψ hA.measurableSet
  simpa only [Pi.mul_apply] using hdensity.symm.trans hbridge

end RicciFlow.VolumeDichotomy.Closing
