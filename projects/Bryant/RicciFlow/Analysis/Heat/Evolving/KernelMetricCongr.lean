/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCoreCongr
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinCongr

/-!
# Locality of every original full kernel field in the metric

Exact metric agreement on the closed slab preserves the same full kernel.
This includes both endpoint equations and both weak diagonal laws, without
reconstructing a kernel or imposing connectedness.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M

/-- All fifteen original fields depend only on the actual metric on the
original closed interval. Arbitrary off-slab changes remain irrelevant. -/
theorem IsEvolvingHeatKernel.congr_metric
    {g g' : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (he : EqOn g' g (Icc a b)) :
    IsEvolvingHeatKernel g' a b K := by
  have hc := hK.classicalCore.congr_metric he
  refine ⟨hK.smooth, hK.positive, hc.forward, ?_, hc.integrableEarlier, hc.integrableLater,
    hc.mass, hc.composition, hc.solvesContinuousData, hc.uniqueContinuousData, ?_,
    hc.uniformInitial, ?_, ?_, ?_⟩
  · intro s t has hst htb x y
    simpa only [sliceLaplacian, he ⟨has, hst.le.trans htb⟩,
      volumeRateWithin_congr_metric he ⟨has, hst.le.trans htb⟩] using
      hK.adjoint s t has hst htb x y
  · intro s hs φ hφ
    rw [kernelEvolution_congr_metric (he ⟨hs.1, hs.2.le⟩)]
    exact hK.smoothPositiveTimeData s hs φ hφ
  · intro s hs φ hφ
    rw [kernelEvolution_congr_metric (he ⟨hs.1, hs.2.le⟩)]
    exact hK.smoothInitial s hs φ hφ
  · intro t ht x φ hφ
    apply (hK.weakEarlier t ht x φ hφ).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [sliceVolume, he ⟨hs.1, hs.2.le.trans ht.2⟩]
  · intro s hs y φ hφ
    apply (hK.weakLater s hs y φ hφ).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [sliceVolume, he ⟨hs.1.trans ht.1.le, ht.2⟩]

end RicciFlow.Analysis.Heat.Evolving
