/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationLocalInverse

/-! # Observation time windows are neighborhoods within the original intervals -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {a b : ℝ}

/-- The later observation interval is a neighborhood within the full forward
interval at every point whose physical box image is a relative neighborhood. -/
theorem later_timeWindow_mem_nhdsWithin (B : KernelObservationBox I M a b)
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hw : w ∈ B.derivativeDomain)
    (himage : B.pointMap '' B.observationSet ∈ 𝓝[kernelDomain M a b] B.pointMap w) :
    Icc B.later b ∈ 𝓝[Icc (-w.2.1) b] w.1.1 := by
  have hd := B.pointMap_mem_kernelDomain_of_mem_derivativeDomain hw
  let f : ℝ → (ℝ × M) × (ℝ × M) := fun r =>
    ((r, (B.pointMap w).1.2), (B.pointMap w).2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have ht : Tendsto f (𝓝[Icc (-w.2.1) b] w.1.1)
      (𝓝[kernelDomain M a b] B.pointMap w) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hf.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hd.2.1)] with r hr hrs
    exact ⟨hd.1, hrs, hr.2⟩
  filter_upwards [ht himage] with r hr
  obtain ⟨v, hv, heq⟩ := hr
  have ht := congrArg (fun q => q.1.1) heq
  change v.1.1 = r at ht
  exact ht ▸ hv.1.1

/-- The earlier observation interval is a neighborhood within the full
backward interval, preserving the original initial face. -/
theorem earlier_timeWindow_mem_nhdsWithin (B : KernelObservationBox I M a b)
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hw : w ∈ B.derivativeDomain)
    (himage : B.pointMap '' B.observationSet ∈ 𝓝[kernelDomain M a b] B.pointMap w) :
    Icc a B.earlier ∈ 𝓝[Icc a w.1.1] (-w.2.1) := by
  have hd := B.pointMap_mem_kernelDomain_of_mem_derivativeDomain hw
  let f : ℝ → (ℝ × M) × (ℝ × M) := fun r =>
    ((B.pointMap w).1, (r, (B.pointMap w).2.2))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have ht : Tendsto f (𝓝[Icc a w.1.1] (-w.2.1))
      (𝓝[kernelDomain M a b] B.pointMap w) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hf.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd.2.1)] with r hr hrt
    exact ⟨hr.1, hrt, hd.2.2⟩
  filter_upwards [ht himage] with r hr
  obtain ⟨v, hv, heq⟩ := hr
  have ht := congrArg (fun q => q.2.1) heq
  change -v.2.1 = r at ht
  exact ⟨by linarith [hv.2.1.2], by linarith [hv.2.1.1]⟩

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
