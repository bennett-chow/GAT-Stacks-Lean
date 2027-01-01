/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationBoxGeometry

/-! # Recovering the fixed derivative domain from relative image neighborhoods -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {a b : ℝ}

/-- The original chart point map is continuous at every point of its derivative
domain, even on the two closed time faces. -/
theorem continuousAt_pointMap (B : KernelObservationBox I M a b)
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hw : w ∈ B.derivativeDomain) : ContinuousAt B.pointMap w := by
  have hl : ContinuousAt (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      ((extChartAt I B.laterChart).symm ((toEuclidean (E := E)).symm z)).val) w.1.2 :=
    continuous_subtype_val.continuousAt.comp
      ((continuousAt_extChartAt_symm'' (I := I) hw.1.2).comp
        (toEuclidean (E := E)).symm.continuous.continuousAt)
  have he : ContinuousAt (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      ((extChartAt I B.earlierChart).symm ((toEuclidean (E := E)).symm z)).val) w.2.2 :=
    continuous_subtype_val.continuousAt.comp
      ((continuousAt_extChartAt_symm'' (I := I) hw.2.2).comp
        (toEuclidean (E := E)).symm.continuous.continuousAt)
  exact (continuous_fst.fst.continuousAt.prodMk
    (hl.comp (x := w) continuous_fst.snd.continuousAt)).prodMk
      (continuous_snd.fst.neg.continuousAt.prodMk
        (he.comp (x := w) continuous_snd.snd.continuousAt))

/-- The full derivative domain still represents only original positive time gaps. -/
theorem pointMap_mem_kernelDomain_of_mem_derivativeDomain (B : KernelObservationBox I M a b)
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hw : w ∈ B.derivativeDomain) : B.pointMap w ∈ kernelDomain M a b := by
  have hg := B.earlier_lt_buffer.trans (B.buffers_separated.trans B.buffer_lt_later)
  change a ≤ -w.2.1 ∧ -w.2.1 < w.1.1 ∧ w.1.1 ≤ b
  exact ⟨by linarith [hw.2.1.2], by linarith [hw.2.1.1, hw.1.1.1], hw.1.1.2⟩

/-- The two actual chart inverses retain all coordinate information on the
fixed derivative domain. -/
theorem injOn_pointMap (B : KernelObservationBox I M a b) :
    InjOn B.pointMap B.derivativeDomain := by
  have hinj (p : B.source) {z v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
      (hz : (toEuclidean (E := E)).symm z ∈ (extChartAt I p).target)
      (hv : (toEuclidean (E := E)).symm v ∈ (extChartAt I p).target)
      (h : ((extChartAt I p).symm ((toEuclidean (E := E)).symm z)).val =
        ((extChartAt I p).symm ((toEuclidean (E := E)).symm v)).val) : z = v := by
    apply (toEuclidean (E := E)).symm.injective
    have hh := congrArg (extChartAt I p) (Subtype.ext h)
    simpa only [(extChartAt I p).right_inv hz, (extChartAt I p).right_inv hv] using hh
  intro w hw v hv h
  apply Prod.ext
  · exact Prod.ext (congrArg (fun p => p.1.1) h)
      (hinj _ hw.1.2 hv.1.2 (congrArg (fun p => p.1.2) h))
  · exact Prod.ext (neg_injective (congrArg (fun p => p.2.1) h))
      (hinj _ hw.2.2 hv.2.2 (congrArg (fun p => p.2.2) h))

/-- If the physical box image is a relative neighborhood, its coordinate
observation set is a neighborhood within the original derivative domain. -/
theorem observationSet_mem_nhdsWithin_derivativeDomain
    (B : KernelObservationBox I M a b)
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hw : w ∈ B.derivativeDomain)
    (himage : B.pointMap '' B.observationSet ∈
      𝓝[kernelDomain M a b] B.pointMap w) :
    B.observationSet ∈ 𝓝[B.derivativeDomain] w := by
  have ht := (B.continuousAt_pointMap hw).continuousWithinAt.tendsto_nhdsWithin
    (fun v hv => B.pointMap_mem_kernelDomain_of_mem_derivativeDomain hv)
  filter_upwards [self_mem_nhdsWithin, ht himage] with v hv hvi
  obtain ⟨q, hq, hqv⟩ := hvi
  have heq := B.injOn_pointMap (B.observationSet_subset_derivativeDomain hq) hv hqv
  exact heq ▸ hq

/-- Smooth within-box limits are smooth within the original chart derivative
domain at every point whose physical image box is a relative neighborhood. -/
theorem contDiffWithinAt_of_image_neighborhood
    (B : KernelObservationBox I M a b)
    {f : ((ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) → ℝ}
    (hf : ContDiffOn ℝ ∞ f B.observationSet)
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hw : w ∈ B.observationSet)
    (himage : B.pointMap '' B.observationSet ∈
      𝓝[kernelDomain M a b] B.pointMap w) :
    ContDiffWithinAt ℝ ∞ f B.derivativeDomain w :=
  (hf w hw).mono_of_mem_nhdsWithin (B.observationSet_mem_nhdsWithin_derivativeDomain
    (B.observationSet_subset_derivativeDomain hw) himage)

/-- A relative image neighborhood makes the observation and original
coordinate derivative sets equal as germs, including at either outer time face. -/
theorem observationSet_eventuallyEq_derivativeDomain
    (B : KernelObservationBox I M a b)
    {w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hw : w ∈ B.derivativeDomain)
    (himage : B.pointMap '' B.observationSet ∈
      𝓝[kernelDomain M a b] B.pointMap w) :
    B.observationSet =ᶠ[𝓝 w] B.derivativeDomain := by
  have hh := mem_nhdsWithin_iff_eventually.mp
    (B.observationSet_mem_nhdsWithin_derivativeDomain hw himage)
  exact (hh.mono fun v hv => ⟨fun h => B.observationSet_subset_derivativeDomain h, hv⟩).set_eq

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
