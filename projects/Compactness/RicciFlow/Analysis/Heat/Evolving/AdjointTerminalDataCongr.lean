/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinCongr

/-!
# Locality of the exact adjoint terminal-data law

Only the original closed-slab metric and original positive-gap density
values enter the terminal evolution. All endpoint derivatives use the
original within-set volume rate, so arbitrary off-slab changes are allowed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M

/-- The actual adjoint evolution is unchanged by equal original metric
and kernel data, including the identity at the terminal time. -/
theorem adjointEvolution_congr_metric_kernel
    {g g' : ℝ → SmoothRiemannianMetric I M} {a b T s : ℝ} {K K' : KernelFunction M}
    (hg : EqOn g' g (Icc a b))
    (hK : EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b))
    (hT : T ∈ Icc a b) (hs : s ∈ Icc a T) (φ : M → ℝ) (y : M) :
    adjointEvolution g' K' T φ s y = adjointEvolution g K T φ s y := by
  by_cases he : s = T
  · simp only [adjointEvolution, ite_eq_left he]
  · simp only [adjointEvolution, ite_eq_right he, sliceVolume, hg hT]
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    exact hK (x := ((T, x), (s, y))) ⟨hs.1, lt_of_le_of_ne hs.2 he, hT.2⟩

/-- Every field of the exact original adjoint terminal-data law is local
to the original closed-slab metric and positive-gap kernel density. -/
theorem AdjointTerminalDataLaw.congr_metric_kernel
    {g g' : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K K' : KernelFunction M}
    (h : AdjointTerminalDataLaw g K a b) (hg : EqOn g' g (Icc a b))
    (hK : EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b)) :
    AdjointTerminalDataLaw g' K' a b := by
  intro T hT φ hφ
  obtain ⟨hc, hs, hd, hl, hi⟩ := h T hT φ hφ
  have he (s : ℝ) (hs : s ∈ Icc a T) (y : M) :=
    adjointEvolution_congr_metric_kernel hg hK (Ioc_subset_Icc_self hT) hs φ y
  refine ⟨hc.congr (fun p hp => he p.1 hp.1 p.2),
    hs.congr (fun p hp => he p.1 (Ico_subset_Icc_self hp.1) p.2), ?_, ?_,
    fun hφs => (hi hφs).congr (fun p hp => he p.1 hp.1 p.2)⟩
  · intro s hs y
    have hnear : (fun r => adjointEvolution g' K' T φ r y) =ᶠ[𝓝[Icc a T] s]
        (fun r => adjointEvolution g K T φ r y) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact he r hr y
    have hh := (hd s hs y).congr_of_eventuallyEq_of_mem hnear (Ico_subset_Icc_self hs)
    apply hh.congr_deriv
    have hspace : adjointEvolution g' K' T φ s = adjointEvolution g K T φ s :=
      funext (fun x => he s (Ico_subset_Icc_self hs) x)
    have hsa : s ∈ Icc a b := ⟨hs.1, hs.2.le.trans hT.2⟩
    rw [hspace, volumeRateWithin_congr_metric hg hsa]
    dsimp only [sliceLaplacian]
    rw [hg hsa]
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, (Metric.tendstoUniformly_iff.mp hl) ε hε]
      with s hs hbound
    intro y
    rw [he s (Ico_subset_Icc_self hs) y]
    exact hbound y

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
