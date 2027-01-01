/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Heat.SmoothKernelMeasure

/-!
# The evolving heat-kernel contract supplies a reproducing density

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 3.7,
displays (3.9)–(3.11), for an arbitrary smooth family `g_t` on a compact boundaryless manifold.

The repository specifies the heat kernel of an evolving metric by the (unproved) contract
`RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel g a b K`. This file shows that any
kernel satisfying that contract on `[a, b]` satisfies the four density inputs of
`IsReproducingDensity` against the Riemannian volumes `sliceVolume g s`, on the time set
`Icc a b`. Joint measurability in the two space variables is derived from the contract's local
smooth extensions (`KernelSmoothOn`) and second countability of finite-dimensional compact
manifolds; positivity, unit earlier mass and reproduction are contract fields.

So the measure-theoretic part of Theorem 3.36 (Definition 3.1(4),(5),(7)) holds for every
evolving flow for which heat-kernel existence is established. No existence is asserted here.
-/

open MeasureTheory ProbabilityTheory Set Filter
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A kernel with local smooth extensions on the positive time-separation domain is jointly
continuous in its two space variables at any fixed pair of times `a ≤ s < t ≤ b`. -/
theorem continuous_of_kernelSmoothOn {K : KernelFunction M} {a b : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    Continuous fun q : M × M => K q.1 t q.2 s := by
  set ι : M × M → (ℝ × M) × (ℝ × M) := fun q => ((t, q.1), (s, q.2)) with hι
  have hιc : Continuous ι :=
    (continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
  have hdom (q : M × M) : ι q ∈ kernelDomain M a b := ⟨has, hst, htb⟩
  refine continuous_iff_continuousAt.mpr fun q => ?_
  obtain ⟨U, hU, F, hF, hEq⟩ := hK (ι q) (hdom q)
  have hFc : ContinuousAt (F ∘ ι) q :=
    (hF.continuousOn.continuousAt hU).comp hιc.continuousAt
  refine hFc.congr ?_
  filter_upwards [hιc.continuousAt.preimage_mem_nhds hU] with q' hq'
  exact hEq ⟨hq', hdom q'⟩

variable [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

/-- The Riemannian volumes of a compact manifold are finite. -/
instance isFiniteMeasure_sliceVolume (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- **The heat-kernel contract gives a reproducing density.** A kernel satisfying the evolving
heat-kernel contract on `[a, b]` is a reproducing density against the Riemannian volumes on the
times `Icc a b`. -/
theorem isReproducingDensity_of_isEvolvingHeatKernel {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K) :
    IsReproducingDensity (sliceVolume g) K (Icc a b) where
  measurable s hs t ht hst := by
    have := borelSpace_borelOf M
    have := I.secondCountableTopology
    have := ChartedSpace.secondCountable_of_sigmaCompact H M
    exact (continuous_of_kernelSmoothOn hK.smooth hs.1 hst ht.2).measurable
  pos s hs t ht hst x y := hK.positive s t hs.1 hst ht.2 x y
  mass s hs t ht hst x := hK.mass s t hs.1 hst ht.2 x
  reproduction r hr s _ t ht hrs hst x z := hK.composition r s t hr.1 hrs hst ht.2 x z

end RicciFlow.Analysis.Heat.SmoothKernel

end
