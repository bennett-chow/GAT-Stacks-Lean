/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowAssembly
import RicciFlow.Analysis.Heat.SmoothKernelContract

/-!
# The metric flow of an evolving metric, from heat-kernel existence and the gradient estimate

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
first assertion, on a compact time slab `[a, b]`, for a smooth family `g_t` on a compact
connected boundaryless manifold.

This file reduces the metric-flow assertion to exactly two named analytic statements:
- heat-kernel existence, the repository's unproved contract
  `RicciFlow.Analysis.Heat.Evolving.CompactEvolvingHeatKernelConclusion g a b`;
- the `Φ`-gradient estimate `PhiGradientEstimate` of [7, Theorem 4.1] for the heat
  evolutions of that kernel (where the super Ricci flow inequality enters).

`exists_metricFlow_of_heatKernel` is a conditional theorem; it does not prove Theorem 3.36. The
`H_n`-concentration, PDE-correspondence and natural-topology assertions are not addressed.
-/

open Set Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] borelOf

/-- The metric flow over `[a, b]` of a kernel satisfying the evolving heat-kernel contract,
given the `Φ`-gradient estimate for its heat evolutions. -/
def evolvingMetricFlow (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K)
    (hΦ : PhiGradientEstimate g (timeKernel (sliceVolume g) K) (Icc a b)) :
    MetricFlow.{u} (Icc a b) :=
  smoothMetricFlow g (Icc a b) (sliceVolume g) K
    (isReproducingDensity_of_isEvolvingHeatKernel hK) hΦ

/-- The strictly earlier rows of `evolvingMetricFlow` are the conjugate heat-kernel measures
`K(x,t;·,s) dg_s`. -/
theorem evolvingMetricFlow_kernel_apply (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K)
    (hΦ : PhiGradientEstimate g (timeKernel (sliceVolume g) K) (Icc a b))
    {s t : Icc a b} (hst : s < t) (x : M) (A : Set M) :
    (evolvingMetricFlow g hK hΦ).kernel s t hst.le x A =
      ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s :=
  smoothMetricFlow_kernel_apply g _ _ K _ hΦ hst x A

/-- **Conditional form of journal Theorem 3.36, first assertion, on `[a, b]`.** If the heat
kernel of `g` exists on `[a, b]` and the heat evolutions of every such kernel satisfy the
`Φ`-gradient estimate, then some heat kernel `K` of `g` defines the metric flow
`evolvingMetricFlow`: its slices are the length-metric slices of `g_t` and its kernels are the
conjugate heat-kernel measures `K(x,t;·,s) dg_s`. -/
theorem exists_metricFlow_of_heatKernel (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hex : CompactEvolvingHeatKernelConclusion g a b)
    (hΦ : ∀ K : KernelFunction M, IsEvolvingHeatKernel g a b K →
      PhiGradientEstimate g (timeKernel (sliceVolume g) K) (Icc a b)) :
    ∃ (K : KernelFunction M) (hK : IsEvolvingHeatKernel g a b K),
      (∀ t, (evolvingMetricFlow g hK (hΦ K hK)).Slice t = RiemannianSlice (g t)) ∧
      ∀ (s t : Icc a b) (hst : s < t) (x : M) (A : Set M),
        (evolvingMetricFlow g hK (hΦ K hK)).kernel s t hst.le x A =
          ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s := by
  obtain ⟨K, hK, -⟩ := hex
  exact ⟨K, hK, fun _ => rfl,
    fun _ _ hst x A => evolvingMetricFlow_kernel_apply g hK (hΦ K hK) hst x A⟩

end Bamler.SmoothFlow

end
