/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Kernel
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

/-!
# Constructing the heat kernel of an actual Ricci flow

The canonical Ricci-flow predicate supplies joint smoothness at regular times.
On a compact slab contained in those times it therefore supplies the local
smooth extension required by the evolving heat-kernel construction.

No assertion is made here about a nonsmooth endpoint of the flow's carrier.
Connectedness is explicit because the kernel contract includes strict positivity.
-/

noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace DifferentialGeometry.Geometry.Curvature

/-- On a slab of regular times, the metric itself is the required local extension. -/
theorem MetricFamilySmoothOn.locallySmoothOn_of_subset_regular
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {a b : ℝ} (hJ : Icc a b ⊆ D.regular) :
    MetricFamilyLocallySmoothOn g a b :=
  .of_contMDiffOn (hg.metricCLMSection_contMDiffOn Subset.rfl)
    ((D.regular_isOpen.prod isOpen_univ).mem_nhdsSet.2 (prod_mono hJ subset_rfl))

end DifferentialGeometry.Geometry.Curvature

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NeZero (Module.finrank ℝ E)]

/-- Existence and uniqueness for the metric of the canonical Ricci-flow solution,
on a genuine compact slab of regular times. The kernel is constructed, not assumed. -/
theorem DifferentialGeometry.PDE.RicciFlow.IsSolutionOn.exists_unique_heatKernel_on_regular_slab
    {D : RealTimeInterval} {S : PDE.RicciFlow.SolutionOn (I := I) (M := M) D}
    (hS : PDE.RicciFlow.IsSolutionOn S) {a b : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ D.regular) :
    CompactEvolvingHeatKernelConclusion S.base.metric a b :=
  exists_unique_evolving_heat_kernel a b hab S.base.metric
    (hS.smoothMetric.locallySmoothOn_of_subset_regular hJ)
