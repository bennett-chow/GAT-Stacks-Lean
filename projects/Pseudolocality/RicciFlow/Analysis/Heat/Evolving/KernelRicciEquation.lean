/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.VolumeRateContinuity
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity

/-!
# Exact closed-face Ricci equations for the original kernel

The Ricci identity is first known on the regular interior. Continuity of the
actual within-slab volume rate and actual scalar curvature extends it to both
outer faces, without imposing a Ricci equation on any metric extension.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric.Family
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The actual Ricci volume rate is minus scalar curvature on the whole
original closed slab, including both outer endpoint faces. -/
theorem ricci_volumeRateWithin_eq_neg_scalar {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {t : ℝ} (ht : t ∈ Icc a b) (x : M) :
    volumeRateWithin S.base.metric a b t x = -S.scalar t x := by
  have hi : EqOn (fun r => volumeRateWithin S.base.metric a b r x)
      (fun r => -S.scalar r x) (Ioo a b) :=
    fun r hr => volumeRateWithin_eq_neg_scalar S hS hr (hreg hr) x
  have hc : ContinuousOn (fun r => volumeRateWithin S.base.metric a b r x) (Icc a b) :=
    volumeRateWithin_continuousOn_time hab hg x
  have hs : ContinuousOn (fun r => S.scalar r x) (Icc a b) := by
    have hmap : ContinuousOn (fun r : ℝ => (r, x)) (Icc a b) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hm : MapsTo (fun r : ℝ => (r, x)) (Icc a b) (D.carrier ×ˢ univ) :=
      fun r hr => ⟨hcarrier hr, mem_univ x⟩
    have hh := hS.scalarCont.comp hmap hm
    simpa only [Function.comp_def] using! hh
  have hclosure : Icc a b ⊆ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
  have heq := hi.of_subset_closure hc hs.neg Ioo_subset_Icc_self hclosure
  exact heq ht

variable [CompactSpace M]

/-- The same full kernel satisfies the original Ricci adjoint equation at every
positive gap, including the original initial face and terminal pole face. -/
theorem ricci_kernel_adjoint {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    {T s : ℝ} (hT : T ∈ Ioc a b) (hs : s ∈ Ico a T) (p y : M) :
    HasDerivWithinAt (fun r => K p T y r)
      (-sliceLaplacian S.base.metric s (fun z => K p T z s) y +
        S.scalar s y * K p T y s) (Icc a T) s := by
  have hh := hK.adjoint s T hs.1 hs.2 hT.2 p y
  rw [ricci_volumeRateWithin_eq_neg_scalar S hS hab hcarrier hreg hg
    ⟨hs.1, hs.2.le.trans hT.2⟩ y, neg_mul, sub_neg_eq_add] at hh
  exact hh

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
