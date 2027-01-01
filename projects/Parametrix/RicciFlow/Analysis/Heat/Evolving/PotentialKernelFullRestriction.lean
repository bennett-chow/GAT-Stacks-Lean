/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelContract
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelRestriction
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelZero

/-!
# Restriction of every full potential-kernel field

The same total function supplies the canonical kernel on the smaller slab.
Both diagonal filters, the finite solution class, smooth initial jets and
actual within-time adjoint are retained. Off-domain values are immaterial.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every full actual potential-kernel field restricts to the same total
function on a smaller nondegenerate closed slab. No connectedness is added. -/
theorem IsEvolvingPotentialKernel.restrict
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b c d : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    IsEvolvingPotentialKernel g Q c d K where
  toIsClassicalPotentialKernelCore := hK.toIsClassicalPotentialKernelCore.restrict hQ hac hdb
  smooth := hK.smooth.mono hac hdb
  positive := fun s t hcs hst htd => hK.positive s t (hac.trans hcs) hst (htd.trans hdb)
  adjoint := fun s t hcs hst htd x y => by
    rw [volumeRateWithin_restrict hg hac hcd hdb ⟨hcs, hst.le.trans htd⟩ y]
    exact (hK.adjoint s t (hac.trans hcs) hst (htd.trans hdb) x y).mono
      (Icc_subset_Icc hac le_rfl)
  smoothPositiveTimeData := fun s hs φ hφ =>
    (hK.smoothPositiveTimeData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono
      (Set.prod_mono (Ioc_subset_Ioc le_rfl hdb) Subset.rfl)
  smoothInitial := fun s hs φ hφ =>
    (hK.smoothInitial s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono
      (Set.prod_mono (Icc_subset_Icc le_rfl hdb) Subset.rfl)
  weakEarlier := fun t ht x φ hφ =>
    (hK.weakEarlier t ⟨hac.trans_lt ht.1, ht.2.trans hdb⟩ x φ hφ).mono_left
      (nhdsWithin_mono t (Ico_subset_Ico hac le_rfl))
  weakLater := fun s hs y φ hφ =>
    (hK.weakLater s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ y φ hφ).mono_left
      (nhdsWithin_mono s (Ioc_subset_Ioc le_rfl hdb))

/-- An independently constructed smaller-slab kernel agrees with the actual
restriction precisely on their common positive-gap domain. -/
theorem IsEvolvingPotentialKernel.eq_restricted_kernel
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b c d : ℝ}
    {K L : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hL : IsEvolvingPotentialKernel g Q c d L)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M c d) :=
  (hK.restrict hg hQ hac hcd hdb).unique hL

/-- For zero potential the same restricted total function satisfies exactly
the original full heat-kernel contract, including actual earlier mass one. -/
theorem IsEvolvingPotentialKernel.restrict_zero
    {g : ℝ → SmoothRiemannianMetric I M} {a b c d : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g (fun _ _ => 0) a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) : IsEvolvingHeatKernel g c d K :=
  (evolvingPotentialKernel_zero_iff g c d K).mp
    (hK.restrict hg continuousOn_const hac hcd hdb)

end RicciFlow.Analysis.Heat.Evolving
