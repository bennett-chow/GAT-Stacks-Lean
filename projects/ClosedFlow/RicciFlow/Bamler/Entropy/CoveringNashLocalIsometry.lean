/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.LocalIsometryDensity
import RicciFlow.Analysis.Heat.Evolving.KernelLocalIsometry
import RicciFlow.Bamler.Entropy.CoveringNashComparison

/-! # Actual pointed entropy comparison under a timewise local isometry

The supplied kernels themselves give probability pushforward by heat uniqueness.
Ordinary volume on an injectivity sheet then gives density domination and the
pointed entropy inequality. No density sum or entropy comparison is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Entropy

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On one lifted pole, the actual lifted heat kernel is pointwise dominated
by the pulled-back base heat kernel, with their ordinary volume normalizations. -/
theorem kernel_density_le_pullback_of_timewise_local_isometry
    {g : ℝ → SmoothRiemannianMetric I M} {gLift : ℝ → SmoothRiemannianMetric I N}
    {K : KernelFunction M} {KLift : KernelFunction N} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hLift : IsEvolvingHeatKernel gLift a b KLift)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {π : N → M} (hπ : IsLocalDiffeomorph I I ∞ π)
    (hmetric : ∀ r ∈ Icc a b, ∀ y, ∀ v w : TangentSpace I y,
      (gLift r).inner y v w =
        (g r).inner (π y) (mfderiv I I π y v) (mfderiv I I π y w)) (q y : N) :
    KLift q t y s ≤ K (π q) t (π y) s := by
  have hlocal : IsLocalDiffeomorphOn I I ∞ π univ := fun x => hπ x.val
  have hmap := hK.map_conjugateKernelMeasure_of_local_isometry hLift has hst htb
    hπ.contMDiff hlocal hmetric q
  rw [conjugateKernelMeasure_of_lt gLift KLift hst,
    conjugateKernelMeasure_of_lt g K hst] at hmap
  have hcLift : Continuous (fun z => KLift q t z s) :=
    (hLift.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hcBase : Continuous (fun z => K (π q) t z s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  apply (ENNReal.ofReal_le_ofReal_iff (hK.positive s t has hst htb (π q) (π y)).le).mp
  exact RicciFlow.Geometry.Measure.density_le_comp_of_map_withDensity_local_isometry
    (g s) (gLift s) hπ (hmetric s ⟨has, hst.le.trans htb⟩)
    (ENNReal.continuous_ofReal.comp hcBase) (ENNReal.continuous_ofReal.comp hcLift) hmap y

/-- Pointed Nash entropy can only increase at a lifted pole under the actual
smooth timewise local-isometry metric law and the two supplied compact kernels. -/
theorem pointedNashEntropy_le_of_timewise_local_isometry
    {g : ℝ → SmoothRiemannianMetric I M} {gLift : ℝ → SmoothRiemannianMetric I N}
    {K : KernelFunction M} {KLift : KernelFunction N} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hLift : IsEvolvingHeatKernel gLift a b KLift)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {π : N → M} (hπ : IsLocalDiffeomorph I I ∞ π)
    (hmetric : ∀ r ∈ Icc a b, ∀ y, ∀ v w : TangentSpace I y,
      (gLift r).inner y v w =
        (g r).inner (π y) (mfderiv I I π y v) (mfderiv I I π y w)) (q : N) :
    pointedNashEntropy g K s t (π q) ≤ pointedNashEntropy gLift KLift s t q := by
  have hlocal : IsLocalDiffeomorphOn I I ∞ π univ := fun x => hπ x.val
  exact pointedNashEntropy_le_of_kernelMeasure_map_and_density_le hK hLift has hst htb
    hπ.contMDiff.continuous q
    (hK.map_conjugateKernelMeasure_of_local_isometry hLift has hst htb
      hπ.contMDiff hlocal hmetric q)
    (kernel_density_le_pullback_of_timewise_local_isometry hK hLift has hst htb hπ hmetric q)

end RicciFlow.Bamler.Entropy
