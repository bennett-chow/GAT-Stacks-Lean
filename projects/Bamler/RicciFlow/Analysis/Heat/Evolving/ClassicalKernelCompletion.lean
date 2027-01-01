/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelJointSmooth
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelPositive
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelWeakEarlier
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer

/-!
# Completion of the original kernel contract in the inner-product model lane

Every field concerns the same original density. Existence and uniqueness use
the original local metric hypothesis, with the construction's inner-product
model and tangent-bundle separation assumptions kept explicit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving

section General
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- The full original kernel contract entails the actual classical core;
no extra coefficient regularity or construction assumptions are needed. -/
theorem IsEvolvingHeatKernel.classicalCore
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) : IsClassicalHeatKernelCore g a b K := by
  refine ⟨?_, ?_, fun s t has hst htb x y => (hK.positive s t has hst htb x y).le,
    hK.forward, hK.integrableEarlier, hK.integrableLater, hK.mass, hK.composition,
    hK.solvesContinuousData, hK.uniqueContinuousData, hK.uniformInitial⟩
  · intro s t has hst htb
    exact hK.smooth.contMDiffOn.continuousOn.comp_continuous
      (f := fun p : M × M => ((t, p.2), (s, p.1)))
      ((continuous_const.prodMk continuous_snd).prodMk (continuous_const.prodMk continuous_fst))
      (fun _ => ⟨has, hst, htb⟩)
  · intro s t has hst htb y
    have hm : ContMDiff I ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
        (fun x : M => ((t, x), (s, y))) :=
      (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
    exact contMDiffOn_univ.mp (hK.smooth.contMDiffOn.comp hm.contMDiffOn
      (fun _ _ => ⟨has, hst, htb⟩))

/-- Full original kernels are uniquely determined on their genuine domain,
without asserting equality at irrelevant off-domain total-function values. -/
theorem IsEvolvingHeatKernel.unique
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K L : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hL : IsEvolvingHeatKernel g a b L) :
    EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a b) :=
  hK.classicalCore.unique hL.classicalCore
end General

section InnerProduct
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] [ConnectedSpace M]

/-- Every original classical core satisfies every field of the original
kernel contract on a connected closed manifold in the inner-product model lane. -/
theorem IsClassicalHeatKernelCore.isEvolvingHeatKernel
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    IsEvolvingHeatKernel g a b K := by
  exact ⟨hK.kernelSmoothOn hg, hK.positive hg, hK.forward, hK.adjoint hg,
    hK.integrableEarlier, hK.integrableLater, hK.mass, hK.composition,
    hK.solvesContinuousData, hK.uniqueContinuousData, hK.smoothPositiveTimeData hg,
    hK.uniformInitial, hK.smoothInitial hg, fun _ ht => hK.weakEarlier hg ht,
    fun _ hs => hK.weakLater hg hs⟩

/-- The original complete evolving-kernel conclusion is constructed from
only the original local metric hypothesis in the explicitly stated
inner-product model lane. General normed-model transport is not asserted. -/
theorem compactEvolvingHeatKernelConclusion_innerProduct
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) : CompactEvolvingHeatKernelConclusion g a b := by
  obtain ⟨K, hK, _⟩ := exists_classicalHeatKernelCore g hab.le hg
  have hfull := hK.isEvolvingHeatKernel hg
  exact ⟨K, hfull, fun _ hL => hfull.unique hL⟩
end InnerProduct

end RicciFlow.Analysis.Heat.Evolving
