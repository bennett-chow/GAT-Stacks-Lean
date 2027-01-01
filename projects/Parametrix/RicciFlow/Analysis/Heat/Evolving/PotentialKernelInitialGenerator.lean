/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelDuality
import RicciFlow.Analysis.Calculus.ClosedIntervalDerivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Exact initial and closed-slab potential generator equations

Smooth initial data retain the actual generator equation at both original
closed faces. No extension as a backward heat solution is required.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For smooth initial data the actual canonical generator is jointly
continuous through the original initial and final slices. -/
theorem IsEvolvingPotentialKernel.smooth_generator_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ContinuousOn (fun p : ℝ × M => laplacianSubPotential (g p.1) (Q p.1)
      (kernelEvolution g K s φ p.1) p.2) (Icc s b ×ˢ univ) := by
  have hsub : Icc s b ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc hs.1 le_rfl) Subset.rfl
  have hgs := (show RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b)
    from hg).contMDiffOn.mono hsub
  have hu := hK.smoothInitial s hs φ hφ
  have hl := contMDiffOn_laplacian_of_joint_metric_within_normed g hgs hu
  exact hl.continuousOn.sub ((hQ.mono hsub).mul hu.continuousOn)

/-- Smooth input gives the genuine one-sided generator equation at every
closed-slab time, without a positive-dimension or connectedness assumption. -/
theorem IsEvolvingPotentialKernel.smooth_evolution_hasDerivWithinAt
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (t : ℝ) (ht : t ∈ Icc s b) (x : M) :
    HasDerivWithinAt (fun r => kernelEvolution g K s φ r x)
      (laplacianSubPotential (g t) (Q t) (kernelEvolution g K s φ t) x) (Icc s b) t := by
  have hu := hK.solvesContinuousData s hs φ hφ.continuous
  have hc : ContinuousOn (fun r => kernelEvolution g K s φ r x) (Icc s b) :=
    hu.continuous.comp (f := fun r : ℝ => (r, x))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨hr, mem_univ x⟩)
  have hA := hK.smooth_generator_continuousOn hg hQ s hs φ hφ
  have hcA : ContinuousOn (fun r => laplacianSubPotential (g r) (Q r)
      (kernelEvolution g K s φ r) x) (Icc s b) :=
    hA.comp (f := fun r : ℝ => (r, x))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨hr, mem_univ x⟩)
  exact RicciFlow.Analysis.Calculus.hasDerivWithinAt_Icc_of_continuous_derivative
    hs.2 hc hcA (fun r hr => hu.equation r hr x) t ht

/-- The genuine initial derivative is precisely the original initial metric
and potential applied to the original smooth input. -/
theorem IsEvolvingPotentialKernel.initial_generator
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (x : M) :
    HasDerivWithinAt (fun r => kernelEvolution g K s φ r x)
      (laplacianSubPotential (g s) (Q s) φ x) (Icc s b) s := by
  have hd := hK.smooth_evolution_hasDerivWithinAt hg hQ s hs φ hφ s ⟨le_rfl, hs.2.le⟩ x
  have he : kernelEvolution g K s φ s = φ := by
    funext y
    simp [kernelEvolution]
  rw [he] at hd
  exact hd

end RicciFlow.Analysis.Heat.Evolving
