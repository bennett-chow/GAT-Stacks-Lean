/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCore

/-!
# The full actual evolving kernel with a scalar potential

One density supplies the exact classical core, strict positivity, joint local
extensions, the actual adjoint equation, both smooth-data laws and both weak
traces. General potentials do not carry a mass-one field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All genuine general-potential kernel conclusions for one actual density.
The forward operator is Delta-Q and the adjoint time derivative is
-Delta-volumeRate+Q, with actual Riemannian slice measures throughout. -/
structure IsEvolvingPotentialKernel (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (a b : ℝ) (K : KernelFunction M) : Prop
    extends IsClassicalPotentialKernelCore g Q a b K where
  /-- Genuine simultaneous local extensions through both outer time faces. -/
  smooth : KernelSmoothOn (I := I) K a b
  /-- Strict positivity at every genuine positive gap. -/
  positive : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y, 0 < K x t y s
  /-- Actual earlier-time derivative, including the oldest face. -/
  adjoint : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y,
    HasDerivWithinAt (fun r => K x t y r)
      (-sliceLaplacian g s (fun z => K x t z s) y -
        volumeRateWithin g a b s y * K x t y s + Q s y * K x t y s) (Icc a t) s
  /-- Continuous initial data become jointly smooth at positive times. -/
  smoothPositiveTimeData : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution g K s φ)) (Ioc s b ×ˢ univ)
  /-- Smooth initial data are jointly smooth through both time faces. -/
  smoothInitial : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ φ →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution g K s φ)) (Icc s b ×ˢ univ)
  /-- Genuine weak convergence in the original earlier slice measure. -/
  weakEarlier : ∀ t ∈ Ioc a b, ∀ x, ∀ φ : M → ℝ, Continuous φ →
    Tendsto (fun s => ∫ y, K x t y s * φ y ∂sliceVolume g s)
      (𝓝[Ico a t] t) (𝓝 (φ x))
  /-- Genuine weak convergence in the original later slice measure. -/
  weakLater : ∀ s ∈ Ico a b, ∀ y, ∀ φ : M → ℝ, Continuous φ →
    Tendsto (fun t => ∫ x, K x t y s * φ x ∂sliceVolume g t)
      (𝓝[Ioc s b] s) (𝓝 (φ y))

/-- Full potential kernels are unique on their actual positive-gap domain. -/
theorem IsEvolvingPotentialKernel.unique
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ}
    {a b : ℝ} {K L : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hL : IsEvolvingPotentialKernel g Q a b L) :
    EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a b) :=
  hK.toIsClassicalPotentialKernelCore.unique hL.toIsClassicalPotentialKernelCore

end RicciFlow.Analysis.Heat.Evolving
