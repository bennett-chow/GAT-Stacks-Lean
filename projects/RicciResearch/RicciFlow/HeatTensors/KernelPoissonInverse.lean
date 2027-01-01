/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelSmoothPoisson
import RicciFlow.Geometry.Operator.WeightedPoissonMap

/-! # The normalized heat-weighted inverse and the linear transport potential -/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator RicciFlow.Bamler.Score
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)

/-- The actual positive weighted Laplacian is a linear equivalence on the
smooth functions with zero heat mean. Surjectivity is constructed analytically. -/
def kernelPoissonEquiv (x : M) :
    smoothWeightedMeanZero (g s) (kernelLogWeight hK has hst htb x) ≃ₗ[ℝ]
      smoothWeightedMeanZero (g s) (kernelLogWeight hK has hst htb x) := by
  let f := kernelLogWeight hK has hst htb x
  let : IsProbabilityMeasure (weightedVolume (g s) f) := by
    dsimp only [f]
    rw [weightedVolume_kernelLogWeight]
    exact hK.isProbabilityMeasure_conjugate has hst.le htb x
  apply LinearEquiv.ofBijective (normalizedWeightedLaplacian (g s) f)
  refine ⟨normalizedWeightedLaplacian_injective (g s) f, ?_⟩
  intro h
  obtain ⟨u, hu, _⟩ := existsUnique_kernelPoissonSmooth hK has hst htb hg hSR x h.val h.property
  refine ⟨⟨u, hu.1⟩, ?_⟩
  apply Subtype.ext
  ext y
  exact hu.2 y

/-- The equivalence is the stated geometric operator, including its sign. -/
theorem kernelPoissonEquiv_apply (x : M)
    (u : smoothWeightedMeanZero (g s) (kernelLogWeight hK has hst htb x)) (y : M) :
    (kernelPoissonEquiv hK has hst htb hg hSR x u).val y =
      positiveWeightedLaplacian (g s) (kernelLogWeight hK has hst htb x) u.val y := rfl

/-- The normalized inverse on smooth mean-zero data. Its linearity is bundled. -/
def kernelPoissonInverse (x : M) :
    smoothWeightedMeanZero (g s) (kernelLogWeight hK has hst htb x) ≃ₗ[ℝ]
      smoothWeightedMeanZero (g s) (kernelLogWeight hK has hst htb x) :=
  (kernelPoissonEquiv hK has hst htb hg hSR x).symm

/-- Applying the geometric operator after the constructed inverse returns the datum. -/
theorem positiveWeightedLaplacian_kernelPoissonInverse (x : M)
    (h : smoothWeightedMeanZero (g s) (kernelLogWeight hK has hst htb x)) (y : M) :
    positiveWeightedLaplacian (g s) (kernelLogWeight hK has hst htb x)
      (kernelPoissonInverse hK has hst htb hg hSR x h).val y = h.val y := by
  change (kernelPoissonEquiv hK has hst htb hg hSR x
    ((kernelPoissonEquiv hK has hst htb hg hSR x).symm h)).val y = h.val y
  rw [LinearEquiv.apply_symm_apply]

/-- The inverse also returns every normalized function from its actual Laplacian. -/
theorem kernelPoissonInverse_laplacian (x : M)
    (u : smoothWeightedMeanZero (g s) (kernelLogWeight hK has hst htb x)) :
    kernelPoissonInverse hK has hst htb hg hSR x
      (normalizedWeightedLaplacian (g s) (kernelLogWeight hK has hst htb x) u) = u :=
  (kernelPoissonEquiv hK has hst htb hg hSR x).symm_apply_apply u

/-- The actual logarithmic source score, with its mean-zero property and linear dependence. -/
def kernelScoreMeanZero (x : M) : TangentSpace I x →ₗ[ℝ]
    smoothWeightedMeanZero (g s) (kernelLogWeight hK has hst htb x) where
  toFun v := ⟨⟨kernelScore K t s x v, kernelScore_contMDiff hK has hst htb x v⟩,
    kernelScore_weighted_centered hK has hst htb x v⟩
  map_add' v w := by
    apply Subtype.ext
    ext y
    exact kernelScore_add K t s x v w y
  map_smul' c v := by
    apply Subtype.ext
    ext y
    exact kernelScore_smul K t s x c v y

/-- The normalized transport potential, linear in the source tangent vector. -/
def kernelPotential (x : M) : TangentSpace I x →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  (smoothWeightedMeanZero (g s) (kernelLogWeight hK has hst htb x)).subtype.comp
    ((kernelPoissonInverse hK has hst htb hg hSR x).toLinearMap.comp
      (kernelScoreMeanZero hK has hst htb x))

/-- The constructed potential has zero mean for the actual conjugate heat measure. -/
theorem kernelPotential_centered (x : M) (v : TangentSpace I x) :
    (∫ y, kernelPotential hK has hst htb hg hSR x v y
      ∂conjugateKernelMeasure g K t x s) = 0 := by
  rw [← weightedVolume_kernelLogWeight hK has hst htb x]
  exact (kernelPoissonInverse hK has hst htb hg hSR x
    (kernelScoreMeanZero hK has hst htb x v)).property

/-- The actual pointwise Poisson equation for the source score. -/
theorem positiveWeightedLaplacian_kernelPotential (x : M) (v : TangentSpace I x) (y : M) :
    positiveWeightedLaplacian (g s) (kernelLogWeight hK has hst htb x)
      (kernelPotential hK has hst htb hg hSR x v) y = kernelScore K t s x v y :=
  positiveWeightedLaplacian_kernelPoissonInverse hK has hst htb hg hSR x
    (kernelScoreMeanZero hK has hst htb x v) y

/-- The constructed potential realizes differentiation of the heat evolution. -/
theorem kernelPotential_weak (x : M) (v : TangentSpace I x) (h : C^∞⟮I, M; ℝ⟯) :
    (∫ y, (g s).inner y (gradFun (g s) h y)
      (gradFun (g s) (kernelPotential hK has hst htb hg hSR x v) y)
        ∂conjugateKernelMeasure g K t x s) =
      mfderiv I 𝓘(ℝ, ℝ) (kernelEvolution g K s h t) x v :=
  kernel_transport_potential_weak hK has hst htb x v _
    (positiveWeightedLaplacian_kernelPotential hK has hst htb hg hSR x v) h

end RicciFlow.HeatTensors
