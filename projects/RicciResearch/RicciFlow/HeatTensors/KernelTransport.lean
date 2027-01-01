/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.WassersteinForm
import RicciFlow.Geometry.Operator.L2Transport

/-! # Least kinetic energy for the actual conjugate heat measure -/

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

/-- The constructed gradient is an admissible L2 velocity for the source variation. -/
theorem kernelPotential_L2_admissible (x : M) (v : TangentSpace I x) :
    IsSquareIntegrableTangentField (g s) (conjugateKernelMeasure g K t x s)
      (gradFun (g s) (kernelPotential hK has hst htb hg hSR x v)) ∧
    ∀ h : C^∞⟮I, M; ℝ⟯,
      (∫ y, (g s).inner y (gradFun (g s) h y)
        (gradFun (g s) (kernelPotential hK has hst htb hg hSR x v) y)
          ∂conjugateKernelMeasure g K t x s) =
        ∫ y, h y * kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s := by
  rw [← weightedVolume_kernelLogWeight hK has hst htb x]
  refine ⟨squareIntegrable_grad (g s) _ _, fun h => ?_⟩
  exact (weightedPoisson_gradient_admissible (g s) _ _ _
    (positiveWeightedLaplacian_kernelPotential hK has hst htb hg hSR x v) h).2

/-- Pythagoras for every intrinsic square-integrable weak velocity. -/
theorem kernelPotential_L2_pythagoras (x : M) (v : TangentSpace I x)
    (Z : ∀ y : M, TangentSpace I y)
    (hZ : IsSquareIntegrableTangentField (g s) (conjugateKernelMeasure g K t x s) Z)
    (hweak : ∀ h : C^∞⟮I, M; ℝ⟯,
      (∫ y, (g s).inner y (gradFun (g s) h y) (Z y) ∂conjugateKernelMeasure g K t x s) =
        ∫ y, h y * kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s) :
    (∫ y, (g s).inner y (Z y) (Z y) ∂conjugateKernelMeasure g K t x s) =
      kernelWassersteinForm hK has hst htb hg hSR x v v +
      ∫ y, (g s).inner y
        (Z y - gradFun (g s) (kernelPotential hK has hst htb hg hSR x v) y)
        (Z y - gradFun (g s) (kernelPotential hK has hst htb hg hSR x v) y)
          ∂conjugateKernelMeasure g K t x s := by
  apply kernelPotential_energy_pythagoras hK has hst htb hg hSR x v Z hZ.2
  intro h
  refine ⟨?_, hweak h⟩
  rw [← weightedVolume_kernelLogWeight hK has hst htb x] at hZ ⊢
  exact integrable_inner_grad_of_squareIntegrable (g s) _ Z hZ h

/-- The actual heat potential uniquely minimizes kinetic energy, modulo
almost-everywhere equality, among all L2 velocities realizing the source score. -/
theorem kernelPotential_L2_energy_minimizer (x : M) (v : TangentSpace I x)
    (Z : ∀ y : M, TangentSpace I y)
    (hZ : IsSquareIntegrableTangentField (g s) (conjugateKernelMeasure g K t x s) Z)
    (hweak : ∀ h : C^∞⟮I, M; ℝ⟯,
      (∫ y, (g s).inner y (gradFun (g s) h y) (Z y) ∂conjugateKernelMeasure g K t x s) =
        ∫ y, h y * kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s) :
    kernelWassersteinForm hK has hst htb hg hSR x v v ≤
      (∫ y, (g s).inner y (Z y) (Z y) ∂conjugateKernelMeasure g K t x s) ∧
    ((∫ y, (g s).inner y (Z y) (Z y) ∂conjugateKernelMeasure g K t x s) =
      kernelWassersteinForm hK has hst htb hg hSR x v v ↔
        ∀ᵐ y ∂conjugateKernelMeasure g K t x s,
          Z y = gradFun (g s) (kernelPotential hK has hst htb hg hSR x v) y) := by
  rw [kernelWassersteinForm_apply]
  rw [← weightedVolume_kernelLogWeight hK has hst htb x] at hZ hweak ⊢
  exact weightedPoisson_L2_energy_minimizer (g s) _ _ _
    (positiveWeightedLaplacian_kernelPotential hK has hst htb hg hSR x v) Z hZ hweak

end RicciFlow.HeatTensors
