/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashBasepoint
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity

/-! # The centered potential mean is the actual Nash entropy difference -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Centering the actual kernel potential at any real anchor yields the
Nash entropy difference, with its sign preserved. -/
theorem integral_centered_kernelPotential_eq_nash_sub
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b)
    (p : M) (W : ℝ) :
    (∫ x, kernelPotential g K t T p x - ((Module.finrank ℝ E : ℝ) / 2 + W)
      ∂conjugateKernelMeasure g K T p t) = pointedNashEntropy g K t T p - W := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K T p t) :=
    hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  have hc := (kernelPotential_contMDiff hK hat htT hTb p).continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := conjugateKernelMeasure g K T p t)
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi (integrable_const _), integral_const,
    pointedNashEntropy_eq_integral_potential hK hat htT hTb p]
  simp only [probReal_univ, one_smul]
  ring

end RicciFlow.Bamler.Entropy
