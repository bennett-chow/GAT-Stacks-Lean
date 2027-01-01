/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianReduction
import RicciFlow.Topology.MetricSpace.RealExtension
/-! # Gaussian regularization transferred by exact isometric kernel maps -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace Bamler.MetricFlow
/-- Exact row maps through an isometry transfer the positive-parameter Gaussian law.
The source map need only be nonexpanding. The lifted target need not be complete,
and neither a Markov hypothesis on the supplied kernel nor surjectivity is required. -/
theorem restrictedGaussianLaw_of_isometric_kernel_map
    {J : Set ℝ} (G : MetricFlow J) (S T : J) (hST : S < T)
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
    (i : X → G.Slice S) (hi : Isometry i)
    (e : Y → G.Slice T) (he : LipschitzWith 1 e)
    (κ : Kernel Y X)
    (hmap : ∀ y, (κ y).map i = G.kernel S T hST.le (e y))
    (τ : ℝ≥0) (hτ : 0 < τ) (φ : X → ℝ) (hφ : LipschitzWith (NNReal.sqrt τ)⁻¹ φ) :
    ∃ g : Y → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((T : ℝ) - S) + τ))⁻¹ g ∧
      ∀ y, (∫ x, gaussianProfile (φ x) ∂κ y) = gaussianProfile (g y) := by
  obtain ⟨ψ, hψ, hψi⟩ := hφ.exists_extension_along_isometry i hi
  obtain ⟨g, hg, hgeq⟩ := G.restrictedGaussianLaw S T hST τ hτ ψ hψ
  refine ⟨g ∘ e, ?_, ?_⟩
  · simpa only [mul_one] using hg.comp he
  · intro y
    have hh := hgeq (e y)
    have hm : Measurable (fun z : G.Slice S => gaussianProfile (ψ z)) :=
      continuous_gaussianProfile.measurable.comp hψ.continuous.measurable
    rw [← hmap y, integral_map hi.continuous.measurable.aemeasurable
      hm.aestronglyMeasurable] at hh
    simpa only [hψi, Function.comp_def] using hh
end Bamler.MetricFlow
