/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PastKernelGaussian
import RicciFlow.MeasureTheory.WassersteinOne.Isometry
import RicciFlow.MeasureTheory.MetricVariance.Isometry
/-! # Backward kernels with a prescribed isometric target -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v w
namespace Bamler.MetricFlow.PastKernelLimit
/-- Pull back a limiting past kernel to a prescribed isometric copy of its
target. Retain its exact map, contraction, every inherited concentration bound,
and the positive Gaussian law. No completeness or separability of the source
is required; target separability is derived from the slice isometry. -/
theorem exists_kernel_to_isometric_slice
    {I : Set ℝ} {P : MetricFlow.{u} I} {b : ℝ}
    {X : Type v} [MetricSpace X] [MeasurableSpace X]
    (L : PastKernelLimit P b X)
    (S : {s : I // (s : ℝ) < b})
    {Y : Type w} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (j : Y ≃ᵢ P.Slice S.1) :
    ∃ κ : Kernel X Y, ∃ (_ : IsMarkovKernel κ), κ.map j = L.kernel S ∧
      (∀ x y, wassersteinOnePrimal (κ x).toProbabilityMeasure
        (κ y).toProbabilityMeasure ≤ edist x y) ∧
      (∀ (H : ℝ≥0), P.IsHConcentrated H → ∀ x y,
        metricVariance (κ x) (κ y) ≤
          edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * (b - S.1))) ∧
      ∀ τ : ℝ≥0, 0 < τ → ∀ φ : Y → ℝ,
        LipschitzWith (NNReal.sqrt τ)⁻¹ φ →
        ∃ g : X → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal (b - S.1) + τ))⁻¹ g ∧
          ∀ x, (∫ z, gaussianProfile (φ z) ∂κ x) = gaussianProfile (g x) := by
  let : SecondCountableTopology Y := j.toHomeomorph.secondCountableTopology
  let κ := (L.kernel S).map j.symm
  have hκ : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ j.symm.continuous.measurable
  have hm : κ.map j = L.kernel S := by
    change ((L.kernel S).map j.symm).map j = L.kernel S
    rw [← Kernel.map_comp_right _ j.symm.continuous.measurable j.continuous.measurable]
    simpa only [Function.comp_def, IsometryEquiv.apply_symm_apply] using
      Kernel.map_id' (L.kernel S)
  have hp (x : X) : (κ x).toProbabilityMeasure =
      (L.kernel S x).toProbabilityMeasure.map j.symm := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Kernel.map_apply _ j.symm.continuous.measurable x
  refine ⟨κ, hκ, hm, ?_, ?_, ?_⟩
  · intro x y
    rw [hp x, hp y, wassersteinOnePrimal_map_eq _ _ j.symm.isometry]
    simpa only [ENNReal.coe_one, one_mul, WassersteinOne.edist_eq] using L.lipschitz S x y
  · intro H hP x y
    rw [show κ x = (L.kernel S x).map j.symm from
      Kernel.map_apply _ j.symm.continuous.measurable x,
      show κ y = (L.kernel S y).map j.symm from
      Kernel.map_apply _ j.symm.continuous.measurable y,
      metricVariance_map_isometry _ _ j.symm.isometry]
    exact L.concentration hP S x y
  · intro τ hτ φ hφ
    obtain ⟨g, hg, heq⟩ := L.restrictedGaussianLaw S τ hτ
      (φ ∘ j.symm) (by simpa only [mul_one] using hφ.comp j.symm.isometry.lipschitzWith)
    refine ⟨g, hg, fun x => ?_⟩
    rw [show κ x = (L.kernel S x).map j.symm from
      Kernel.map_apply _ j.symm.continuous.measurable x]
    exact (integral_map j.symm.continuous.measurable.aemeasurable
      (continuous_gaussianProfile.comp hφ.continuous).aestronglyMeasurable).trans (heq x)
end Bamler.MetricFlow.PastKernelLimit
