/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.AdjoinTerminalEndpoint
/-! # The full Gaussian law for simultaneously approximated new terminal kernels -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow.PastKernelLimit
/-- The actual terminal flow upgrades positive-parameter regularization to the
full measurable-data law, including zero parameter and the constant alternative.
No concentration or nonemptiness assumption is needed. -/
theorem gaussian_regularization
    {I : Set ℝ} {F : MetricFlow.{u} I} {a : ℝ}
    {X : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (K : PastKernelLimit F a X) (S : {s : I // (s : ℝ) < a})
    (τ : ℝ≥0) (u : F.Slice S.1 → ℝ)
    (hu : Measurable u) (hb : ∀ y, u y ∈ Icc (0 : ℝ) 1)
    (hinit : 0 < τ → ∃ f : F.Slice S.1 → ℝ,
      LipschitzWith (NNReal.sqrt τ)⁻¹ f ∧ ∀ y, u y = gaussianProfile (f y)) :
    (∃ c : ℝ, ∀ x, (∫ y, u y ∂K.kernel S x) = c) ∨
    ∃ f : X → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal (a - S.1) + τ))⁻¹ f ∧
      ∀ x, (∫ y, u y ∂K.kernel S x) = gaussianProfile (f x) := by
  obtain ⟨G, _, e₀, e, hmap, _⟩ := K.exists_terminal_endpoint_flow
  let s : ({a} ∪ (I ∩ Iio a) : Set ℝ) := ⟨S.1, Or.inr ⟨S.1.property, S.property⟩⟩
  let t : ({a} ∪ (I ∩ Iio a) : Set ℝ) := ⟨a, Or.inl rfl⟩
  let u' : G.Slice s → ℝ := u ∘ (e S).symm
  have hu' : Measurable u' := hu.comp (e S).symm.continuous.measurable
  have hint (x : X) :
      (∫ z, u' z ∂G.kernel s t S.property.le (e₀ x)) = ∫ y, u y ∂K.kernel S x := by
    rw [← hmap S x, integral_map (e S).continuous.measurable.aemeasurable
      hu'.aestronglyMeasurable]
    simp only [u', Function.comp_apply, IsometryEquiv.symm_apply_apply]
  have hinit' : 0 < τ → ∃ f : G.Slice s → ℝ,
      LipschitzWith (NNReal.sqrt τ)⁻¹ f ∧ ∀ y, u' y = gaussianProfile (f y) := by
    intro hτ
    obtain ⟨f, hf, heq⟩ := hinit hτ
    refine ⟨f ∘ (e S).symm, ?_, fun y => heq _⟩
    simpa only [mul_one] using hf.comp (e S).symm.isometry.lipschitzWith
  rcases G.gaussian_regularization s t S.property τ u' hu' (fun y => hb _) hinit' with
    hc | hgauss
  · obtain ⟨c, hc⟩ := hc
    exact Or.inl ⟨c, fun x => (hint x).symm.trans (hc (e₀ x))⟩
  · obtain ⟨f, hf, heq⟩ := hgauss
    refine Or.inr ⟨f ∘ e₀, ?_, fun x => (hint x).symm.trans (heq (e₀ x))⟩
    simpa only [mul_one] using hf.comp e₀.isometry.lipschitzWith
end Bamler.MetricFlow.PastKernelLimit
