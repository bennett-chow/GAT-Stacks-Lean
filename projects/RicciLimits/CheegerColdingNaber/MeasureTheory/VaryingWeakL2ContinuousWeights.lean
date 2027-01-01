/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingContinuousCoefficientTests
import CheegerColdingNaber.Topology.UniformSpace.VaryingProperComposition

/-! Moving coordinate weights preserve scalar weak L2 limits. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace MeasureTheory

/-- Uniform convergence of coordinate maps into a proper metric space lets
any continuous coordinate weight pass through bounded scalar weak L2 tests. -/
theorem tendsto_integral_continuous_coordinate_weights
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (μs : ∀ i, ProbabilityMeasure (X i))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (e : ∀ i, C(X i, Z))
    {V : Type*} [MetricSpace V] [ProperSpace V] (v₀ : V)
    (q : ∀ i, C(X i, V)) (F : C(Z, V))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x, dist (q i x) (F (e i x)) < ε)
    (b : ∀ i, Lp ℝ 2 (μs i : Measure (X i)))
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (j : Y → Z) (f : Lp ℝ 2 μ)
    {B : ℝ} (hb : ∀ᶠ i in atTop, ‖b i‖ ≤ B)
    (htests : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ y, f y * T (j y) ∂μ)))
    (ψ : V → ℝ) (hψ : Continuous ψ) :
    Tendsto (fun i => ∫ x, b i x * ψ (q i x) ∂(μs i : Measure (X i)))
      atTop (𝓝 (∫ y, f y * ψ (F (j y)) ∂μ)) := by
  let D : C(Z, ℝ) := ⟨fun z => dist (F z) v₀, F.continuous.dist continuous_const⟩
  have hbound : ∀ i x, dist (F (e i x)) v₀ ≤ ‖D‖ := by
    intro i x
    have hh := D.norm_coe_le_norm (e i x)
    change ‖dist (F (e i x)) v₀‖ ≤ ‖D‖ at hh
    simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hh
  have ha := Filter.eventually_uniformly_close_comp_of_bounded_range
    (fun i x => q i x) (fun i x => F (e i x)) v₀ hbound hclose hψ
  have hE : Tendsto (fun i => ∫ x : X i, ((1 : ℝ) - 1) ^ 2
      ∂(μs i : Measure (X i))) atTop (𝓝 0) := by simp
  have hh := tendsto_integral_continuous_coefficients_of_scalar_tests μs e
    (fun i => ⟨ψ ∘ q i, hψ.comp (q i).continuous⟩)
    (fun i => ContinuousMap.const (X i) 1) ⟨ψ ∘ F, hψ.comp F.continuous⟩ 1
    (by simpa only [Real.dist_eq, ContinuousMap.coe_mk, Function.comp_apply] using! ha)
    hE b μ j f hb htests
  simpa only [ContinuousMap.coe_mk, Function.comp_apply, ContinuousMap.const_apply,
    mul_one, one_mul] using hh
end MeasureTheory
