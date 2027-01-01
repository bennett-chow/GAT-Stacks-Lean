/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingL2ConstantCoefficientTests
import CheegerColdingNaber.MeasureTheory.L2Norm
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Actual continuous coefficient tests follow from scalar weak convergence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace MeasureTheory

/-- A uniformly convergent continuous weight and a continuous coefficient
converging in mean square to any constant preserve actual scalar weak tests. -/
theorem tendsto_integral_continuous_coefficients_of_scalar_tests
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (μs : ∀ i, ProbabilityMeasure (X i))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (e : ∀ i, C(X i, Z))
    (a E : ∀ i, C(X i, ℝ)) (A : C(Z, ℝ)) (c : ℝ)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, |a i x - A (e i x)| < ε)
    (hE : Tendsto (fun i => ∫ x, (E i x - c) ^ 2 ∂(μs i : Measure (X i)))
      atTop (𝓝 0))
    (b : ∀ i, Lp ℝ 2 (μs i : Measure (X i)))
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (j : Y → Z) (f : Lp ℝ 2 μ)
    {B : ℝ} (hb : ∀ᶠ i in atTop, ‖b i‖ ≤ B)
    (htests : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) :
    Tendsto (fun i => ∫ x, b i x * (a i x * E i x) ∂(μs i : Measure (X i)))
      atTop (𝓝 (c * ∫ y, f y * A (j y) ∂μ)) := by
  let aL (i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (a i)
  let tL (i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (A.comp (e i))
  let eL (i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (E i)
  let wL (i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (a i * E i)
  let cL (i : ℕ) : Lp ℝ 2 (μs i : Measure (X i)) :=
    (memLp_const c).toLp (fun _ : X i => c)
  have haL : ∀ᶠ i in atTop, ∀ᵐ x ∂(μs i : Measure (X i)), |aL i x| ≤ ‖A‖ + 1 := by
    filter_upwards [ha 1 zero_lt_one] with i hi
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
      (𝕜 := ℝ) (a i)] with x hx
    change aL i x = a i x at hx
    rw [hx]
    have hh := abs_sub_abs_le_abs_sub (a i x) (A (e i x))
    have ht : |A (e i x)| ≤ ‖A‖ := by
      simpa only [Real.norm_eq_abs] using A.norm_coe_le_norm (e i x)
    linarith [hi x]
  have hat : Tendsto (fun i => ‖aL i - tL i‖) atTop (𝓝 0) := by
    apply Lp.tendsto_norm_sub_zero_of_uniform_ae μs aL tL
    intro ε hε
    filter_upwards [ha ε hε] with i hi
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
      (𝕜 := ℝ) (a i), ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
      (𝕜 := ℝ) (A.comp (e i))] with x hx hy
    change aL i x = a i x at hx
    change tL i x = A (e i x) at hy
    rw [hx, hy]
    exact hi x
  have hesq (i : ℕ) : ‖eL i - cL i‖ ^ 2 =
      ∫ x, (E i x - c) ^ 2 ∂(μs i : Measure (X i)) := by
    rw [Lp.norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (eL i) (cL i),
      ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i)) (𝕜 := ℝ) (E i),
      (memLp_const c : MemLp (fun _ : X i => c) 2 (μs i : Measure (X i))).coeFn_toLp]
      with x hx hy hz
    change eL i x = E i x at hy
    change cL i x = c at hz
    simp only [hx, Pi.sub_apply, hy, hz]
  have heL : Tendsto (fun i => ‖eL i - cL i‖) atTop (𝓝 0) := by
    have hh : Tendsto (fun i => ‖eL i - cL i‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [hesq] using hE
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hh
  have hwL (i : ℕ) : wL i =ᵐ[(μs i : Measure (X i))] fun x => aL i x * eL i x := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
      (𝕜 := ℝ) (a i * E i), ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
      (𝕜 := ℝ) (a i), ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
      (𝕜 := ℝ) (E i)] with x hx hy hz
    change wL i x = a i x * E i x at hx
    change aL i x = a i x at hy
    change eL i x = E i x at hz
    simp only [hx, hy, hz]
  have ht : Tendsto (fun i => ∫ x, b i x * tL i x ∂(μs i : Measure (X i)))
      atTop (𝓝 (∫ y, f y * A (j y) ∂μ)) := by
    apply (htests A).congr'
    apply Eventually.of_forall
    intro i
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
      (𝕜 := ℝ) (A.comp (e i))] with x hx
    change tL i x = A (e i x) at hx
    rw [hx]
  have hh := tendsto_integral_mul_of_varying_l2_constant_coefficients
    μs b aL tL eL wL hb haL hwL hat heL ht
  apply hh.congr'
  apply Eventually.of_forall
  intro i
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
    (𝕜 := ℝ) (a i * E i)] with x hx
  change wL i x = a i x * E i x at hx
  rw [hx]
end MeasureTheory
