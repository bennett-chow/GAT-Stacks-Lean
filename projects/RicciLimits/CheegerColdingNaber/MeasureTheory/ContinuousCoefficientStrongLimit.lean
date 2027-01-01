/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingL2ConstantCoefficientTests
import CheegerColdingNaber.MeasureTheory.L2Norm
import CheegerColdingNaber.MeasureTheory.ContinuousTestL2Transport
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Uniform continuous weights preserve mean-square coefficient convergence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace MeasureTheory

/-- A uniformly convergent continuous weight times an actual continuous
coefficient converging in mean square to a constant converges strongly in
canonical L2 to the corresponding transported weighted constant. -/
theorem tendsto_norm_continuous_product_sub
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (μs : ∀ i, ProbabilityMeasure (X i))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (e : ∀ i, C(X i, Z))
    (a E : ∀ i, C(X i, ℝ)) (A : C(Z, ℝ)) (c : ℝ)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, |a i x - A (e i x)| < ε)
    (hE : Tendsto (fun i => ∫ x, (E i x - c) ^ 2 ∂(μs i : Measure (X i)))
      atTop (𝓝 0))
    : Tendsto (fun i => ‖ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (a i * E i) -
        c • ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (A.comp (e i))‖)
      atTop (𝓝 0) := by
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
  have hWa : Tendsto (fun i => ‖wL i - c • aL i‖) atTop (𝓝 0) := by
    apply Lp.tendsto_norm_mul_sub_zero (fun i => (μs i : Measure (X i)))
      eL cL wL (fun i => c • aL i) (fun i => aL i) haL hwL _ heL
    intro i
    filter_upwards [Lp.coeFn_smul c (aL i),
      (memLp_const c : MemLp (fun _ : X i => c) 2 (μs i : Measure (X i))).coeFn_toLp]
        with x hx hy
    change cL i x = c at hy
    simp only [hx, Pi.smul_apply, smul_eq_mul, hy, mul_comm]
  have hcat : Tendsto (fun i => ‖c • aL i - c • tL i‖) atTop (𝓝 0) := by
    simpa only [← smul_sub, norm_smul, mul_zero] using hat.const_mul ‖c‖
  apply squeeze_zero (fun i => norm_nonneg _) _
    (by simpa only [add_zero] using hWa.add hcat)
  intro i
  simpa only [dist_eq_norm] using dist_triangle (wL i) (c • aL i) (c • tL i)

/-- The same strong product convergence expressed by actual squared-error
integrals on the varying source probabilities. -/
theorem tendsto_integral_sq_continuous_product_sub
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (μs : ∀ i, ProbabilityMeasure (X i))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (e : ∀ i, C(X i, Z))
    (a E : ∀ i, C(X i, ℝ)) (A : C(Z, ℝ)) (c : ℝ)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, |a i x - A (e i x)| < ε)
    (hE : Tendsto (fun i => ∫ x, (E i x - c) ^ 2 ∂(μs i : Measure (X i)))
      atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, (a i x * E i x - c * A (e i x)) ^ 2
      ∂(μs i : Measure (X i))) atTop (𝓝 0) := by
  have hh := (tendsto_norm_continuous_product_sub μs e a E A c ha hE).pow 2
  have heq (i : ℕ) :
      ‖ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (a i * E i) -
        c • ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (A.comp (e i))‖ ^ 2 =
      ∫ x, (a i x * E i x - c * A (e i x)) ^ 2 ∂(μs i : Measure (X i)) := by
    rw [← map_smul, ← map_sub, norm_sq_continuous_toLp_eq_integral]
    rfl
  simpa only [heq, zero_pow (by decide : 2 ≠ 0)] using hh
end MeasureTheory
