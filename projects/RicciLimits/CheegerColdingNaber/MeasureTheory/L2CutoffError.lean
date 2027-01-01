/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.L2SquareIntegral

/-! Actual L2 error of cutoffs that change functions only on small-mass collars. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory.Lp

/-- A cutoff between zero and one changes an actual L2 class by at most its
squared mass on the measurable region where the cutoff can differ from one. -/
theorem norm_cutoff_sub_sq_le_collar
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v : Lp ℝ 2 μ) {χ : X → ℝ} {S : Set X} (hS : MeasurableSet S)
    (hv : v =ᵐ[μ] fun x => χ x * u x)
    (hχ : ∀ᵐ x ∂μ, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ᵐ x ∂μ, x ∉ S → χ x = 1) :
    ‖v - u‖ ^ 2 ≤ ∫ x in S, (u x) ^ 2 ∂μ := by
  rw [norm_sq_eq_integral_sq, ← integral_indicator hS]
  apply integral_mono_ae (Lp.memLp (v - u)).integrable_sq
    ((Lp.memLp u).integrable_sq.indicator hS)
  filter_upwards [Lp.coeFn_sub v u, hv, hχ, hone] with x hx hvx hχx honex
  rw [hx, Pi.sub_apply, hvx]
  by_cases hxs : x ∈ S
  · rw [indicator_of_mem hxs]
    have hs : (χ x - 1) ^ 2 ≤ 1 := by nlinarith [hχx.1, hχx.2]
    calc
      (χ x * u x - u x) ^ 2 = (χ x - 1) ^ 2 * (u x) ^ 2 := by ring
      _ ≤ 1 * (u x) ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = _ := one_mul _
  · rw [indicator_of_notMem hxs, honex hxs, one_mul, sub_self, zero_pow (by decide)]

/-- Vanishing actual collar mass makes the canonical source cutoff error
converge strongly to zero, even when the source spaces and measures vary. -/
theorem tendsto_norm_cutoff_sub_zero_of_collar
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    (u v : ∀ i, Lp ℝ 2 (μ i)) (χ : ∀ i, X i → ℝ) (S : ∀ i, Set (X i))
    (hS : ∀ i, MeasurableSet (S i))
    (hv : ∀ i, v i =ᵐ[μ i] fun x => χ i x * u i x)
    (hχ : ∀ i, ∀ᵐ x ∂μ i, χ i x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ i, ∀ᵐ x ∂μ i, x ∉ S i → χ i x = 1)
    (hmass : Tendsto (fun i => ∫ x in S i, (u i x) ^ 2 ∂μ i) atTop (𝓝 0)) :
    Tendsto (fun i => ‖v i - u i‖) atTop (𝓝 0) := by
  have hs : Tendsto (fun i => ‖v i - u i‖ ^ 2) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun i => sq_nonneg _) (fun i =>
      norm_cutoff_sub_sq_le_collar (u i) (v i) (hS i) (hv i) (hχ i) (hone i)) hmass
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hs
end MeasureTheory.Lp
