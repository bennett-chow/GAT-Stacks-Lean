/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Monotone unit-interval tests against one actual integrable density -/

open MeasureTheory Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A measurable unit-interval test times an integrable density is integrable,
without requiring the ambient measure to be finite. -/
theorem integrable_density_mul_unit_test {u h : X → ℝ}
    (hu : Integrable u μ) (hh : AEStronglyMeasurable h μ)
    (hbound : ∀ᵐ x ∂μ, h x ∈ Icc 0 1) :
    Integrable (fun x => u x * h x) μ := by
  apply hu.norm.mono' (hu.aestronglyMeasurable.mul hh)
  filter_upwards [hbound] with x hx
  change ‖u x * h x‖ ≤ ‖u x‖
  rw [norm_mul, Real.norm_of_nonneg hx.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hx.2

/-- The actual integrals of increasing unit-interval tests converge increasingly
to the mass of the same density. No mass-one premise is used. -/
theorem integral_monotone_unit_tests {u : X → ℝ} (hu : Integrable u μ)
    (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) {h : ℕ → X → ℝ}
    (hh : ∀ n, AEStronglyMeasurable (h n) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, h n x ∈ Icc 0 1)
    (hmono : ∀ᵐ x ∂μ, Monotone (fun n => h n x))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => h n x) atTop (𝓝 1)) :
    (∀ n, Integrable (fun x => u x * h n x) μ) ∧
    (∀ n, 0 ≤ ∫ x, u x * h n x ∂μ) ∧
    (∀ n, (∫ x, u x * h n x ∂μ) ≤ ∫ x, u x ∂μ) ∧
    Monotone (fun n => ∫ x, u x * h n x ∂μ) ∧
    Tendsto (fun n => ∫ x, u x * h n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
  have hi n := integrable_density_mul_unit_test hu (hh n) (hbound n)
  refine ⟨hi, ?_, ?_, ?_, ?_⟩
  · intro n
    apply integral_nonneg_of_ae
    filter_upwards [hu0, hbound n] with x hx hhx
    exact mul_nonneg hx hhx.1
  · intro n
    apply integral_mono_ae (hi n) hu
    filter_upwards [hu0, hbound n] with x hx hhx
    exact mul_le_of_le_one_right hx hhx.2
  · intro n m hnm
    apply integral_mono_ae (hi n) (hi m)
    filter_upwards [hu0, hmono] with x hx hm
    exact mul_le_mul_of_nonneg_left (hm hnm) hx
  · apply tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
      (fun n => (hi n).aestronglyMeasurable) hu.norm
    · intro n
      filter_upwards [hbound n] with x hx
      rw [norm_mul, Real.norm_of_nonneg hx.1]
      exact mul_le_of_le_one_right (norm_nonneg _) hx.2
    · filter_upwards [hlim] with x hx
      simpa only [mul_one] using tendsto_const_nhds.mul hx
end RicciFlow.Analysis.Integration.Measure
