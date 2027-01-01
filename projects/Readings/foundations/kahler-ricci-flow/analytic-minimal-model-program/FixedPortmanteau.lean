/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # The open-set criterion at any common finite total mass -/

open Filter Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Normalize to a probability measure, use the open-set criterion and
scale back. If the common mass vanishes all the measures are zero. -/
theorem tendsto_lintegral_of_fixed_mass_of_isOpen {μ : Measure X} {ν : ℕ → Measure X}
    (finite : μ univ ≠ ∞) (same : ∀ n, ν n univ = μ univ)
    (lower : ∀ G, IsOpen G → μ G ≤ liminf (fun n => ν n G) atTop)
    (f : X →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ x, f x ∂ν n) atTop (𝓝 (∫⁻ x, f x ∂μ)) := by
  by_cases zero : μ univ = 0
  · have zv : ∀ n, ν n = 0 := fun n => Measure.measure_univ_eq_zero.mp ((same n).trans zero)
    simp [zv, Measure.measure_univ_eq_zero.mp zero]
  let a := μ univ
  have norm (ρ : Measure X) (hρ : ρ univ = a) :
      IsProbabilityMeasure (a⁻¹ • ρ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, hρ]
    exact ENNReal.inv_mul_cancel zero finite
  let p : ProbabilityMeasure X := ⟨a⁻¹ • μ, norm μ rfl⟩
  let q : ℕ → ProbabilityMeasure X := fun n => ⟨a⁻¹ • ν n, norm _ (same n)⟩
  have weak : Tendsto q atTop (𝓝 p) := by
    refine tendsto_of_forall_isOpen_le_liminf_nat' fun G hg => ?_
    change (a⁻¹ • μ) G ≤ liminf (fun n => (a⁻¹ • ν n) G) atTop
    simp only [Measure.smul_apply, smul_eq_mul]
    refine (mul_le_mul_right (lower G hg) a⁻¹).trans ?_
    have lim := ENNReal.le_liminf_mul (u := fun _ : ℕ => a⁻¹)
      (v := fun n => ν n G) (f := atTop)
    simpa only [liminf_const, Pi.mul_def] using lim
  have test := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp weak f
  have back := ENNReal.Tendsto.const_mul test (Or.inr finite)
  have cancel (ρ : Measure X) :
      a * (∫⁻ x, f x ∂(a⁻¹ • ρ)) = ∫⁻ x, f x ∂ρ := by
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel zero finite,
      one_mul]
  change Tendsto (fun n => a * ∫⁻ x, f x ∂(a⁻¹ • ν n)) atTop
    (𝓝 (a * ∫⁻ x, f x ∂(a⁻¹ • μ))) at back
  simpa only [cancel] using back

end MeasureTheory
