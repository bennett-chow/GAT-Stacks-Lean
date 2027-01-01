/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitSolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Positive increments and total mass

The positive part of a logarithm is bounded above by the density
itself. Apply this before summing the increments. The lower trace
and a bound on the negative part are unnecessary for this estimate.
-/

open Set Filter Real
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : Set (X → ℝ)}
  {m : (X → ℝ) → Measure X} {h : ℝ} {a u : X → ℝ}

/-- A single solution controls the positive part of its increment
in integral by twice the time step times the mass. -/
theorem SolvesExponentialStep.rise (sol : SolvesExponentialStep P m μ h a u)
    (hh : 0 < h) (ia : Integrable a μ) (iu : Integrable u μ) (fin : m u univ ≠ ∞) :
    (∫ x, max (u x - a x) 0 ∂μ) ≤ 2 * h * (m u).real univ := by
  let f := fun x => exp ((u x - a x) / (2 * h))
  have pos : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ => (exp_pos _).le
  have mf : AEStronglyMeasurable f μ :=
    continuous_exp.comp_aestronglyMeasurable ((iu.sub ia).div_const (2 * h)).aestronglyMeasurable
  have mass : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = m u univ := by
    rw [sol.2, exponentialStep, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have int : Integrable f μ :=
    ⟨mf, (hasFiniteIntegral_iff_ofReal pos).mpr (by rw [mass]; exact lt_top_iff_ne_top.mpr fin)⟩
  have law : (∫ x, f x ∂μ) = (m u).real univ := by
    rw [integral_eq_lintegral_of_nonneg_ae pos mf, mass, measureReal_def]
  rw [← law, ← integral_const_mul]
  apply integral_mono (iu.sub ia).pos_part (int.const_mul _)
  intro x
  have hp : 0 < 2 * h := by positivity
  refine max_le ?_ (mul_nonneg hp.le (exp_pos _).le)
  change u x - a x ≤ 2 * h * f x
  rw [mul_comm (2 * h), ← div_le_iff₀ hp]
  exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)

end MeasureTheory
