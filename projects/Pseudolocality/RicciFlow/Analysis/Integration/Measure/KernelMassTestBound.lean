/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # A nonnegative kernel of mass at most one contracts bounded test data -/
open MeasureTheory
namespace RicciFlow.Analysis.Integration.Measure

/-- An actual integrable pairing against a nonnegative subprobability density
is bounded by the original test amplitude. -/
theorem abs_integral_kernel_mul_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {k f : X → ℝ} {B : ℝ}
    (hk : ∀ x, 0 ≤ k x) (hi : Integrable k μ) (hm : (∫ x, k x ∂μ) ≤ 1)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (hp : Integrable (fun x => k x * f x) μ) :
    |∫ x, k x * f x ∂μ| ≤ B := by
  calc
    _ ≤ ∫ x, |k x * f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, k x * B ∂μ := integral_mono hp.abs (hi.mul_const B) (fun x => by
      rw [abs_mul, abs_of_nonneg (hk x)]
      exact mul_le_mul_of_nonneg_left (hf x) (hk x))
    _ = (∫ x, k x ∂μ) * B := integral_mul_const B k
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hm hB
    _ = B := one_mul B

end RicciFlow.Analysis.Integration.Measure
