/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Integral.ScalarL2Approximation

/-! Actual L1 convergence of squares from the first two constant moments
on finite observations. The limiting square is A². -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory.FiniteMeasure

/-- Convergence of the first two moments to those of a constant gives actual
L1 convergence of the squares to A². The finite observation masses converge;
there is no assertion of global convergence from merely local hypotheses. -/
theorem tendsto_integral_abs_sq_sub_const_of_moments
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (σ : ∀ n, FiniteMeasure (X n)) (f : ∀ n, X n → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (σ n : Measure (X n))) {A m : ℝ}
    (hmass : Tendsto (fun n => ((σ n).mass : ℝ)) atTop (𝓝 m))
    (hmean : Tendsto (fun n => ∫ x, f n x ∂(σ n : Measure (X n))) atTop (𝓝 (A * m)))
    (hnorm : Tendsto (fun n => ∫ x, f n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (A ^ 2 * m))) :
    (∀ n, Integrable (fun x => |f n x ^ 2 - A ^ 2|) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, |f n x ^ 2 - A ^ 2| ∂(σ n : Measure (X n))) atTop (𝓝 0) := by
  have hA (n : ℕ) : MemLp (fun _ : X n => A) 2 (σ n : Measure (X n)) := memLp_const _
  have hconst : Tendsto (fun n => ∫ _x : X n, A ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (A ^ 2 * m)) := by
    simpa only [integral_const, Measure.real, ← ennreal_mass, ENNReal.coe_toReal,
      smul_eq_mul, mul_comm] using hmass.const_mul (A ^ 2)
  have hpair : Tendsto (fun n => ∫ x, f n x * A ∂(σ n : Measure (X n))) atTop
      (𝓝 (A ^ 2 * m)) := by
    simp_rw [integral_mul_const]
    simpa only [show (A * m) * A = A ^ 2 * m by ring] using hmean.mul_const A
  have he := tendsto_integral_sq_sub_zero_of_pairing (fun n => (σ n : Measure (X n)))
    f (fun n _ => A) hf hA hnorm hpair hconst
  simpa only [pow_two] using tendsto_integral_abs_mul_sub_mul_of_sq_errors
    (fun n => (σ n : Measure (X n))) f f (fun n _ => A) (fun n _ => A)
    hf hf hA hA he he hnorm hconst

end MeasureTheory.FiniteMeasure
