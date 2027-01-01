/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.GradientNormDerivative

/-! # Derivatives and coercive bounds for actual finite square energies -/
set_option autoImplicit false
noncomputable section
namespace RicciFlow.Analysis.Calculus
variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Fintype κ]

/-- Exact derivative of a finite sum of actual squared scalar fields. -/
theorem fderiv_finite_square_energy_apply (f : κ → E → ℝ) {x : E}
    (hf : ∀ k, DifferentiableAt ℝ (f k) x) (v : E) :
    fderiv ℝ (fun y => ∑ k, f k y ^ 2) x v =
      2 * ∑ k, f k x * fderiv ℝ (f k) x v := by
  simp only [pow_two]
  rw [fderiv_fun_sum (fun k _ => (hf k).fun_mul (hf k))]
  simp only [_root_.sum_apply]
  simp_rw [fderiv_fun_mul (hf _) (hf _)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The actual gradient of a finite square energy is controlled by that
energy and the sum of its actual derivative norms, including at zero energy. -/
theorem norm_fderiv_finite_square_energy_sq_le (e : OrthonormalBasis ι ℝ E)
    (f : κ → E → ℝ) {x : E} (hf : ∀ k, DifferentiableAt ℝ (f k) x) :
    ‖fderiv ℝ (fun y => ∑ k, f k y ^ 2) x‖ ^ 2 ≤
      4 * (∑ k, f k x ^ 2) * ∑ k, ‖fderiv ℝ (f k) x‖ ^ 2 := by
  rw [e.norm_dual]
  simp_rw [fderiv_finite_square_energy_apply f hf, mul_pow]
  have h (i : ι) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => f k x) (fun k => fderiv ℝ (f k) x (e i))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (by norm_num : (0 : ℝ) ≤ 2 ^ 2))
  calc
    _ ≤ ∑ i, 2 ^ 2 * ((∑ k, f k x ^ 2) *
        ∑ k, fderiv ℝ (f k) x (e i) ^ 2) := hs
    _ = 4 * (∑ k, f k x ^ 2) * ∑ i, ∑ k, fderiv ℝ (f k) x (e i) ^ 2 := by
      simp only [← Finset.mul_sum]
      ring
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← e.norm_dual]

end RicciFlow.Analysis.Calculus
