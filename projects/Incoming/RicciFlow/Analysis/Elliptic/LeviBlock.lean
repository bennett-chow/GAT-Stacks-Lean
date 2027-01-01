/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SeparatedAxes
import RicciFlow.Analysis.Elliptic.FlatDeterminant

/-! # The coordinate matrix for a sum in separate variables

Use the convention in which i,j gives the derivative with respect to
the ith complex coordinate and the conjugate of the jth. Adding the
flat coordinate does not introduce mixed entries.
-/

namespace Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}

/-- The complex Hessian at the chart center, in coordinates whose real
axes are u and imaginary axes are v. -/
noncomputable def chartLevi (f : E → ℝ) (u v : ι → E) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    ((axisHessian f (u i) (u j) + axisHessian f (v i) (v j)) / 4 : ℝ) +
    Complex.I * ((axisHessian f (u i) (v j) - axisHessian f (v i) (u j)) / 4 : ℝ)

/-- On the diagonal the imaginary part vanishes and the two real
second derivatives enter with coefficient one fourth. -/
theorem chartLevi_diag (f : E → ℝ) (u v : ι → E) (i : ι) :
    chartLevi f u v i i = ((deriv (deriv (fun t : ℝ => f (t • u i))) 0 +
      deriv (deriv (fun t : ℝ => f (t • v i))) 0) / 4 : ℝ) := by
  simp [chartLevi, axisHessian_self, axisHessian_comm f (u i) (v i)]

/-- An axis in the product comes from one of the two factors. -/
def productAxes (u : ι → E) (a : F) : ι ⊕ Unit → E × F :=
  Sum.elim (fun i => (u i, 0)) (fun _ => (0, a))

/-- Actual second derivatives of the sum give the two diagonal blocks
and the vanishing mixed entries, in both orders. -/
theorem chartLevi_separated {n : ℕ} (f : E → ℝ) (g : F → ℝ)
    (u v : Fin n → E) (a b : F) :
    chartLevi (fun x : E × F => f x.1 + g x.2) (productAxes u a) (productAxes v b) =
      (chartLevi f u v).adjoinFlat ((deriv (deriv (fun t : ℝ => g (t • a))) 0 +
        deriv (deriv (fun t : ℝ => g (t • b))) 0) / 4) := by
  ext i j : 1
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [chartLevi, Matrix.adjoinFlat, productAxes, axisHessian_left]
    | inr j => simp [chartLevi, Matrix.adjoinFlat, productAxes, axisHessian_mixed]
  | inr i =>
    cases j with
    | inl j =>
      have zero (c : E) (d : F) :
          axisHessian (fun x : E × F => f x.1 + g x.2) (0, d) (c, 0) = 0 :=
        (axisHessian_comm _ _ _).trans (axisHessian_mixed f g c d)
      simp [chartLevi, Matrix.adjoinFlat, productAxes, zero]
    | inr j =>
      cases i
      cases j
      rw [chartLevi_diag]
      simp [Matrix.adjoinFlat, productAxes, deriv_const_add']

end Real
