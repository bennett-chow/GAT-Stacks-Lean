/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.TwoJacobianRegularity
import RicciFlow.Geometry.Operator.CotangentExteriorPrefixAffineAction

/-! # Exact original two-Jacobian under a centered triangular action

The absolute determinant law includes critical points and rank loss. It is
pointwise on the same original metric and functions, with no PDE transport.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Matrix
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual unregularized ordered two-Jacobian scales by the absolute
matrix determinant under a centered lower-triangular action, also where
both Jacobians vanish. -/
theorem regularizedOrderedTwoJacobian_zero_centered_lowerTriangular
    (g : ℝ → SmoothRiemannianMetric I M) (y : Fin 2 → ℝ → M → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsLowerTriangular)
    (c : Fin 2 → ℝ) (t : ℝ) (x : M)
    (hy : ∀ j, MDifferentiableAt I 𝓘(ℝ) (y j t) x) :
    regularizedOrderedTwoJacobian g
      (fun i r z => ∑ j, A i j * (y j r z - c j)) 0 t x =
      |A.det| * regularizedOrderedTwoJacobian g y 0 t x := by
  have heq (z : Fin 2 → ℝ → M → ℝ) :
      regularizedOrderedTwoJacobian g z 0 t x =
      Real.sqrt (Matrix.of (fun i j : Fin 2 => (g t).inner x
        (gradientFun (g t) (z i t) x) (gradientFun (g t) (z j t) x))).det := by
    have hh := normSq_ordered_differentials_eq_factorial_gram (g t) (fun i => z i t) x
    change normSq0S (g t) x 2 (orderedDifferentialTensor z t x) = _ at hh
    norm_num only [Nat.factorial, Nat.cast_ofNat] at hh
    dsimp only [regularizedOrderedTwoJacobian]
    rw [hh]
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
    congr 1
    ring
  rw [heq, heq]
  have hleft := prefix_gradient_gram_sqrt_eq_cotangent_exterior_norm (g t)
    (fun i z => ∑ j, A i j * (y j t z - c j)) (le_refl 2) x
  have hright := prefix_gradient_gram_sqrt_eq_cotangent_exterior_norm (g t)
    (fun i => y i t) (le_refl 2) x
  have haction := cotangent_exterior_prefix_norm_centered_row_action_of_isLowerTriangular
    I (g t) (le_refl 2) A hA (fun i => y i t) c x hy
  simp only [Fin.castLE_refl] at hleft hright haction
  rw [hleft, hright, Matrix.det_of_isLowerTriangular A hA]
  exact haction
end RicciFlow.Geometry.Operator
