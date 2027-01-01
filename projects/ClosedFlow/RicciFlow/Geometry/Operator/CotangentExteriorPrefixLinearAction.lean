/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CotangentExteriorPrefixNorm
import RicciFlow.Geometry.Operator.Gradient.FiniteCombinations
import RicciFlow.Analysis.Matrix.LowerTriangularPrefixGram
import Mathlib.Analysis.Real.Sqrt

/-! # Constant lower-triangular action on cotangent exterior prefixes

The pointwise norm ingredient in Bamler, arXiv:2009.03243v2,
`eq_omega_l_def` and the proof of `Cl_splitting_x_pp`, uses the literal
leading block. All cotangent norms below use the same metric data.
-/

set_option autoImplicit false
noncomputable section
universe u v w
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

private theorem row_action_function_eq {M : Type w} {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → M → ℝ) (i : Fin k) :
    (fun q => ∑ j, A i j * f j q) = ∑ j, A i j • f j := by
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

variable {E : Type u} {H : Type v} {M : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem row_action_gradient_gram (g : SmoothRiemannianMetric I M)
    {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → M → ℝ) (x : M)
    (hf : ∀ j, MDifferentiableAt I 𝓘(ℝ) (f j) x) :
    Matrix.of (fun i j : Fin k => g.inner x
      (gradientFun g (fun q => ∑ p, A i p * f p q) x)
      (gradientFun g (fun q => ∑ p, A j p * f p q) x)) =
      A * Matrix.of (fun i j : Fin k =>
        g.inner x (gradientFun g (f i) x) (gradientFun g (f j) x)) * A.transpose := by
  classical
  ext i j
  simp only [Matrix.of_apply]
  rw [row_action_function_eq A f i, row_action_function_eq A f j,
    gradient_pairing_sum_smul g hf hf]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Constant lower-triangular row action scales every leading cotangent
exterior norm by the absolute prefix diagonal product, including empty,
singular and dependent prefixes. -/
theorem cotangent_exterior_prefix_norm_row_action_of_isLowerTriangular :
    ∀ {E : Type u} {H : Type v} {M : Type w}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      (g : SmoothRiemannianMetric I M) {k ℓ : ℕ} (hℓ : ℓ ≤ k)
      (A : Matrix (Fin k) (Fin k) ℝ), A.IsLowerTriangular →
      ∀ (f : Fin k → M → ℝ) (x : M),
      (∀ j, MDifferentiableAt I 𝓘(ℝ) (f j) x) →
      (let D := cotangentMetricData (I := I) g x
       letI : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
         D.toNormedAddCommGroupOfTopology
       letI : InnerProductSpace ℝ (Tensor0SSpace 1 I x) :=
         D.toInnerProductSpaceOfTopology
       ‖exteriorPower.ιMulti ℝ ℓ
         (fun i => differential1FormFun (I := I)
           (fun q => ∑ j, A (Fin.castLE hℓ i) j * f j q) x)‖ =
         |∏ i : Fin ℓ, A (Fin.castLE hℓ i) (Fin.castLE hℓ i)| *
           ‖exteriorPower.ιMulti ℝ ℓ
             (fun i => differential1FormFun (I := I) (f (Fin.castLE hℓ i)) x)‖)
 := by
  intro E H M _ _ _ _ I _ _ _ g k ℓ hℓ A hA f x hf
  classical
  let F : Fin k → M → ℝ := fun i q => ∑ j, A i j * f j q
  let D := cotangentMetricData (I := I) g x
  let : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
    D.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (Tensor0SSpace 1 I x) :=
    D.toInnerProductSpaceOfTopology
  calc
    _ = Real.sqrt (Matrix.of (fun i j : Fin ℓ => g.inner x
        (gradientFun g (F (Fin.castLE hℓ i)) x)
        (gradientFun g (F (Fin.castLE hℓ j)) x))).det :=
      (prefix_gradient_gram_sqrt_eq_cotangent_exterior_norm g F hℓ x).symm
    _ = Real.sqrt ((∏ i : Fin ℓ, A (Fin.castLE hℓ i) (Fin.castLE hℓ i)) ^ 2 *
        (Matrix.of (fun i j : Fin ℓ => g.inner x
          (gradientFun g (f (Fin.castLE hℓ i)) x)
          (gradientFun g (f (Fin.castLE hℓ j)) x))).det) := by
      congr 1
      change ((Matrix.of (fun i j : Fin k => g.inner x
        (gradientFun g (fun q => ∑ p, A i p * f p q) x)
        (gradientFun g (fun q => ∑ p, A j p * f p q) x))).submatrix
          (Fin.castLE hℓ) (Fin.castLE hℓ)).det = _
      rw [row_action_gradient_gram g A f x hf]
      exact RicciFlow.Analysis.Matrix.det_prefix_congruence_of_isLowerTriangular
        hℓ A _ hA
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        prefix_gradient_gram_sqrt_eq_cotangent_exterior_norm g f hℓ x]

end DifferentialGeometry.Geometry.Operator
