/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleInner
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianNorm

/-! The metric gradient bound for the squared norm of a bundle section. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

/-- Cauchy--Schwarz bounds the actual scalar gradient of the squared fiber norm. -/
theorem normGradSqFun_inner_self_le_sum_covariantDerivative
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : cov.IsMetricCompatible) (W : ∀ x, V x) {x : M}
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% W) x) {n : ℕ}
    (B : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) :
    normGradSqFun g (fun y => inner ℝ (W y) (W y)) x ≤
      4 * ‖W x‖ ^ 2 * ∑ i, ‖cov W x (B i)‖ ^ 2 := by
  have hd (i : Fin n) :
      mfderiv I 𝓘(ℝ, ℝ) (fun y => inner ℝ (W y) (W y)) x (B i) =
        2 * inner ℝ (cov W x (B i)) (W x) := by
    let X := FiberBundle.extend E (B i)
    have hx : X x = B i := by simp [X]
    have hh := hcov.mvfderiv_inner_eq X hW hW
    dsimp only at hh
    rw [hx] at hh
    change mfderiv I 𝓘(ℝ, ℝ) (fun y => inner ℝ (W y) (W y)) x (B i) =
      inner ℝ (cov W x (B i)) (W x) + inner ℝ (W x) (cov W x (B i)) at hh
    calc
      _ = inner ℝ (cov W x (B i)) (W x) + inner ℝ (W x) (cov W x (B i)) := hh
      _ = 2 * inner ℝ (cov W x (B i)) (W x) := by
        rw [real_inner_comm (W x) (cov W x (B i)), two_mul]
  rw [normGradSqFun_def, inner_self_eq_sum_sq_of_orthonormalBasis g x B hB]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [inner_gradFun, hd]
  change (2 * inner ℝ (cov W x (B i)) (W x) : ℝ) ^ 2 ≤
    4 * ‖W x‖ ^ 2 * ‖cov W x (B i)‖ ^ 2
  have hh := (sq_le_sq₀ (abs_nonneg (inner ℝ (cov W x (B i)) (W x)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (abs_real_inner_le_norm (cov W x (B i)) (W x))
  rw [sq_abs] at hh
  calc
    _ = 4 * (inner ℝ (cov W x (B i)) (W x)) ^ 2 := by ring
    _ ≤ 4 * (‖cov W x (B i)‖ * ‖W x‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring
end DifferentialGeometry
