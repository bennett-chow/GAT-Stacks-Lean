/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.LinearAlgebra.GramQuadraticSquare
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGram
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! Actual unit combinations of gradients inherit squared Gram error. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Finset Matrix
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The energy of an actual scalar combination is the quadratic form of the
actual gradient Gram matrix. -/
theorem normGradSq_combination_eq_quadratic
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (c : Fin k → ℝ) {x : M} (hu : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (u i) x) :
    normGradSqFun g (fun y => ∑ i, c i * u i y) x =
      c ⬝ᵥ ((fun i j => g.inner x (gradFun g (u i) x) (gradFun g (u j) x)) *ᵥ c) := by
  have hh := gradFun_matrix_rows g (show Matrix (Fin 1) (Fin k) ℝ from fun _ j => c j) u hu 0
  rw [normGradSqFun_def, hh]
  simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Every unit coefficient vector has its actual scalar energy-error square
bounded by the sum of squared gradient Gram entry errors. -/
theorem gradient_combination_error_sq_le_entries
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (c : Fin k → ℝ) (hc : ∑ i, c i ^ 2 = 1) {x : M}
    (hu : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (u i) x) :
    (normGradSqFun g (fun y => ∑ i, c i * u i y) x - 1) ^ 2 ≤
      ∑ i, ∑ j, (g.inner x (gradFun g (u i) x) (gradFun g (u j) x) -
        if i = j then 1 else 0) ^ 2 := by
  rw [normGradSq_combination_eq_quadratic g u c hu]
  exact Matrix.quadratic_error_sq_le_sum_entry_sq _ c hc
end DifferentialGeometry
