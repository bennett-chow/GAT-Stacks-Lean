import IndexTheory.Geometry.MetricWeylCurvature4

/-! # Full tensor Weyl norm and the two Hodge blocks -/
noncomputable section
open scoped Manifold ContDiff BigOperators Matrix
open Manifold DifferentialGeometry
namespace IndexTheory
open CurvatureCoordinates4 MetricCurvature4

private theorem trace_transpose_self_eq_sum {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) :
    Matrix.trace (A.transpose * A) = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

private theorem sum_sq_hodge_conjugate (A : Matrix (Fin 6) (Fin 6) ℝ) :
    (∑ i, ∑ j, (hodgeBasisMatrix.transpose * A * hodgeBasisMatrix) i j ^ 2) =
      ∑ i, ∑ j, A i j ^ 2 := by
  rw [← trace_transpose_self_eq_sum, ← trace_transpose_self_eq_sum]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hm :
      (hodgeBasisMatrix.transpose * (A.transpose * hodgeBasisMatrix)) *
        (hodgeBasisMatrix.transpose * A * hodgeBasisMatrix) =
      hodgeBasisMatrix.transpose * (A.transpose * A) * hodgeBasisMatrix := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc hodgeBasisMatrix hodgeBasisMatrix.transpose,
      hodgeBasisMatrix_mul_transpose, Matrix.one_mul]
  rw [hm, Matrix.trace_mul_cycle, hodgeBasisMatrix_mul_transpose, Matrix.one_mul]

private theorem block_sum_sq (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ i : Fin 6, ∑ j : Fin 6,
      ((Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) i j ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2) +
        (∑ i : Fin 3, ∑ j : Fin 3, B i j ^ 2) := by
  let f : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → ℝ := Matrix.fromBlocks A 0 0 B
  change (∑ i : Fin 6, ∑ j : Fin 6,
    f (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) ^ 2) = _
  let a : Fin 3 → Fin 3 → ℝ := fun i j => A i j
  let b : Fin 3 → Fin 3 → ℝ := fun i j => B i j
  change (∑ i : Fin 6, ∑ j : Fin 6,
    f (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) ^ 2) =
    (∑ i : Fin 3, ∑ j : Fin 3, a i j ^ 2) + (∑ i : Fin 3, ∑ j : Fin 3, b i j ^ 2)
  rw [show (∑ i : Fin 6, ∑ j : Fin 6,
    f (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) ^ 2) =
    ∑ i : Fin 3 ⊕ Fin 3, ∑ j : Fin 3 ⊕ Fin 3, f i j ^ 2 from by
      rw [← Equiv.sum_comp (finSumFinEquiv (m := 3) (n := 3))]
      simp only [Equiv.symm_apply_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Equiv.sum_comp (finSumFinEquiv (m := 3) (n := 3))]
      simp only [Equiv.symm_apply_apply]]
  simp [Fintype.sum_sum_type, f, a, b]


variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The full four-index Weyl norm is four times the sum of the two normalized
Hodge-block Hilbert–Schmidt squared norms, in any orthonormal tangent basis. -/
theorem metricWeylNormSq4_eq_hodge_blocks
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    metricWeylNormSq4 g x = 4 *
      ((∑ i : Fin 3, ∑ j : Fin 3, selfDualWeylBlock (coefficients g x b) i j ^ 2) +
        (∑ i : Fin 3, ∑ j : Fin 3, antiSelfDualWeylBlock (coefficients g x b) i j ^ 2)) := by
  rw [metricWeylNormSq4_eq_matrix_sum g x b hON,
    ← sum_sq_hodge_conjugate, hodgeBasis_conj_weylMatrix, block_sum_sq]

end IndexTheory
