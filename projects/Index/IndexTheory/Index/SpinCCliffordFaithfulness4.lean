import IndexTheory.Index.SpinCGroup4
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Faithfulness of the actual real Clifford representation

The 16 standard Clifford monomials have a trace Gram matrix equal to four times
the identity. The exterior-algebra dimension theorem then makes them a basis,
proving faithfulness of the existing negative-metric representation.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open scoped Matrix ComplexConjugate

/-- The real Clifford algebra has the exterior-algebra dimension `2^4`. -/
theorem realClifford4_finrank : Module.finrank ℝ RealClifford4 = 16 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ExteriorAlgebra.map
    (CliffordAlgebra.equivExterior
      (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4)))).symm
  simpa using Module.finrank_eq_card_basis b

instance realClifford4_finiteDimensional : FiniteDimensional ℝ RealClifford4 :=
  Module.Finite.of_basis ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ExteriorAlgebra.map
    (CliffordAlgebra.equivExterior
      (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4)))).symm)

private def cliffordMonomials : Fin 16 → RealClifford4 :=
  let c := fun i : Fin 4 => cliffordSymbol (EuclideanSpace.single i (1 : ℝ))
  ![1, c 0, c 1, c 2, c 3, c 0 * c 1, c 0 * c 2, c 0 * c 3,
    c 1 * c 2, c 1 * c 3, c 2 * c 3, c 0 * c 1 * c 2,
    c 0 * c 1 * c 3, c 0 * c 2 * c 3, c 1 * c 2 * c 3,
    c 0 * c 1 * c 2 * c 3]

private theorem cliffordMonomials_representation (i : Fin 16) :
    representation (cliffordMonomials i) =
      ![1, clifford 0, clifford 1, clifford 2, clifford 3,
        clifford 0 * clifford 1, clifford 0 * clifford 2, clifford 0 * clifford 3,
        clifford 1 * clifford 2, clifford 1 * clifford 3, clifford 2 * clifford 3,
        clifford 0 * clifford 1 * clifford 2, clifford 0 * clifford 1 * clifford 3,
        clifford 0 * clifford 2 * clifford 3, clifford 1 * clifford 2 * clifford 3,
        clifford 0 * clifford 1 * clifford 2 * clifford 3] i := by
  have hs (j : Fin 4) : symbol (EuclideanSpace.single j 1) = clifford j := by
    simpa only [representation_symbol] using representation_basis j
  fin_cases i <;> simp [cliffordMonomials, hs]

private def cliffordMonomialMatrix : Fin 16 → SpinMatrix :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![0, 0, Complex.I, 0; 0, 0, 0, Complex.I; Complex.I, 0, 0, 0; 0, Complex.I, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0],
    !![0, Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, -Complex.I, 0],
    !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![-Complex.I, 0, 0, 0; 0, -Complex.I, 0, 0; 0, 0, Complex.I, 0; 0, 0, 0, Complex.I],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0],
    !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0],
    !![0, 0, 0, -Complex.I; 0, 0, -Complex.I, 0; 0, -Complex.I, 0, 0; -Complex.I, 0, 0, 0],
    !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0],
    !![-Complex.I, 0, 0, 0; 0, Complex.I, 0, 0; 0, 0, -Complex.I, 0; 0, 0, 0, Complex.I],
    !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
    !![0, -Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, Complex.I, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, -Complex.I, 0; 0, 0, 0, Complex.I; Complex.I, 0, 0, 0; 0, -Complex.I, 0, 0],
    !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]]

set_option maxHeartbeats 4000000 in
private theorem cliffordMonomials_matrix (i : Fin 16) :
    representation (cliffordMonomials i) = cliffordMonomialMatrix i := by
  rw [cliffordMonomials_representation]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [cliffordMonomialMatrix, clifford, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
private theorem cliffordMonomials_trace_pair (i j : Fin 16) :
    Matrix.trace ((representation (cliffordMonomials i))ᴴ *
      representation (cliffordMonomials j)) = if i = j then 4 else 0 := by
  rw [cliffordMonomials_matrix, cliffordMonomials_matrix]
  fin_cases i <;> fin_cases j <;>
    norm_num [cliffordMonomialMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ]

private theorem cliffordMonomials_image_independent :
    LinearIndependent ℝ (fun i => representation (cliffordMonomials i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun A : SpinMatrix =>
    Matrix.trace ((representation (cliffordMonomials i))ᴴ * A)) hc
  simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    cliffordMonomials_trace_pair, mul_zero, Matrix.trace_zero] at h
  have hi : (c i : ℂ) * 4 = 0 := by simpa using h
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right (by norm_num))

set_option maxHeartbeats 2000000 in
/-- Faithfulness of the actual negative real Clifford representation on the
fixed complex spinor fiber. -/
theorem representation_injective : Function.Injective representation := by
  have hli : LinearIndependent ℝ cliffordMonomials :=
    LinearIndependent.of_comp representation.toLinearMap cliffordMonomials_image_independent
  have hspan : Submodule.span ℝ (Set.range cliffordMonomials) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [realClifford4_finrank])
  exact LinearMap.injective_of_linearIndependent (f := representation.toLinearMap)
    hspan cliffordMonomials_image_independent

end
end IndexTheory.Index.Spin4
