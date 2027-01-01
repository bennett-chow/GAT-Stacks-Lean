import Continuation.SpinCCompatibility.Donor.CliffordSymbol
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The complex spin representation in dimension four

Concrete matrices realize the negative-metric Clifford algebra of oriented
Euclidean four-space. The chirality is `-c₀c₁c₂c₃`; the supertrace is the ordinary
complex matrix trace with this chirality inserted. These are fiberwise facts,
not a construction of a spin-c bundle or a differential operator.
-/

namespace IndexTheory.Index.Spin4

noncomputable section

open scoped Matrix

/-- Complex endomorphism matrices of the four-dimensional spinor fiber. -/
abbrev SpinMatrix := Matrix (Fin 4) (Fin 4) ℂ

/-- The four negative-metric Clifford generators in a fixed positive frame. -/
def clifford : Fin 4 → SpinMatrix :=
  ![!![0, 0, Complex.I, 0;
       0, 0, 0, Complex.I;
       Complex.I, 0, 0, 0;
       0, Complex.I, 0, 0],
    !![0, 0, 1, 0;
       0, 0, 0, 1;
       -1, 0, 0, 0;
       0, -1, 0, 0],
    !![0, Complex.I, 0, 0;
       Complex.I, 0, 0, 0;
       0, 0, 0, -Complex.I;
       0, 0, -Complex.I, 0],
    !![0, 1, 0, 0;
       -1, 0, 0, 0;
       0, 0, 0, -1;
       0, 0, 1, 0]]

theorem clifford_sq (i : Fin 4) : clifford i * clifford i = -1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [clifford, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem clifford_anticomm_row0 (j : Fin 4) :
    clifford 0 * clifford j + clifford j * clifford 0 =
      if (0 : Fin 4) = j then (-2 : ℂ) • (1 : SpinMatrix) else 0 := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [clifford, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem clifford_anticomm_row1 (j : Fin 4) :
    clifford 1 * clifford j + clifford j * clifford 1 =
      if (1 : Fin 4) = j then (-2 : ℂ) • (1 : SpinMatrix) else 0 := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [clifford, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem clifford_anticomm_row2 (j : Fin 4) :
    clifford 2 * clifford j + clifford j * clifford 2 =
      if (2 : Fin 4) = j then (-2 : ℂ) • (1 : SpinMatrix) else 0 := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [clifford, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem clifford_anticomm_row3 (j : Fin 4) :
    clifford 3 * clifford j + clifford j * clifford 3 =
      if (3 : Fin 4) = j then (-2 : ℂ) • (1 : SpinMatrix) else 0 := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [clifford, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem clifford_anticomm (i j : Fin 4) :
    clifford i * clifford j + clifford j * clifford i =
      if i = j then (-2 : ℂ) • (1 : SpinMatrix) else 0 := by
  fin_cases i
  · exact clifford_anticomm_row0 j
  · exact clifford_anticomm_row1 j
  · exact clifford_anticomm_row2 j
  · exact clifford_anticomm_row3 j

/-- Chirality for the ordered positive frame, with the index-theorem sign. -/
def chirality : SpinMatrix :=
  -(clifford 0 * clifford 1 * clifford 2 * clifford 3)

theorem chirality_eq : chirality = !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [chirality, clifford, Matrix.mul_apply, Fin.sum_univ_succ]

theorem chirality_sq : chirality * chirality = 1 := by
  rw [chirality_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem chirality_anticomm (i : Fin 4) :
    chirality * clifford i = -(clifford i * chirality) := by
  rw [chirality_eq]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [clifford, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Clifford multiplication by a real orthonormal covector is skew-Hermitian. -/
theorem clifford_conjTranspose (i : Fin 4) : (clifford i)ᴴ = -clifford i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [clifford, Matrix.conjTranspose_apply]

/-- The chosen chirality is Hermitian as well as involutive. -/
theorem chirality_conjTranspose : chiralityᴴ = chirality := by
  rw [chirality_eq]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [Matrix.conjTranspose_apply]

theorem chirality_commutes_pair (i j : Fin 4) :
    chirality * (clifford i * clifford j) = (clifford i * clifford j) * chirality := by
  calc
    _ = (-(clifford i * chirality)) * clifford j := by
      rw [← mul_assoc, chirality_anticomm]
    _ = clifford i * (clifford j * chirality) := by
      rw [neg_mul, mul_assoc, chirality_anticomm, mul_neg, neg_neg]
    _ = _ := (mul_assoc _ _ _).symm

/-- Ordinary complex trace with the actual chirality matrix inserted. -/
def supertrace (A : SpinMatrix) : ℂ := Matrix.trace (chirality * A)

theorem supertrace_eq (A : SpinMatrix) :
    supertrace A = A 0 0 - A 1 1 - A 2 2 + A 3 3 := by
  simp [supertrace, chirality_eq, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_succ]
  ring

@[simp] theorem supertrace_one : supertrace 1 = 0 := by
  norm_num [supertrace_eq]

@[simp] theorem supertrace_add (A B : SpinMatrix) :
    supertrace (A + B) = supertrace A + supertrace B := by
  simp [supertrace, mul_add]

@[simp] theorem supertrace_smul (z : ℂ) (A : SpinMatrix) :
    supertrace (z • A) = z * supertrace A := by
  simp [supertrace]

@[simp] theorem supertrace_clifford_pair (i j : Fin 4) :
    supertrace (clifford i * clifford j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [supertrace_eq, clifford, Matrix.mul_apply, Fin.sum_univ_succ]

theorem supertrace_volume :
    supertrace (clifford 0 * clifford 1 * clifford 2 * clifford 3) = -4 := by
  norm_num [supertrace_eq, clifford, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Complex linear combination of the four Clifford generators. -/
def symbolComplex (v : Fin 4 → ℂ) : SpinMatrix := ∑ i, v i • clifford i

theorem symbolComplex_sq (v : Fin 4 → ℂ) :
    symbolComplex v * symbolComplex v = (-(∑ i, v i ^ 2)) • (1 : SpinMatrix) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [symbolComplex, clifford, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Real-linear Clifford multiplication on the existing Euclidean four-space. -/
def symbol : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] SpinMatrix where
  toFun v := symbolComplex (fun i => (v i : ℂ))
  map_add' v w := by simp [symbolComplex, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [symbolComplex, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), Finset.smul_sum, smul_smul,
      RingHom.id_apply]
    rfl

theorem symbol_sq (v : EuclideanSpace ℝ (Fin 4)) :
    symbol v * symbol v =
      algebraMap ℝ SpinMatrix (negativeMetricQuadraticForm _ v) := by
  change symbolComplex _ * symbolComplex _ = _
  rw [symbolComplex_sq, negativeMetricQuadraticForm_apply,
    EuclideanSpace.real_norm_sq_eq]
  ext a b
  simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul, Matrix.one_apply,
    mul_ite]

/-- The actual real Clifford algebra representation, obtained by its universal property. -/
def representation :
    CliffordAlgebra (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4))) →ₐ[ℝ]
      SpinMatrix :=
  CliffordAlgebra.lift _ ⟨symbol, symbol_sq⟩

@[simp] theorem representation_symbol (v : EuclideanSpace ℝ (Fin 4)) :
    representation (cliffordSymbol v) = symbol v :=
  CliffordAlgebra.lift_ι_apply _ _ _

theorem representation_basis (i : Fin 4) :
    representation (cliffordSymbol (EuclideanSpace.single i 1)) = clifford i := by
  rw [representation_symbol]
  simp [symbol, symbolComplex, PiLp.single_apply]

end
end IndexTheory.Index.Spin4
