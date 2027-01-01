import Continuation.SpinCCompatibility.Donor.SpinCGroup4
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.LinearCombination

/-! # Selected original infinitesimal SpinC definitions and proofs

Faithful declaration slices from the donor checkpoint. Curvature, exterior-algebra
and differentiated-transition infrastructure are deliberately outside this closure.
-/

noncomputable section
open scoped Matrix ComplexConjugate

namespace IndexTheory.Index.TwoFormRepresentation4
/-- First index in the order `01,02,03,12,13,23`. -/
def pairFirst : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- Second index in the order `01,02,03,12,13,23`. -/
def pairSecond : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- The skew matrix having the six supplied upper triangular entries. -/
def skewMatrix (v : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, v 0, v 1, v 2], ![-v 0, 0, v 3, v 4],
    ![-v 1, -v 3, 0, v 5], ![-v 2, -v 4, -v 5, 0]]

/-- Every skew matrix is recovered from the six increasing-pair entries. -/
theorem skewMatrix_entries (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ i j, A j i = -A i j) :
    skewMatrix (fun p => A (pairFirst p) (pairSecond p)) = A := by
  have hd (i : Fin 4) : A i i = 0 := by linarith [hA i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewMatrix, pairFirst, pairSecond, hd,
      hA 0 1, hA 0 2, hA 0 3, hA 1 2, hA 1 3, hA 2 3]

theorem skewMatrix_transpose (v : Fin 6 → ℝ) :
    (skewMatrix v)ᵀ = -skewMatrix v := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [skewMatrix]

end IndexTheory.Index.TwoFormRepresentation4

namespace IndexTheory.Index.Spin4
open TwoFormRepresentation4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Clifford multiplication by the increasing orthonormal bivector `p`. -/
def bivector (p : Fin 6) : SpinMatrix := clifford (pairFirst p) * clifford (pairSecond p)

/-- Clifford action of a complex two-form, with no extra factor of two. -/
def twoFormClifford (F : Fin 6 → ℂ) : SpinMatrix := ∑ p, F p • bivector p

theorem twoFormClifford_eq (F : Fin 6 → ℂ) :
    twoFormClifford F =
      F 0 • (clifford 0 * clifford 1) + F 1 • (clifford 0 * clifford 2) +
      F 2 • (clifford 0 * clifford 3) + F 3 • (clifford 1 * clifford 2) +
      F 4 • (clifford 1 * clifford 3) + F 5 • (clifford 2 * clifford 3) := by
  simp [twoFormClifford, bivector, pairFirst, pairSecond, Fin.sum_univ_succ]
  abel

theorem chirality_commutes_twoFormClifford (F : Fin 6 → ℂ) :
    chirality * twoFormClifford F = twoFormClifford F * chirality := by
  simp only [twoFormClifford, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, bivector, chirality_commutes_pair]

/-- The infinitesimal spin lift for the column convention `∇eⱼ = ∑ᵢ eᵢωⁱⱼ`. -/
def spinLift (v : Fin 6 → ℝ) : SpinMatrix :=
  (-1 / 2 : ℂ) • twoFormClifford (fun p => (v p : ℂ))

private theorem spinLift_commutator_0 (v : Fin 6 → ℝ) :
    spinLift v * clifford 0 - clifford 0 * spinLift v =
      symbolComplex (fun i => ((skewMatrix v) i 0 : ℂ)) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [spinLift, twoFormClifford_eq, symbolComplex, clifford, skewMatrix,
      Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem spinLift_commutator_1 (v : Fin 6 → ℝ) :
    spinLift v * clifford 1 - clifford 1 * spinLift v =
      symbolComplex (fun i => ((skewMatrix v) i 1 : ℂ)) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [spinLift, twoFormClifford_eq, symbolComplex, clifford, skewMatrix,
      Fin.sum_univ_succ] <;>
    ring

private theorem spinLift_commutator_2 (v : Fin 6 → ℝ) :
    spinLift v * clifford 2 - clifford 2 * spinLift v =
      symbolComplex (fun i => ((skewMatrix v) i 2 : ℂ)) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [spinLift, twoFormClifford_eq, symbolComplex, clifford, skewMatrix,
      Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem spinLift_commutator_3 (v : Fin 6 → ℝ) :
    spinLift v * clifford 3 - clifford 3 * spinLift v =
      symbolComplex (fun i => ((skewMatrix v) i 3 : ℂ)) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [spinLift, twoFormClifford_eq, symbolComplex, clifford, skewMatrix,
      Fin.sum_univ_succ] <;>
    ring

theorem spinLift_commutator (v : Fin 6 → ℝ) (k : Fin 4) :
    spinLift v * clifford k - clifford k * spinLift v =
      symbolComplex (fun i => ((skewMatrix v) i k : ℂ)) := by
  fin_cases k
  · exact spinLift_commutator_0 v
  · exact spinLift_commutator_1 v
  · exact spinLift_commutator_2 v
  · exact spinLift_commutator_3 v

/-- Matrix action on the underlying real normed spinor fiber. The action itself
is complex-linear; restriction of scalars permits real base differentiation. -/
def matrixAction (A : SpinMatrix) : SpinorFiber →L[ℝ] SpinorFiber :=
  (A.toEuclideanLin.restrictScalars ℝ).toContinuousLinearMap

@[simp] theorem matrixAction_apply (A : SpinMatrix) (ψ : SpinorFiber) :
    matrixAction A ψ = A.toEuclideanLin ψ := rfl

@[simp] theorem matrixAction_add (A B : SpinMatrix) :
    matrixAction (A + B) = matrixAction A + matrixAction B := by
  ext ψ
  simp [matrixAction]

@[simp] theorem matrixAction_smul (r : ℝ) (A : SpinMatrix) :
    matrixAction (r • A) = r • matrixAction A := by
  ext ψ
  simp [matrixAction, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.smul_mulVec]

@[simp] theorem matrixAction_mul (A B : SpinMatrix) :
    matrixAction (A * B) = (matrixAction A).comp (matrixAction B) := by
  ext ψ
  simp [Matrix.toLpLin_mul_same]

/-- The matrix action is continuous and real-linear in its matrix. -/
def matrixActionCLM : SpinMatrix →L[ℝ] (SpinorFiber →L[ℝ] SpinorFiber) :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixAction
      map_add' := matrixAction_add
      map_smul' := matrixAction_smul }

/-- The infinitesimal spin lift as a continuous real-linear map. -/
def spinLiftCLM : (Fin 6 → ℝ) →L[ℝ] SpinMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := spinLift
      map_add' := by
        intro v w
        simp [spinLift, twoFormClifford, add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := by
        intro r v
        simp only [spinLift, twoFormClifford_eq, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, mul_smul]
        simp only [← smul_assoc]
        ext i j
        simp [Matrix.smul_apply]
        ring }

/-- Spin-c Lie algebra coordinates: six real rotation coefficients and one
complex determinant-line coefficient. -/
abbrev SpinCCoefficients := (Fin 6 → ℝ) × ℂ

/-- Infinitesimal spin-c action, with the determinant-line factor `1/2`. -/
def spinCMatrix (u : SpinCCoefficients) : SpinMatrix :=
  spinLift u.1 + (u.2 / 2) • (1 : SpinMatrix)

def spinCMatrixCLM : SpinCCoefficients →L[ℝ] SpinMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := spinCMatrix
      map_add' := by
        intro u v
        change spinLiftCLM (u.1 + v.1) + ((u.2 + v.2) / 2) • (1 : SpinMatrix) = _
        simp only [map_add, add_div, add_smul, spinCMatrix]
        change spinLift u.1 + spinLift v.1 +
          ((u.2 / 2) • 1 + (v.2 / 2) • 1) = _
        abel
      map_smul' := by
        intro r u
        change spinLiftCLM (r • u.1) + ((r • u.2) / 2) • (1 : SpinMatrix) = _
        simp only [map_smul, spinCMatrix]
        change r • spinLift u.1 + ((r • u.2) / 2) • (1 : SpinMatrix) = _
        rw [smul_add]
        congr 1
        rw [← smul_assoc]
        congr 1
        simp [mul_div_assoc] }

/-- Continuous real-linear infinitesimal action on the actual spinor fiber. -/
def spinCAction : SpinCCoefficients →L[ℝ] (SpinorFiber →L[ℝ] SpinorFiber) :=
  matrixActionCLM.comp spinCMatrixCLM

@[simp] theorem spinCAction_eq (u : SpinCCoefficients) :
    spinCAction u = matrixAction (spinCMatrix u) := rfl

/-- Actual matrix entries of an endomorphism in the standard orthonormal
four-frame. -/
def realEndMatrix (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => T (EuclideanSpace.single j 1) i

def realEndMatrixCLM :
    (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) →L[ℝ]
      Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := realEndMatrix
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- The six independent real coefficients in a metric column connection. -/
def rotationCoefficients :
    (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) →L[ℝ] (Fin 6 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T p => realEndMatrix T (pairFirst p) (pairSecond p)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem realEndMatrix_skew
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) (i j : Fin 4) :
    realEndMatrix T j i = -realEndMatrix T i j := by
  change star T = -T at hT
  have h := T.adjoint_inner_left (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  rw [← ContinuousLinearMap.star_eq_adjoint, hT] at h
  simpa [realEndMatrix, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right] using h.symm

/-- Extracting the six coefficients loses no information for an actual
skew-adjoint tangent endomorphism. -/
theorem skewMatrix_rotationCoefficients
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) :
    skewMatrix (rotationCoefficients T) = realEndMatrix T :=
  skewMatrix_entries _ (realEndMatrix_skew hT)

theorem realEndMatrix_toEuclideanLin
    (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    (realEndMatrix T).toEuclideanLin = T.toLinearMap := by
  apply (PiLp.basisFun 2 ℝ (Fin 4)).ext
  intro i
  ext j
  simp [realEndMatrix, Matrix.toLpLin_apply, PiLp.basisFun_apply,
    EuclideanSpace.single]

/-- The commutant of the actual four-dimensional complex Clifford representation
consists of scalar matrices. This finite-dimensional uniqueness result will
identify a differentiated spin connection from its Clifford and determinant laws. -/
theorem clifford_commutant_scalar (B : SpinMatrix)
    (hB : ∀ i, B * clifford i = clifford i * B) :
    B = (B 0 0) • (1 : SpinMatrix) := by
  have h01 : B * (clifford 0 * clifford 1) = (clifford 0 * clifford 1) * B := by
    rw [← mul_assoc, hB, mul_assoc, hB, ← mul_assoc]
  have h23 : B * (clifford 2 * clifford 3) = (clifford 2 * clifford 3) * B := by
    rw [← mul_assoc, hB, mul_assoc, hB, ← mul_assoc]
  have hI {z : ℂ} (h : z * Complex.I = -(Complex.I * z)) : z = 0 := by
    rw [mul_comm Complex.I z] at h
    exact (mul_eq_zero.mp (CharZero.eq_neg_self_iff.mp h)).resolve_right Complex.I_ne_zero
  have hI' {z : ℂ} (h : -(z * Complex.I) = Complex.I * z) : z = 0 := by
    apply hI
    rw [mul_comm Complex.I z] at h ⊢
    exact h.symm
  have hoff (i j : Fin 4) (hij : i ≠ j) : B i j = 0 := by
    have h1 := congrArg (fun A : SpinMatrix => A i j) h01
    have h2 := congrArg (fun A : SpinMatrix => A i j) h23
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      first
      | exact hI (by simpa [clifford, Matrix.mul_apply, Fin.sum_univ_succ] using h1)
      | exact hI (by simpa [clifford, Matrix.mul_apply, Fin.sum_univ_succ] using h2)
      | exact hI' (by simpa [clifford, Matrix.mul_apply, Fin.sum_univ_succ] using h1)
      | exact hI' (by simpa [clifford, Matrix.mul_apply, Fin.sum_univ_succ] using h2)
  have h02 := congrArg (fun A : SpinMatrix => A 0 2) (hB 1)
  have h01' := congrArg (fun A : SpinMatrix => A 0 1) (hB 3)
  have h13 := congrArg (fun A : SpinMatrix => A 1 3) (hB 1)
  simp [clifford, Matrix.mul_apply, Fin.sum_univ_succ] at h02 h01' h13
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hoff, ← h02, ← h01', ← h13]

/-- The trace on the actual positive-chirality block. -/
def positiveTrace (B : SpinMatrix) : ℂ := Matrix.trace (positiveMatrix B)

@[simp] theorem positiveTrace_eq (B : SpinMatrix) : positiveTrace B = B 0 0 + B 3 3 := by
  simp [positiveTrace, positiveMatrix, Matrix.trace, Matrix.diag, Matrix.submatrix,
    Fin.sum_univ_succ]

/-- The infinitesimal determinant character of the chosen half-connection is
exactly its determinant coefficient. -/
theorem positiveTrace_spinCMatrix (u : SpinCCoefficients) :
    positiveTrace (spinCMatrix u) = u.2 := by
  simp [positiveTrace_eq, spinCMatrix, spinLift, twoFormClifford_eq, clifford]
  ring

/-- A matrix satisfying Clifford compatibility and the correct infinitesimal
determinant character is uniquely the prescribed spin-c connection coefficient. -/
theorem spinCMatrix_unique (B : SpinMatrix) (u : SpinCCoefficients)
    (hcliff : ∀ i, B * clifford i - clifford i * B =
      spinCMatrix u * clifford i - clifford i * spinCMatrix u)
    (hdet : positiveTrace B = u.2) : B = spinCMatrix u := by
  have hc : ∀ i, (B - spinCMatrix u) * clifford i = clifford i * (B - spinCMatrix u) := by
    intro i
    apply sub_eq_zero.mp
    calc
      _ = (B * clifford i - clifford i * B) -
          (spinCMatrix u * clifford i - clifford i * spinCMatrix u) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr (hcliff i)
  have h := clifford_commutant_scalar (B - spinCMatrix u) hc
  have ht := congrArg positiveTrace h
  simp only [positiveTrace_eq, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at ht
  have hd := positiveTrace_spinCMatrix u
  simp only [positiveTrace_eq] at hd hdet
  have hz : (B - spinCMatrix u) 0 0 = 0 := by
    change B 0 0 - spinCMatrix u 0 0 = 0
    linear_combination (hdet - hd - ht) / 2
  rw [hz, zero_smul] at h
  exact sub_eq_zero.mp h

/-- The canonical tangent representation, regarded as a continuous real map. -/
def spinCTangentCLM (g : CliffordSpinC4) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (spinCTangentIsometry g).toContinuousLinearEquiv.toContinuousLinearMap

/-- Conjugation of a tangent endomorphism by the actual positive orthogonal action. -/
def spinCTangentConjugate (g : CliffordSpinC4)
    (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (spinCTangentCLM g).comp (T.comp (spinCTangentCLM g⁻¹))

end IndexTheory.Index.Spin4
