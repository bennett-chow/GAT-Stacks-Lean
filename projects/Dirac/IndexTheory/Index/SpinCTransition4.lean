import IndexTheory.Index.SpinCGroup4
import IndexTheory.Index.SpinCliffordCompatibility4
import Mathlib.Analysis.Matrix.Normed

/-!
# Differential covariance for genuine spin-c transitions

Transitions here take values in the actual central quotient constructed in
`SpinCGroup4`. Differentiability is required of their canonical matrix and
tangent representations. This local formulation does not assert a smooth
quotient manifold structure or construct local lifts of positive frame maps.
-/

namespace IndexTheory.Index.Spin4

noncomputable section
open scoped Matrix ComplexConjugate
open DifferentialGeometry.Geometry.Connection
open TwoFormRepresentation4

-- Use the library elementwise matrix norm; it induces the existing matrix topology.
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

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
      simp [clifford, Matrix.mul_apply, Fin.sum_univ_succ] at h1 h2
      first | exact hI h1 | exact hI h2 | exact hI' h1 | exact hI' h2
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
theorem positiveTrace_spinCMatrix (u : SpinCCoefficients) : positiveTrace (spinCMatrix u) = u.2 := by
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

/-- Matrix multiplication as a continuous real bilinear map. The construction
uses finite-dimensional continuity and the existing entrywise matrix topology. -/
def complexMatrixMulCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ]
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)))

set_option backward.isDefEq.respectTransparency false in
/-- Product differentiation in the finite matrix topology, with no replacement
matrix norm instance. -/
theorem fderiv_complexMatrix_mul {n : ℕ}
    {A B : V → Matrix (Fin n) (Fin n) ℂ} {x : V}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (X : V) :
    fderiv ℝ (fun y => A y * B y) x X =
      fderiv ℝ A x X * B x + A x * fderiv ℝ B x X := by
  have hA' : HasFDerivAt (fun y => complexMatrixMulCLM n (A y))
      ((complexMatrixMulCLM n).comp (fderiv ℝ A x)) x :=
    (complexMatrixMulCLM n).hasFDerivAt.comp x hA.hasFDerivAt
  have h := hA'.clm_apply hB.hasFDerivAt
  change fderiv ℝ (fun y => complexMatrixMulCLM n (A y) (B y)) x X = _
  rw [h.fderiv]
  change A x * fderiv ℝ B x X + fderiv ℝ A x X * B x = _
  exact add_comm _ _

/-- The canonical tangent representation, regarded as a continuous real map. -/
def spinCTangentCLM (g : CliffordSpinC4) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (spinCTangentIsometry g).toContinuousLinearEquiv.toContinuousLinearMap

set_option backward.isDefEq.respectTransparency false in
/-- Differentiate genuine spin-c Clifford covariance. The derivative of the
spinor representation is not assumed to satisfy an intertwining law. -/
theorem spinC_differentiated_covariance {g : V → CliffordSpinC4} {x : V}
    (hU : DifferentiableAt ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (hR : DifferentiableAt ℝ (fun y => spinCTangentCLM (g y)) x)
    (X : V) (v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x X * symbol v =
      symbol (fderiv ℝ (fun y => spinCTangentCLM (g y)) x X v) *
        (spinCMatrixRepresentation (g x) : SpinMatrix) +
      symbol (spinCTangentIsometry (g x) v) *
        fderiv ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x X := by
  let U := fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)
  let R := fun y => spinCTangentCLM (g y)
  have hRv := hR.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hS : HasFDerivAt (fun y => symbol (R y v))
      (symbol.toContinuousLinearMap.comp
        ((R x).comp (0 : V →L[ℝ] EuclideanSpace ℝ (Fin 4)) + (fderiv ℝ R x).flip v)) x :=
    symbol.toContinuousLinearMap.hasFDerivAt.comp x hRv
  have hs : fderiv ℝ (fun y => symbol (R y v)) x X = symbol (fderiv ℝ R x X v) := by
    rw [hS.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add, LinearMap.coe_toContinuousLinearMap']
  have hfun : (fun y => U y * symbol v) = (fun y => symbol (R y v) * U y) :=
    funext fun y => spinCMatrixRepresentation_covariance (g y) v
  have hd := congrArg (fun f : V → SpinMatrix => fderiv ℝ f x X) hfun
  rw [fderiv_complexMatrix_mul hU (differentiableAt_const _),
    fderiv_complexMatrix_mul hS.differentiableAt hU, fderiv_const_apply, zero_apply,
    mul_zero, add_zero, hs] at hd
  exact hd

/-- The right logarithmic derivative of a genuine transition's matrix representation. -/
def spinCLogDerivative (g : V → CliffordSpinC4) (x X : V) : SpinMatrix :=
  fderiv ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x X *
    (spinCMatrixRepresentation (g x)⁻¹ : SpinMatrix)

/-- The right logarithmic derivative in the actual tangent representation. -/
def spinCTangentLogDerivative (g : V → CliffordSpinC4) (x X : V) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (fderiv ℝ (fun y => spinCTangentCLM (g y)) x X).comp (spinCTangentCLM (g x)⁻¹)

/-- The differentiated spin action induces exactly the differentiated tangent
action under Clifford commutators. -/
theorem spinCLogDerivative_clifford {g : V → CliffordSpinC4} {x : V}
    (hU : DifferentiableAt ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (hR : DifferentiableAt ℝ (fun y => spinCTangentCLM (g y)) x)
    (X : V) (v : EuclideanSpace ℝ (Fin 4)) :
    spinCLogDerivative g x X * symbol v - symbol v * spinCLogDerivative g x X =
      symbol (spinCTangentLogDerivative g x X v) := by
  let U : SpinMatrix := spinCMatrixRepresentation (g x)
  let W : SpinMatrix := spinCMatrixRepresentation (g x)⁻¹
  let dU : SpinMatrix := fderiv ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x X
  let w := spinCTangentCLM (g x)⁻¹ v
  have hUW : U * W = 1 := by
    change ((spinCMatrixRepresentation (g x) * spinCMatrixRepresentation (g x)⁻¹ : unitary SpinMatrix) :
      SpinMatrix) = 1
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hRw : spinCTangentIsometry (g x) w = v := by
    change (spinCTangentIsometry (g x) * spinCTangentIsometry (g x)⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hWv : W * symbol v = symbol w * W :=
    spinCMatrixRepresentation_covariance (g x)⁻¹ v
  have hd := spinC_differentiated_covariance hU hR X w
  rw [hRw] at hd
  change dU * symbol w = symbol (spinCTangentLogDerivative g x X v) * U + symbol v * dU at hd
  change (dU * W) * symbol v - symbol v * (dU * W) = _
  rw [mul_assoc dU W, hWv, ← mul_assoc dU (symbol w), hd, add_mul]
  rw [mul_assoc _ U W, hUW, mul_one]
  simp only [mul_assoc]
  abel

/-- Differentiating the actual orthogonal tangent representation produces a
skew-adjoint logarithmic derivative, as required by the spin lift. -/
theorem spinCTangentLogDerivative_skew {g : V → CliffordSpinC4} {x : V}
    (hR : DifferentiableAt ℝ (fun y => spinCTangentCLM (g y)) x) (X : V) :
    spinCTangentLogDerivative g x X ∈
      skewAdjoint.submodule ℝ (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  let R := fun y => spinCTangentCLM (g y)
  have hr (v w : EuclideanSpace ℝ (Fin 4)) :
      inner ℝ (R x v) (fderiv ℝ R x X w) +
        inner ℝ (fderiv ℝ R x X v) (R x w) = 0 := by
    have hv := hR.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have hw := hR.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have h := fderiv_inner_apply ℝ hv.differentiableAt hw.differentiableAt X
    have hf : (fun y => inner ℝ (R y v) (R y w)) = (fun _ => inner ℝ v w) :=
      funext fun y => (spinCTangentIsometry (g y)).inner_map_map v w
    change fderiv ℝ (fun y => inner ℝ (R y v) (R y w)) x X = _ at h
    rw [hf, fderiv_const_apply, zero_apply, hv.fderiv, hw.fderiv] at h
    simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add] using h.symm
  have hRinv (v : EuclideanSpace ℝ (Fin 4)) : R x (spinCTangentCLM (g x)⁻¹ v) = v := by
    change (spinCTangentIsometry (g x) * spinCTangentIsometry (g x)⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  change star (spinCTangentLogDerivative g x X) = -spinCTangentLogDerivative g x X
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    neg_apply, inner_neg_left]
  have h := hr (spinCTangentCLM (g x)⁻¹ v) (spinCTangentCLM (g x)⁻¹ w)
  rw [hRinv, hRinv] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Positive-block extraction is continuous and real-linear in the existing
matrix topology. -/
def positiveMatrixCLM : SpinMatrix →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := positiveMatrix
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def complexMatrixEntryCLM (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The derivative of a two-dimensional complex determinant, taken in a real
base direction, expressed in the actual matrix entries. -/
theorem fderiv_complexMatrix_det_two {A : V → Matrix (Fin 2) (Fin 2) ℂ} {x : V}
    (hA : DifferentiableAt ℝ A x) (X : V) :
    fderiv ℝ (fun y => (A y).det) x X =
      fderiv ℝ A x X 0 0 * A x 1 1 + A x 0 0 * fderiv ℝ A x X 1 1 -
        fderiv ℝ A x X 0 1 * A x 1 0 - A x 0 1 * fderiv ℝ A x X 1 0 := by
  have he (i j : Fin 2) :=
    (complexMatrixEntryCLM 2 i j).hasFDerivAt.comp x hA.hasFDerivAt
  have hd := ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  rw [show (fun y => (A y).det) =
    (fun y => complexMatrixEntryCLM 2 0 0 (A y) * complexMatrixEntryCLM 2 1 1 (A y) -
      complexMatrixEntryCLM 2 0 1 (A y) * complexMatrixEntryCLM 2 1 0 (A y)) from
        funext fun y => Matrix.det_fin_two (A y)]
  erw [hd.fderiv]
  change A x 0 0 * fderiv ℝ A x X 1 1 + A x 1 1 * fderiv ℝ A x X 0 0 -
    (A x 0 1 * fderiv ℝ A x X 1 0 + A x 1 0 * fderiv ℝ A x X 0 1) = _
  ring

/-- The positive block of a product agrees with the product of blocks when the
right factor preserves the actual chirality. -/
theorem positiveMatrix_mul_right (A B : SpinMatrix)
    (hB : chirality * B = B * chirality) :
    positiveMatrix (A * B) = positiveMatrix A * positiveMatrix B := by
  have h10 := congrArg (fun M : SpinMatrix => M 1 0) hB
  have h20 := congrArg (fun M : SpinMatrix => M 2 0) hB
  have h13 := congrArg (fun M : SpinMatrix => M 1 3) hB
  have h23 := congrArg (fun M : SpinMatrix => M 2 3) hB
  simp [chirality_eq, Matrix.mul_apply, Fin.sum_univ_succ] at h10 h20 h13 h23
  have hz10 : B 1 0 = 0 := CharZero.neg_eq_self_iff.mp h10
  have hz20 : B 2 0 = 0 := CharZero.neg_eq_self_iff.mp h20
  have hz13 : B 1 3 = 0 := CharZero.neg_eq_self_iff.mp h13
  have hz23 : B 2 3 = 0 := CharZero.neg_eq_self_iff.mp h23
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [positiveMatrix, Matrix.submatrix, Matrix.mul_apply, Fin.sum_univ_succ,
      hz10, hz20, hz13, hz23]

private theorem det_two_derivative_trace (A B C : Matrix (Fin 2) (Fin 2) ℂ)
    (hAB : A * B = 1) :
    C 0 0 * A 1 1 + A 0 0 * C 1 1 - C 0 1 * A 1 0 - A 0 1 * C 1 0 =
      A.det * Matrix.trace (C * B) := by
  have hadj : A.adjugate = A.det • B := by
    have h := congrArg (fun D : Matrix (Fin 2) (Fin 2) ℂ => D * B) (Matrix.adjugate_mul A)
    simpa only [mul_assoc, hAB, mul_one, smul_mul_assoc, one_mul] using h
  calc
    _ = Matrix.trace (C * A.adjugate) := by
      simp [Matrix.adjugate_fin_two, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_succ]
      ring
    _ = _ := by rw [hadj, mul_smul_comm, Matrix.trace_smul]; rfl

/-- The logarithmic derivative of the actual determinant character equals the
positive spinor trace. In particular the determinant half-factor is derived
from the actual chiral determinant, not imposed on an arbitrary lift. -/
theorem spinCLogDerivative_determinant {g : V → CliffordSpinC4} {x : V}
    (hU : DifferentiableAt ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (X : V) :
    fderiv ℝ (fun y => (spinCDeterminant (g y) : ℂ)) x X =
      (spinCDeterminant (g x) : ℂ) * positiveTrace (spinCLogDerivative g x X) := by
  let U := fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)
  let W : SpinMatrix := spinCMatrixRepresentation (g x)⁻¹
  have hUW : U x * W = 1 := by
    change ((spinCMatrixRepresentation (g x) * spinCMatrixRepresentation (g x)⁻¹ : unitary SpinMatrix) :
      SpinMatrix) = 1
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hpos := positiveMatrixCLM.hasFDerivAt.comp x hU.hasFDerivAt
  have hpd : fderiv ℝ (fun y => positiveMatrix (U y)) x X =
      positiveMatrix (fderiv ℝ U x X) := by
    erw [hpos.fderiv]
    rfl
  have hf : (fun y => (spinCDeterminant (g y) : ℂ)) =
      (fun y => (positiveMatrix (U y)).det) :=
    funext fun y => (spinCMatrixRepresentation_chiral_det (g y)).1.symm
  have hinv : positiveMatrix (U x) * positiveMatrix W = 1 := by
    rw [← positiveMatrix_mul_right _ _ (spinCMatrixRepresentation_chirality (g x)⁻¹), hUW]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [positiveMatrix, Matrix.submatrix, Matrix.one_apply]
  have hpos' : DifferentiableAt ℝ (fun y => positiveMatrix (U y)) x := hpos.differentiableAt
  erw [hf, fderiv_complexMatrix_det_two hpos', hpd,
    det_two_derivative_trace _ _ _ hinv]
  rw [show (positiveMatrix (U x)).det = (spinCDeterminant (g x) : ℂ) from
    (spinCMatrixRepresentation_chiral_det (g x)).1]
  congr 1
  rw [← positiveMatrix_mul_right _ _ (spinCMatrixRepresentation_chirality (g x)⁻¹)]
  rfl

/-- The right logarithmic derivative of the actual determinant character. -/
def spinCDeterminantLogDerivative (g : V → CliffordSpinC4) (x X : V) : ℂ :=
  (spinCDeterminant (g x) : ℂ)⁻¹ *
    fderiv ℝ (fun y => (spinCDeterminant (g y) : ℂ)) x X

/-- The infinitesimal determinant comparison on genuine spin-c transitions. -/
theorem positiveTrace_spinCLogDerivative {g : V → CliffordSpinC4} {x : V}
    (hU : DifferentiableAt ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (X : V) :
    positiveTrace (spinCLogDerivative g x X) = spinCDeterminantLogDerivative g x X := by
  have h := congrArg (fun z : ℂ => (spinCDeterminant (g x) : ℂ)⁻¹ * z)
    (spinCLogDerivative_determinant hU X)
  simpa only [spinCDeterminantLogDerivative, ← mul_assoc,
    inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul] using h.symm

/-- The differentiated genuine quotient representation is precisely the
Cartan spin lift plus one half of the determinant logarithmic derivative.
Both the rotational and central terms are derived from the actual actions. -/
theorem spinCLogDerivative_eq_spinCMatrix {g : V → CliffordSpinC4} {x : V}
    (hU : DifferentiableAt ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (hR : DifferentiableAt ℝ (fun y => spinCTangentCLM (g y)) x) (X : V) :
    spinCLogDerivative g x X =
      spinCMatrix (rotationCoefficients (spinCTangentLogDerivative g x X),
        spinCDeterminantLogDerivative g x X) := by
  apply spinCMatrix_unique
  · intro i
    have hs : symbol (EuclideanSpace.single i 1) = clifford i := by
      rw [← representation_symbol]
      exact representation_basis i
    have h := spinCMatrix_symbol_commutator
      (rotationCoefficients (spinCTangentLogDerivative g x X),
        spinCDeterminantLogDerivative g x X) (EuclideanSpace.single i 1)
    rw [hs, skewMatrix_rotationCoefficients (spinCTangentLogDerivative_skew hR X),
      realEndMatrix_toEuclideanLin] at h
    rw [← hs, spinCLogDerivative_clifford hU hR]
    simpa only [hs, ContinuousLinearMap.coe_coe] using h.symm
  · exact positiveTrace_spinCLogDerivative hU X

private theorem positiveTrace_eq_half (A : SpinMatrix) :
    positiveTrace A = (Matrix.trace A + supertrace A) / 2 := by
  simp [positiveTrace_eq, Matrix.trace, Matrix.diag, Fin.sum_univ_succ, supertrace_eq]
  ring

/-- The positive chiral trace is invariant under the genuine spin-c action. -/
theorem positiveTrace_spinC_conjugate (g : CliffordSpinC4) (A : SpinMatrix) :
    positiveTrace ((spinCMatrixRepresentation g : SpinMatrix) * A *
      (spinCMatrixRepresentation g⁻¹ : SpinMatrix)) = positiveTrace A := by
  have hinv : (spinCMatrixRepresentation g⁻¹ : SpinMatrix) *
      (spinCMatrixRepresentation g : SpinMatrix) = 1 := by
    change ((spinCMatrixRepresentation g⁻¹ * spinCMatrixRepresentation g : unitary SpinMatrix) :
      SpinMatrix) = 1
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [positiveTrace_eq_half, positiveTrace_eq_half, spinCMatrixRepresentation_supertrace]
  rw [Matrix.trace_mul_cycle, hinv, one_mul]

/-- Conjugation of a tangent endomorphism by the actual positive orthogonal action. -/
def spinCTangentConjugate (g : CliffordSpinC4)
    (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (spinCTangentCLM g).comp (T.comp (spinCTangentCLM g⁻¹))

private theorem spinCTangentCLM_star (g : CliffordSpinC4) :
    star (spinCTangentCLM g) = spinCTangentCLM g⁻¹ := by
  unfold spinCTangentCLM
  rw [map_inv]
  exact (spinCTangentIsometry g).star_eq_symm

/-- Orthogonal conjugation preserves the actual skew-adjoint Lie algebra. -/
theorem spinCTangentConjugate_skew (g : CliffordSpinC4)
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) :
    spinCTangentConjugate g T ∈ skewAdjoint.submodule ℝ _ := by
  change star T = -T at hT
  change star (spinCTangentCLM g * (T * spinCTangentCLM g⁻¹)) =
    -(spinCTangentCLM g * (T * spinCTangentCLM g⁻¹))
  rw [star_mul, star_mul, spinCTangentCLM_star, spinCTangentCLM_star, inv_inv, hT]
  apply ContinuousLinearMap.ext
  intro v
  change spinCTangentCLM g (-(T (spinCTangentCLM g⁻¹ v))) =
    -(spinCTangentCLM g (T (spinCTangentCLM g⁻¹ v)))
  exact map_neg _ _

private theorem spinCMatrix_rotation_commutator
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) (a : ℂ) (v : EuclideanSpace ℝ (Fin 4)) :
    spinCMatrix (rotationCoefficients T, a) * symbol v -
      symbol v * spinCMatrix (rotationCoefficients T, a) = symbol (T v) := by
  have h := spinCMatrix_symbol_commutator (rotationCoefficients T, a) v
  rw [skewMatrix_rotationCoefficients hT, realEndMatrix_toEuclideanLin] at h
  simpa only [ContinuousLinearMap.coe_coe] using h

/-- The genuine spin-c representation intertwines the rotational Lie action.
The central determinant coefficient stays fixed under this conjugation. -/
theorem spinCMatrix_conjugate (g : CliffordSpinC4)
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) (a : ℂ) :
    (spinCMatrixRepresentation g : SpinMatrix) * spinCMatrix (rotationCoefficients T, a) *
      (spinCMatrixRepresentation g⁻¹ : SpinMatrix) =
        spinCMatrix (rotationCoefficients (spinCTangentConjugate g T), a) := by
  let U : SpinMatrix := spinCMatrixRepresentation g
  let W : SpinMatrix := spinCMatrixRepresentation g⁻¹
  let B := spinCMatrix (rotationCoefficients T, a)
  have hUW : U * W = 1 := by
    change ((spinCMatrixRepresentation g * spinCMatrixRepresentation g⁻¹ : unitary SpinMatrix) :
      SpinMatrix) = 1
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hc (v : EuclideanSpace ℝ (Fin 4)) :
      (U * B * W) * symbol v - symbol v * (U * B * W) =
        symbol (spinCTangentConjugate g T v) := by
    let w := spinCTangentCLM g⁻¹ v
    have hWv : W * symbol v = symbol w * W := spinCMatrixRepresentation_covariance g⁻¹ v
    have hRw : spinCTangentIsometry g w = v := by
      change (spinCTangentIsometry g * spinCTangentIsometry g⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have hUv : U * symbol w = symbol v * U := by
      simpa only [hRw] using spinCMatrixRepresentation_covariance g w
    calc
      _ = U * (B * symbol w - symbol w * B) * W := by
        rw [mul_assoc (U * B) W, hWv]
        rw [← mul_assoc (symbol v) (U * B) W, ← mul_assoc (symbol v) U B, ← hUv]
        noncomm_ring
      _ = U * symbol (T w) * W := by rw [spinCMatrix_rotation_commutator hT a w]
      _ = symbol (spinCTangentIsometry g (T w)) := by
        rw [spinCMatrixRepresentation_covariance g, mul_assoc, hUW, mul_one]
      _ = _ := rfl
  apply spinCMatrix_unique
  · intro i
    have hs : symbol (EuclideanSpace.single i 1) = clifford i := by
      rw [← representation_symbol]
      exact representation_basis i
    have h := spinCMatrix_rotation_commutator (spinCTangentConjugate_skew g hT) a
      (EuclideanSpace.single i 1)
    rw [hs] at h
    rw [← hs, hc]
    simpa only [hs] using h.symm
  · rw [positiveTrace_spinC_conjugate, positiveTrace_spinCMatrix]

/-- The differentiated connection transformation for the actual spin lift.
The tangent connection transforms by `R T R⁻¹ - dR R⁻¹`, while the determinant
connection transforms by `a - δ⁻¹ dδ`. -/
theorem spinCMatrix_connection_transition {g : V → CliffordSpinC4} {x : V}
    (hU : DifferentiableAt ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (hR : DifferentiableAt ℝ (fun y => spinCTangentCLM (g y)) x)
    (X : V) {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) (a : ℂ) :
    fderiv ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x X +
      spinCMatrix (rotationCoefficients
        (spinCTangentConjugate (g x) T - spinCTangentLogDerivative g x X),
        a - spinCDeterminantLogDerivative g x X) *
        (spinCMatrixRepresentation (g x) : SpinMatrix) =
      (spinCMatrixRepresentation (g x) : SpinMatrix) * spinCMatrix (rotationCoefficients T, a) := by
  let U : SpinMatrix := spinCMatrixRepresentation (g x)
  let W : SpinMatrix := spinCMatrixRepresentation (g x)⁻¹
  let dU : SpinMatrix := fderiv ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x X
  have hWU : W * U = 1 := by
    change ((spinCMatrixRepresentation (g x)⁻¹ * spinCMatrixRepresentation (g x) : unitary SpinMatrix) :
      SpinMatrix) = 1
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have hsplit : spinCMatrix (rotationCoefficients
      (spinCTangentConjugate (g x) T - spinCTangentLogDerivative g x X),
      a - spinCDeterminantLogDerivative g x X) =
    spinCMatrix (rotationCoefficients (spinCTangentConjugate (g x) T), a) -
      spinCMatrix (rotationCoefficients (spinCTangentLogDerivative g x X),
        spinCDeterminantLogDerivative g x X) := by
    rw [map_sub]
    change spinCMatrixCLM
      ((rotationCoefficients (spinCTangentConjugate (g x) T), a) -
        (rotationCoefficients (spinCTangentLogDerivative g x X), spinCDeterminantLogDerivative g x X)) = _
    exact map_sub spinCMatrixCLM _ _
  rw [hsplit, ← spinCMatrix_conjugate (g x) hT a, ← spinCLogDerivative_eq_spinCMatrix hU hR X]
  change dU + (U * spinCMatrix (rotationCoefficients T, a) * W - dU * W) * U = _
  rw [sub_mul, mul_assoc _ W U, mul_assoc dU W U, hWU, mul_one, mul_one]
  abel

/-- The transformed tangent connection is an actual continuous one-form in
the direction variable. It uses the canonical tangent action of the lift. -/
def spinCTransformTangentConnection (g : V → CliffordSpinC4)
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (x : V) : V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let comp := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
  (comp (spinCTangentCLM (g x))).comp ((comp.flip (spinCTangentCLM (g x)⁻¹)).comp (A x)) -
    (comp.flip (spinCTangentCLM (g x)⁻¹)).comp
      (fderiv ℝ (fun y => spinCTangentCLM (g y)) x)

/-- The determinant connection transformation for the same genuine lift. -/
def spinCTransformDeterminantConnection (g : V → CliffordSpinC4)
    (α : V → V →L[ℝ] ℂ) (x : V) : V →L[ℝ] ℂ :=
  α x - (spinCDeterminant (g x) : ℂ)⁻¹ •
    fderiv ℝ (fun y => (spinCDeterminant (g y) : ℂ)) x

@[simp] theorem spinCTransformTangentConnection_apply (g : V → CliffordSpinC4)
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (x X : V) :
    spinCTransformTangentConnection g A x X =
      spinCTangentConjugate (g x) (A x X) - spinCTangentLogDerivative g x X := rfl

@[simp] theorem spinCTransformDeterminantConnection_apply (g : V → CliffordSpinC4)
    (α : V → V →L[ℝ] ℂ) (x X : V) :
    spinCTransformDeterminantConnection g α x X = α x X - spinCDeterminantLogDerivative g x X := rfl

/-- The actual upstream `d+A` covariant derivative transforms under a genuine
variable spin-c lift. This is an operator identity on differentiable sections,
not a parallel-map assumption added to the lift's data. -/
theorem spinC_connection_covariantDerivative
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (α : V → V →L[ℝ] ℂ) {g : V → CliffordSpinC4} {s : V → SpinorFiber} {x : V}
    (hU : DifferentiableAt ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (hR : DifferentiableAt ℝ (fun y => spinCTangentCLM (g y)) x)
    (hs : DifferentiableAt ℝ s x) (X : V)
    (hA : A x X ∈ skewAdjoint.submodule ℝ _) :
    connectionFormCovDeriv
      (tangentSpinConnection (spinCTransformTangentConnection g A)
        (spinCTransformDeterminantConnection g α))
      (fun y => spinCFiberRepresentation (g y) (s y)) X x =
      spinCFiberRepresentation (g x) (connectionFormCovDeriv (tangentSpinConnection A α) s X x) := by
  let U := fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)
  let B := spinCMatrix (rotationCoefficients (A x X), α x X)
  let B' := spinCMatrix (rotationCoefficients
    (spinCTangentConjugate (g x) (A x X) - spinCTangentLogDerivative g x X),
    α x X - spinCDeterminantLogDerivative g x X)
  have hprod := (matrixActionCLM.hasFDerivAt.comp x hU.hasFDerivAt).clm_apply hs.hasFDerivAt
  have htrans := congrArg (fun C : SpinMatrix => matrixAction C (s x))
    (spinCMatrix_connection_transition hU hR X hA (α x X))
  change matrixAction (fderiv ℝ U x X + B' * U x) (s x) = matrixAction (U x * B) (s x) at htrans
  simp only [matrixAction_add, matrixAction_mul, add_apply, ContinuousLinearMap.comp_apply] at htrans
  change fderiv ℝ (fun y => spinCFiberRepresentation (g y) (s y)) x X +
    matrixAction B' (matrixAction (U x) (s x)) =
      matrixAction (U x) (fderiv ℝ s x X + matrixAction B (s x))
  have hf : (fun y => spinCFiberRepresentation (g y) (s y)) =
      (fun y => matrixActionCLM (U y) (s y)) := funext fun _ => rfl
  erw [hf, hprod.fderiv]
  change matrixAction (U x) (fderiv ℝ s x X) + matrixAction (fderiv ℝ U x X) (s x) +
    matrixAction B' (matrixAction (U x) (s x)) =
      matrixAction (U x) (fderiv ℝ s x X + matrixAction B (s x))
  rw [add_assoc, htrans, map_add]

/-- Clifford contraction of a covector is independent of the orthonormal frame.
This is the basis-change identity needed to descend the local Dirac expression. -/
theorem clifford_contraction_orthonormal
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] SpinorFiber) :
    (∑ i, cliffordAction (b i) (L (b i))) =
      ∑ i, matrixAction (clifford i) (L (EuclideanSpace.single i 1)) := by
  have hspan (v : EuclideanSpace ℝ (Fin 4)) :
      ∑ i, v i • EuclideanSpace.single i 1 = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hspan' (j : Fin 4) : ∑ i, b i j • b i = EuclideanSpace.single j 1 := by
    simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] using
      b.sum_repr' (EuclideanSpace.single j 1)
  have hc (v : EuclideanSpace ℝ (Fin 4)) (ψ : SpinorFiber) :
      cliffordAction v ψ = ∑ j, v j • cliffordAction (EuclideanSpace.single j 1) ψ := by
    calc
      _ = cliffordAction (∑ j, v j • EuclideanSpace.single j 1) ψ := by rw [hspan]
      _ = _ := by simp only [map_sum, map_smul, sum_apply, smul_apply]
  rw [show (∑ i, cliffordAction (b i) (L (b i))) =
    ∑ i, ∑ j, b i j • cliffordAction (EuclideanSpace.single j 1) (L (b i)) from
      Finset.sum_congr rfl (fun i _ => hc (b i) (L (b i)))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = cliffordAction (EuclideanSpace.single j 1) (∑ i, b i j • L (b i)) := by
      simp only [map_sum, map_smul]
    _ = cliffordAction (EuclideanSpace.single j 1) (L (∑ i, b i j • b i)) := by
      simp only [map_sum, map_smul]
    _ = cliffordAction (EuclideanSpace.single j 1) (L (EuclideanSpace.single j 1)) := by rw [hspan']
    _ = _ := by
      change matrixAction (symbol (EuclideanSpace.single j 1)) _ = _
      rw [← representation_symbol, representation_basis]

set_option maxHeartbeats 1000000 in
/-- Full covariance of the actual local moving-frame Dirac expression under
a genuine differentiable spin-c lift. The new tangent frame is the old frame
composed with the inverse canonical tangent action. -/
theorem spinC_localFrameDirac_covariance
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (α : V → V →L[ℝ] ℂ) (e : V → EuclideanSpace ℝ (Fin 4) →L[ℝ] V)
    {g : V → CliffordSpinC4} {s : V → SpinorFiber} {x : V}
    (hU : DifferentiableAt ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (hR : DifferentiableAt ℝ (fun y => spinCTangentCLM (g y)) x)
    (hs : DifferentiableAt ℝ s x) (hA : ∀ X, A x X ∈ skewAdjoint.submodule ℝ _) :
    localFrameDirac
      (tangentSpinConnection (spinCTransformTangentConnection g A)
        (spinCTransformDeterminantConnection g α))
      (fun y i => e y (spinCTangentIsometry (g y)⁻¹ (EuclideanSpace.single i 1)))
      (fun y => spinCFiberRepresentation (g y) (s y)) x =
      spinCFiberRepresentation (g x)
        (localFrameDirac (tangentSpinConnection A α)
          (fun y i => e y (EuclideanSpace.single i 1)) s x) := by
  let R := spinCTangentIsometry (g x)⁻¹
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).map R
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] SpinorFiber :=
    (fderiv ℝ s x + (tangentSpinConnection A α x).flip (s x)).comp (e x)
  have hL (v : EuclideanSpace ℝ (Fin 4)) : L v =
      connectionFormCovDeriv (tangentSpinConnection A α) s (e x v) x := rfl
  have hb (i : Fin 4) : b i = R (EuclideanSpace.single i 1) := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hrframe (i : Fin 4) : spinCTangentIsometry (g x) (b i) = EuclideanSpace.single i 1 := by
    rw [hb]
    change (spinCTangentIsometry (g x) * spinCTangentIsometry (g x)⁻¹) _ = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  unfold localFrameDirac
  simp_rw [spinC_connection_covariantDerivative A α hU hR hs _ (hA _)]
  have hterm (i : Fin 4) :
      matrixAction (clifford i) (spinCFiberRepresentation (g x) (L (b i))) =
        spinCFiberRepresentation (g x) (cliffordAction (b i) (L (b i))) := by
    have h := spinCFiberRepresentation_covariance (g x) (b i) (L (b i))
    rw [hrframe] at h
    have hsymbol := representation_basis i
    rw [representation_symbol] at hsymbol
    simpa only [fiberSymbol_eq, hsymbol, cliffordAction_apply, matrixAction_apply] using h.symm
  simp only [← hL]
  have hbi (i : Fin 4) : spinCTangentIsometry (g x)⁻¹ (EuclideanSpace.single i 1) = b i :=
    (hb i).symm
  simp only [hbi]
  simp_rw [hterm]
  rw [← map_sum, clifford_contraction_orthonormal b L]

/-- Clifford multiplication of vectors splits into the exterior product and
negative inner product, with the shared increasing-pair convention. -/
theorem symbol_mul_exterior (v w : EuclideanSpace ℝ (Fin 4)) :
    symbol v * symbol w =
      twoFormClifford (fun p => (wedgeCoordinates v.ofLp w.ofLp p : ℂ)) -
        (inner ℝ v w : ℂ) • (1 : SpinMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symbol, symbolComplex, twoFormClifford_eq, wedgeCoordinates,
      pairFirst, pairSecond, clifford, Matrix.mul_apply, Fin.sum_univ_succ,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Actual exterior-square action of the canonical spin-c tangent representation.
Via the Euclidean metric, it also acts on two-form coefficients. -/
def spinCTwoFormAction (g : CliffordSpinC4) (F : Fin 6 → ℂ) : Fin 6 → ℂ :=
  ((exteriorSquare (realEndMatrix (spinCTangentCLM g))).map Complex.ofRealHom).mulVec F

private theorem spinC_bivector_covariance (g : CliffordSpinC4) (q : Fin 6) :
    (spinCMatrixRepresentation g : SpinMatrix) * bivector q =
      twoFormClifford (fun p =>
        ((exteriorSquare (realEndMatrix (spinCTangentCLM g))) p q : ℂ)) *
          (spinCMatrixRepresentation g : SpinMatrix) := by
  let v := EuclideanSpace.single (pairFirst q) (1 : ℝ)
  let w := EuclideanSpace.single (pairSecond q) (1 : ℝ)
  have hv : symbol v = clifford (pairFirst q) := by
    rw [← representation_symbol, representation_basis]
  have hw : symbol w = clifford (pairSecond q) := by
    rw [← representation_symbol, representation_basis]
  have hi : inner ℝ (spinCTangentIsometry g v) (spinCTangentIsometry g w) = 0 := by
    rw [(spinCTangentIsometry g).inner_map_map]
    have hne : pairFirst q ≠ pairSecond q := by fin_cases q <;> decide
    simp [v, w, EuclideanSpace.inner_single_left, hne]
  have hprod : symbol (spinCTangentIsometry g v) * symbol (spinCTangentIsometry g w) =
      twoFormClifford (fun p =>
        ((exteriorSquare (realEndMatrix (spinCTangentCLM g))) p q : ℂ)) := by
    rw [symbol_mul_exterior, hi]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero]
    congr 1
    ext p
    simp only [wedgeCoordinates, exteriorSquare, realEndMatrix, spinCTangentCLM, v, w]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul]
    change ((spinCTangentIsometry g v) (pairFirst p) : ℂ) *
        ((spinCTangentIsometry g w) (pairSecond p) : ℂ) -
      ((spinCTangentIsometry g v) (pairSecond p) : ℂ) *
        ((spinCTangentIsometry g w) (pairFirst p) : ℂ) = _
    change _ = ((spinCTangentIsometry g v) (pairFirst p) : ℂ) *
        ((spinCTangentIsometry g w) (pairSecond p) : ℂ) -
      ((spinCTangentIsometry g w) (pairFirst p) : ℂ) *
        ((spinCTangentIsometry g v) (pairSecond p) : ℂ)
    ring
  rw [bivector, ← hv, ← hw, ← mul_assoc, spinCMatrixRepresentation_covariance,
    mul_assoc, spinCMatrixRepresentation_covariance, ← mul_assoc, hprod]

/-- Clifford action intertwines the genuine spin-c and exterior-square actions. -/
theorem spinC_twoFormClifford_covariance (g : CliffordSpinC4) (F : Fin 6 → ℂ) :
    (spinCMatrixRepresentation g : SpinMatrix) * twoFormClifford F =
      twoFormClifford (spinCTwoFormAction g F) *
        (spinCMatrixRepresentation g : SpinMatrix) := by
  simp only [twoFormClifford, Finset.mul_sum, Matrix.mul_smul]
  simp_rw [spinC_bivector_covariance, twoFormClifford]
  simp only [Finset.sum_mul, Finset.smul_sum, ← Matrix.smul_mul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_mul]
  congr 1
  rw [← Finset.sum_smul]
  congr 1
  simp only [spinCTwoFormAction, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Complex.ofRealHom]
  apply Finset.sum_congr rfl
  intro q _
  change F q * _ = _ * F q
  exact mul_comm _ _

/-- Conjugation form of exterior-square Clifford covariance. -/
theorem spinC_twoFormClifford_conjugate (g : CliffordSpinC4) (F : Fin 6 → ℂ) :
    (spinCMatrixRepresentation g : SpinMatrix) * twoFormClifford F *
      (spinCMatrixRepresentation g⁻¹ : SpinMatrix) =
        twoFormClifford (spinCTwoFormAction g F) := by
  rw [spinC_twoFormClifford_covariance, mul_assoc]
  simp

end
end IndexTheory.Index.Spin4
