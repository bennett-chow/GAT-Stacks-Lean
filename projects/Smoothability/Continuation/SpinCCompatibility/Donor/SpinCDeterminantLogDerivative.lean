import Continuation.SpinCCompatibility.Donor.SpinCTangentLogDerivative
import Continuation.SpinCCompatibility.Donor.SpinCSymbolCommutator

/-! Selected native SpinC declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/



namespace IndexTheory.Index.Spin4
noncomputable section
open scoped Matrix ComplexConjugate
open TwoFormRepresentation4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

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

theorem positiveMatrix_mul_right (A B : SpinMatrix)
    (hB : chirality * B = B * chirality) :
    positiveMatrix (A * B) = positiveMatrix A * positiveMatrix B := by
  have h10 := congrArg (fun M : SpinMatrix => M 1 0) hB
  have h20 := congrArg (fun M : SpinMatrix => M 2 0) hB
  have h13 := congrArg (fun M : SpinMatrix => M 1 3) hB
  have h23 := congrArg (fun M : SpinMatrix => M 2 3) hB
  simp only [chirality_eq, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.sum_univ_succ, zero_mul,
    Matrix.cons_val_succ, Fin.succ_zero_eq_one, neg_mul, one_mul,
    Fin.succ_one_eq_two, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_const_zero, add_zero, zero_add, mul_one,
    mul_zero, Matrix.cons_val,
    Finset.sum_singleton, Fin.reduceSucc] at h10 h20 h13 h23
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

theorem spinCLogDerivative_determinant {g : V → CliffordSpinC4} {x : V}
    (hU : DifferentiableAt ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (X : V) :
    fderiv ℝ (fun y => (spinCDeterminant (g y) : ℂ)) x X =
      (spinCDeterminant (g x) : ℂ) * positiveTrace (spinCLogDerivative g x X) := by
  let U := fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)
  let W : SpinMatrix := spinCMatrixRepresentation (g x)⁻¹
  have hUW : U x * W = 1 := by
    change ((spinCMatrixRepresentation (g x) * spinCMatrixRepresentation (g x)⁻¹ : unitary
      SpinMatrix) :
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

def spinCDeterminantLogDerivative (g : V → CliffordSpinC4) (x X : V) : ℂ :=
  (spinCDeterminant (g x) : ℂ)⁻¹ *
    fderiv ℝ (fun y => (spinCDeterminant (g y) : ℂ)) x X

theorem positiveTrace_spinCLogDerivative {g : V → CliffordSpinC4} {x : V}
    (hU : DifferentiableAt ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (X : V) :
    positiveTrace (spinCLogDerivative g x X) = spinCDeterminantLogDerivative g x X := by
  have h := congrArg (fun z : ℂ => (spinCDeterminant (g x) : ℂ)⁻¹ * z)
    (spinCLogDerivative_determinant hU X)
  simpa only [spinCDeterminantLogDerivative, ← mul_assoc,
    inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul] using h.symm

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

end
end IndexTheory.Index.Spin4
