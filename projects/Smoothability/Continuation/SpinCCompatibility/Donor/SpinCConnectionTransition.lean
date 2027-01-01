import Continuation.SpinCCompatibility.Donor.SpinCDeterminantLogDerivative

/-! Selected native SpinC declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/



namespace IndexTheory.Index.Spin4
noncomputable section
open scoped Matrix ComplexConjugate
open TwoFormRepresentation4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem positiveTrace_eq_half (A : SpinMatrix) :
    positiveTrace A = (Matrix.trace A + supertrace A) / 2 := by
  simp [positiveTrace_eq, Matrix.trace, Matrix.diag, Fin.sum_univ_succ, supertrace_eq]
  ring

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

private theorem spinCTangentCLM_star (g : CliffordSpinC4) :
    star (spinCTangentCLM g) = spinCTangentCLM g⁻¹ := by
  unfold spinCTangentCLM
  rw [map_inv]
  exact (spinCTangentIsometry g).star_eq_symm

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
      (spinCMatrixRepresentation (g x) : SpinMatrix) * spinCMatrix (rotationCoefficients T, a)
        := by
  let U : SpinMatrix := spinCMatrixRepresentation (g x)
  let W : SpinMatrix := spinCMatrixRepresentation (g x)⁻¹
  let dU : SpinMatrix := fderiv ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x X
  have hWU : W * U = 1 := by
    change ((spinCMatrixRepresentation (g x)⁻¹ * spinCMatrixRepresentation (g x) : unitary
      SpinMatrix) :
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
        (rotationCoefficients (spinCTangentLogDerivative g x X), spinCDeterminantLogDerivative g
          x X)) = _
    exact map_sub spinCMatrixCLM _ _
  rw [hsplit, ← spinCMatrix_conjugate (g x) hT a, ← spinCLogDerivative_eq_spinCMatrix hU hR X]
  change dU + (U * spinCMatrix (rotationCoefficients T, a) * W - dU * W) * U = _
  rw [sub_mul, mul_assoc _ W U, mul_assoc dU W U, hWU, mul_one, mul_one]
  abel

end
end IndexTheory.Index.Spin4
