import Continuation.DiracNormalDensity.DeterminantSmooth
import Smoothability.LinearAlgebra.MatrixDensityDerivative
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace

/-! # Smoothness and Jacobi's formula for actual continuous endomorphisms

The finite basis is internal to the proofs. Determinant and trace in the public statements
are the original basis-independent operations. The matrix smoothness proof uses the elementwise
norm; the matrix Jacobi proof uses the operator norm of its accepted producer. The original
norm on the continuous endomorphism space is unchanged in both arguments.
-/

noncomputable section

open scoped ContDiff Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Smooth

open scoped Matrix.Norms.Elementwise

/-- The determinant of real continuous endomorphisms is smooth in every order. -/
theorem ContinuousLinearMap.contDiff_det {n : ℕ∞ω} :
    ContDiff ℝ n (fun L : E →L[ℝ] E => L.det) := by
  classical
  let b := Module.finBasis ℝ E
  let T : (E →L[ℝ] E) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
  have hdet (L : E →L[ℝ] E) : (T L).det = L.det :=
    LinearMap.det_toMatrix b L.toLinearMap
  have hfun : (fun L : E →L[ℝ] E => (T L).det) = (fun L => L.det) :=
    funext hdet
  rw [← hfun]
  exact Matrix.contDiff_det.comp T.contDiff

end Smooth

section Differential

open scoped Matrix.Norms.Operator

/-- Jacobi's directional formula at an actual continuous linear automorphism. -/
theorem ContinuousLinearEquiv.fderiv_det_apply (A : E ≃L[ℝ] E) (B : E →L[ℝ] E) :
    fderiv ℝ (fun L : E →L[ℝ] E => L.det) A.toContinuousLinearMap B =
      A.toLinearMap.det * LinearMap.trace ℝ E (A.symm.toLinearMap.comp B.toLinearMap) := by
  classical
  let b := Module.finBasis ℝ E
  let T : (E →L[ℝ] E) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
  have hdet (L : E →L[ℝ] E) : (T L).det = L.det :=
    LinearMap.det_toMatrix b L.toLinearMap
  have hfun : (fun L : E →L[ℝ] E => (T L).det) = (fun L => L.det) :=
    funext hdet
  have hchain : HasFDerivAt (fun L : E →L[ℝ] E => (T L).det)
      ((fderiv ℝ Matrix.det (T A.toContinuousLinearMap)).comp T)
      A.toContinuousLinearMap :=
    ((Matrix.differentiable_det (n := Fin (Module.finrank ℝ E)) (𝕜 := ℝ)
      (T A.toContinuousLinearMap)).hasFDerivAt).comp
      A.toContinuousLinearMap T.hasFDerivAt
  rw [hfun] at hchain
  have hd := congrArg (fun D : (E →L[ℝ] E) →L[ℝ] ℝ => D B) hchain.fderiv
  change fderiv ℝ (fun L : E →L[ℝ] E => L.det) A.toContinuousLinearMap B =
    fderiv ℝ Matrix.det (T A.toContinuousLinearMap) (T B) at hd
  have hunit : IsUnit (T A.toContinuousLinearMap).det :=
    A.toLinearEquiv.isUnit_det b b
  have hinv : (T A.toContinuousLinearMap)⁻¹ =
      LinearMap.toMatrix b b A.symm.toLinearMap := by
    apply Matrix.inv_eq_left_inv
    change LinearMap.toMatrix b b A.symm.toLinearMap *
      LinearMap.toMatrix b b A.toLinearMap = 1
    rw [← LinearMap.toMatrix_comp b b b]
    have hcomp : A.symm.toLinearMap.comp A.toLinearMap = LinearMap.id := by
      ext x
      exact A.symm_apply_apply x
    rw [hcomp, LinearMap.toMatrix_id]
  calc
    fderiv ℝ (fun L : E →L[ℝ] E => L.det) A.toContinuousLinearMap B =
        fderiv ℝ Matrix.det (T A.toContinuousLinearMap) (T B) := hd
    _ = (T A.toContinuousLinearMap).det *
        Matrix.trace ((T A.toContinuousLinearMap)⁻¹ * T B) :=
      Smoothability.MatrixDensity.fderiv_det_apply_of_isUnit
        (T A.toContinuousLinearMap) (T B) hunit
    _ = A.toLinearMap.det *
        LinearMap.trace ℝ E (A.symm.toLinearMap.comp B.toLinearMap) := by
      rw [hdet, hinv]
      change A.toLinearMap.det *
        Matrix.trace (LinearMap.toMatrix b b A.symm.toLinearMap *
          LinearMap.toMatrix b b B.toLinearMap) = _
      rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b]

end Differential
