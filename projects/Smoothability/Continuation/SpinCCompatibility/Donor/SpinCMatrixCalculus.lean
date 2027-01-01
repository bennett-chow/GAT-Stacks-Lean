import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Continuation.SpinCCompatibility.Donor.InfinitesimalSpin4

/-! Selected native SpinC declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/



namespace IndexTheory.Index.Spin4
noncomputable section
open scoped Matrix ComplexConjugate
open TwoFormRepresentation4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def complexMatrixMulCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ]
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)))

set_option backward.isDefEq.respectTransparency false in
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

end
end IndexTheory.Index.Spin4
