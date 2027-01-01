import Continuation.SpinCCompatibility.Donor.SpinCMatrixCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Selected native SpinC declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/



namespace IndexTheory.Index.Spin4
noncomputable section
open scoped Matrix ComplexConjugate
open TwoFormRepresentation4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option backward.isDefEq.respectTransparency false in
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

def spinCLogDerivative (g : V → CliffordSpinC4) (x X : V) : SpinMatrix :=
  fderiv ℝ (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x X *
    (spinCMatrixRepresentation (g x)⁻¹ : SpinMatrix)

def spinCTangentLogDerivative (g : V → CliffordSpinC4) (x X : V) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (fderiv ℝ (fun y => spinCTangentCLM (g y)) x X).comp (spinCTangentCLM (g x)⁻¹)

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
    change ((spinCMatrixRepresentation (g x) * spinCMatrixRepresentation (g x)⁻¹ : unitary
      SpinMatrix) :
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

end
end IndexTheory.Index.Spin4
