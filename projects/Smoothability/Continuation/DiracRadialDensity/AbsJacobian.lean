import Continuation.DiracRadialDensity.EndomorphismDeterminant
import Continuation.DiracRadialDensity.InverseDerivative
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! The actual absolute Jacobian differentiates by its inverse-differential trace. -/
noncomputable section
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Jacobi's formula for the absolute determinant, with either orientation sign. -/
theorem ContinuousLinearEquiv.fderiv_abs_det_apply (A : E ≃L[ℝ] E) (B : E →L[ℝ] E) :
    fderiv ℝ (fun L : E →L[ℝ] E => |L.det|) A.toContinuousLinearMap B =
      |A.toLinearMap.det| * LinearMap.trace ℝ E (A.symm.toLinearMap.comp B.toLinearMap) := by
  have hf : HasFDerivAt (fun L : E →L[ℝ] E => L.det)
      (fderiv ℝ (fun L : E →L[ℝ] E => L.det) A.toContinuousLinearMap)
      A.toContinuousLinearMap :=
    ((ContinuousLinearMap.contDiff_det (E := E) (n := 1)).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt
  have hn : A.toLinearMap.det ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  obtain hneg | hpos := hn.lt_or_gt
  · rw [(hf.abs_of_neg hneg).fderiv, _root_.neg_apply,
      A.fderiv_det_apply B, abs_of_neg hneg]
    ring
  · rw [(hf.abs_of_pos hpos).fderiv, A.fderiv_det_apply B, abs_of_pos hpos]

/-- The absolute Jacobian of an actual local chart has the genuine inverse trace derivative. -/
theorem OpenPartialHomeomorph.fderiv_abs_det_fderiv_apply (e : OpenPartialHomeomorph E E)
    {x : E} (hx : x ∈ e.source) (he : ContDiffAt ℝ 2 e x)
    (hinv : DifferentiableAt ℝ e.symm (e x)) (v : E) :
    fderiv ℝ (fun y => |(fderiv ℝ e y).det|) x v =
      |(fderiv ℝ e x).det| * LinearMap.trace ℝ E
        ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ (fderiv ℝ e) x v)).toLinearMap := by
  have hf : DifferentiableAt ℝ e x := he.differentiableAt (by norm_num)
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse'
    (fderiv ℝ e x) (fderiv ℝ e.symm (e x))
    (e.fderiv_comp_fderiv_symm hx hf hinv) (e.fderiv_symm_comp_fderiv hx hf hinv)
  have hn : (fderiv ℝ e x).det ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hdet : DifferentiableAt ℝ (fun L : E →L[ℝ] E => |L.det|) (fderiv ℝ e x) :=
    (((ContinuousLinearMap.contDiff_det (E := E) (n := 1)).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt.abs hn).differentiableAt
  have hD : DifferentiableAt ℝ (fderiv ℝ e) x :=
    (he.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  change fderiv ℝ ((fun L : E →L[ℝ] E => |L.det|) ∘ fderiv ℝ e) x v = _
  rw [fderiv_comp x hdet hD]
  exact A.fderiv_abs_det_apply (fderiv ℝ (fderiv ℝ e) x v)
