import Continuation.DeterminantCurvature.Chart.LocalCurvature
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The complete second derivative of a section for the original connection-form operator. -/
noncomputable section
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {V E : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two constant-direction covariant derivatives have the full second ordinary
jet, derivative of the connection, and the three connection product terms. -/
theorem connectionFormCovDeriv_twice
    {A : V → V →L[ℝ] E →L[ℝ] E} {s : V → E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hs : ContDiffAt ℝ 2 s x) (X Y : V) :
    connectionFormCovDeriv A (connectionFormCovDeriv A s Y) X x =
      fderiv ℝ (fderiv ℝ s) x X Y +
        fderiv ℝ A x X Y (s x) + A x Y (fderiv ℝ s x X) +
        A x X (fderiv ℝ s x Y + A x Y (s x)) := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hAs : DifferentiableAt ℝ (fun y => A y Y (s y)) x :=
    (hA.clm_apply (differentiableAt_const Y)).clm_apply
      (hs.differentiableAt (by norm_num))
  have hAderiv := ((hA.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)).clm_apply
    (hs.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hdsY : fderiv ℝ (fun y => fderiv ℝ s y Y) x X = fderiv ℝ (fderiv ℝ s) x X Y := by
    have h := congrArg (fun L : V →L[ℝ] E => L X)
      (hds.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)).fderiv
    simpa only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply] using h
  unfold connectionFormCovDeriv
  rw [fderiv_fun_add (hds.clm_apply (differentiableAt_const Y)) hAs,
    add_apply, hdsY, hAderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero]
  abel_nf

end DifferentialGeometry.Geometry.Connection
