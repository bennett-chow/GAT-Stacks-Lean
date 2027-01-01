import Continuation.DiracRadialDensity.EulerTrace
import Continuation.DiracRadialDensity.AbsJacobian

/-! Weighted radial divergence in genuine Euclidean local coordinates. -/
noncomputable section
open scoped ContDiff
namespace OpenPartialHomeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Change of local coordinates for weighted radial divergence, with the actual absolute Jacobian.
The scalar weight may have either sign; no positivity or normalization is assumed. -/
theorem abs_det_mul_trace_fderiv_weighted_euler (e : OpenPartialHomeomorph E E)
    {x : E} (hx : x ∈ e.source) (he : ContDiffAt ℝ 2 e x)
    (hinv : DifferentiableAt ℝ e.symm (e x)) {σ : E → ℝ}
    (hσ : DifferentiableAt ℝ σ (e x)) :
    |(fderiv ℝ e x).det| * LinearMap.trace ℝ E
      (fderiv ℝ (fun y => σ y • fderiv ℝ e (e.symm y) (e.symm y)) (e x)).toLinearMap =
      (Module.finrank ℝ E : ℝ) * (|(fderiv ℝ e x).det| * σ (e x)) +
        fderiv ℝ (fun w => |(fderiv ℝ e w).det| * σ (e w)) x x := by
  let J := fun w => |(fderiv ℝ e w).det|
  let Z := fun y => fderiv ℝ e (e.symm y) (e.symm y)
  have hf : DifferentiableAt ℝ e x := he.differentiableAt (by norm_num)
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse'
    (fderiv ℝ e x) (fderiv ℝ e.symm (e x))
    (e.fderiv_comp_fderiv_symm hx hf hinv) (e.fderiv_symm_comp_fderiv hx hf hinv)
  have hn : (fderiv ℝ e x).det ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hdet : DifferentiableAt ℝ (fun L : E →L[ℝ] E => |L.det|) (fderiv ℝ e x) :=
    (((ContinuousLinearMap.contDiff_det (E := E) (n := 1)).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt.abs hn).differentiableAt
  have hJ : DifferentiableAt ℝ J x := hdet.comp x
    ((he.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
  have hfield : DifferentiableAt ℝ (fun y => fderiv ℝ e y y) (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact he.hasFDerivAt_fderiv_apply_self.differentiableAt
  have hZ : DifferentiableAt ℝ Z (e x) := hfield.comp (e x) hinv
  have hZvalue : Z (e x) = fderiv ℝ e x x := by
    dsimp only [Z]
    rw [e.left_inv hx]
  have htrace : LinearMap.trace ℝ E
      (fderiv ℝ (fun y => σ y • Z y) (e x)).toLinearMap =
      σ (e x) * LinearMap.trace ℝ E (fderiv ℝ Z (e x)).toLinearMap +
        fderiv ℝ σ (e x) (Z (e x)) := by
    rw [fderiv_fun_smul hσ hZ]
    change LinearMap.trace ℝ E
      (σ (e x) • (fderiv ℝ Z (e x)).toLinearMap +
        (fderiv ℝ σ (e x)).toLinearMap.smulRight (Z (e x))) = _
    rw [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
    rfl
  have hweight : fderiv ℝ (fun w => σ (e w)) x x =
      fderiv ℝ σ (e x) (fderiv ℝ e x x) := by
    have h := (hσ.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] ℝ => L x) h
  have hδ : fderiv ℝ (fun w => J w * σ (e w)) x x =
      J x * fderiv ℝ σ (e x) (fderiv ℝ e x x) +
        σ (e x) * fderiv ℝ J x x := by
    have hc : DifferentiableAt ℝ (fun w => σ (e w)) x := hσ.comp x hf
    rw [fderiv_fun_mul hJ hc]
    change J x * fderiv ℝ (fun w => σ (e w)) x x +
      σ (e x) * fderiv ℝ J x x = _
    rw [hweight]
  change J x * LinearMap.trace ℝ E
    (fderiv ℝ (fun y => σ y • Z y) (e x)).toLinearMap =
    (Module.finrank ℝ E : ℝ) * (J x * σ (e x)) +
      fderiv ℝ (fun w => J w * σ (e w)) x x
  rw [htrace, hZvalue, hδ]
  have hrad := e.trace_fderiv_pushforward_euler hx he hinv
  have hJac := e.fderiv_abs_det_fderiv_apply hx he hinv x
  change fderiv ℝ J x x = J x * _ at hJac
  change LinearMap.trace ℝ E (fderiv ℝ Z (e x)).toLinearMap = _ at hrad
  rw [hrad, hJac]
  ring

end OpenPartialHomeomorph
