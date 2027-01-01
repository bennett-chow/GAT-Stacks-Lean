import Continuation.DiracRadialDensity.EulerDerivative
import Continuation.DiracRadialDensity.InverseDerivative
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The divergence trace of the image of the Euler field in actual local coordinates. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace OpenPartialHomeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In actual local coordinates, the radial field's derivative trace is dimension plus
its genuine Jacobian variation. The inverse derivative is that of the supplied partial inverse. -/
theorem trace_fderiv_pushforward_euler (e : OpenPartialHomeomorph E E)
    {x : E} (hx : x ∈ e.source) (he : ContDiffAt ℝ 2 e x)
    (hinv : DifferentiableAt ℝ e.symm (e x)) :
    LinearMap.trace ℝ E
      (fderiv ℝ (fun y => fderiv ℝ e (e.symm y) (e.symm y)) (e x)).toLinearMap =
      (Module.finrank ℝ E : ℝ) + LinearMap.trace ℝ E
        ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ (fderiv ℝ e) x x)).toLinearMap := by
  let A := fderiv ℝ e x
  let B := fderiv ℝ e.symm (e x)
  let D := fderiv ℝ (fderiv ℝ e) x x
  have hab : A.comp B = ContinuousLinearMap.id ℝ E :=
    e.fderiv_comp_fderiv_symm hx (he.differentiableAt (by norm_num)) hinv
  have hfield : HasFDerivAt (fun y => fderiv ℝ e y y) (A + D) (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact he.hasFDerivAt_fderiv_apply_self
  have hpush : HasFDerivAt (fun y => fderiv ℝ e (e.symm y) (e.symm y))
      ((A + D).comp B) (e x) := hfield.comp (e x) hinv.hasFDerivAt
  rw [hpush.fderiv, ContinuousLinearMap.add_comp, hab]
  change LinearMap.trace ℝ E (LinearMap.id + (D.comp B).toLinearMap) = _
  rw [map_add, LinearMap.trace_id]
  congr 1
  exact LinearMap.trace_comp_comm' B.toLinearMap D.toLinearMap

end OpenPartialHomeomorph
