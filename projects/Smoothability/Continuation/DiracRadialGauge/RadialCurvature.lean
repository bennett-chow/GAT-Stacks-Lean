import Continuation.DiracRadialGauge.RadialDerivative
import Continuation.DeterminantCurvature.Chart.CurvatureTwoForm

/-! The first jet of a radial connection form is half its actual Cartan curvature. -/
noncomputable section
open Filter
open scoped Topology
namespace IndexTheory.Index
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In radial gauge, the first derivative of the actual connection form at the center
is half of its independently defined curvature, with the original ordered-pair convention. -/
theorem fderiv_connectionForm_eq_half_curvature_of_radial
    {A : V → V →L[ℝ] E →L[ℝ] E} (hA : DifferentiableAt ℝ A 0)
    (hrad : ∀ᶠ x in 𝓝 (0 : V), A x x = 0) (u v : V) :
    fderiv ℝ A 0 u v = (1 / 2 : ℝ) • connectionFormCurvatureEnd A 0 u v := by
  have hz := hA.hasFDerivAt.oneForm_zero_of_radial hrad
  have hsk := hA.hasFDerivAt.oneForm_derivative_antisymm_of_radial hrad u v
  rw [connectionFormCurvatureEnd, hz]
  simp only [zero_apply, ContinuousLinearMap.zero_comp, sub_zero, add_zero]
  rw [← neg_eq_iff_eq_neg.mpr hsk]
  module

end IndexTheory.Index
