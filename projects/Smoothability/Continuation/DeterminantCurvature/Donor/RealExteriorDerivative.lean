import Continuation.DeterminantCurvature.Donor.SmoothImaginaryOneForm

/-! Selected original curvature producer. Exact source ranges/hashes:
work/determinant-curvature-port/ReferenceCurvature/source-provenance.json.
Main owns serial receiving compilation; proof adaptations preserve the original values. -/

noncomputable section
namespace IndexTheory.Index.Spin4.VariationWeitzenbock4
open Bundle Filter Set
open scoped Manifold ContDiff Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual exterior derivative of a real coordinate one-form. -/
def realExteriorDerivative (β : V → V →L[ℝ] ℝ) (x : V) (X Y : V) : ℝ :=
  fderiv ℝ β x X Y - fderiv ℝ β x Y X

/-- Adding the imaginary real form changes the genuine scalar curvature
by exactly `i dβ`; the determinant coefficient is not halved here. -/
theorem exteriorDerivative_add_imaginary
    {α : V → V →L[ℝ] ℂ} {β : V → V →L[ℝ] ℝ} {x : V}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (X Y : V) :
    fderiv ℝ (fun y => α y + imaginaryInclusion.comp (β y)) x X Y -
        fderiv ℝ (fun y => α y + imaginaryInclusion.comp (β y)) x Y X =
      (fderiv ℝ α x X Y - fderiv ℝ α x Y X) +
        Complex.I * (realExteriorDerivative β x X Y : ℂ) := by
  have hb := (hasFDerivAt_const (imaginaryInclusion : ℝ →L[ℝ] ℂ) x).clm_comp hβ.hasFDerivAt
  have hd := (hα.hasFDerivAt.add hb).fderiv
  change fderiv ℝ (fun y => α y + imaginaryInclusion.comp (β y)) x = _ at hd
  rw [hd]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    map_zero, zero_apply, add_zero, imaginaryInclusion_apply,
    realExteriorDerivative, Complex.ofReal_sub]
  ring

end IndexTheory.Index.Spin4.VariationWeitzenbock4
end
