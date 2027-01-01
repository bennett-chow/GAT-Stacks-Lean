import IndexTheory.SpinCIndex.Applications.ComplexCutoffForm

/-! The exact coefficient of the actual model curvature form in the positive real basis (1,i), including the origin. Genuine Frechet derivatives and the fixed cutoff are used; no normalization identity is assumed. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory.SpinCIndex.ComplexCutoffDensity
open DeterminantTotalSpaceGeometry4 ComplexAngularCovector ComplexCutoffForm

theorem radialCutoff_fderiv (z v : ℂ) :
    fderiv ℝ radialCutoff z v = deriv normSquareCutoff (‖z‖ ^ 2) * (2 * inner ℝ z v) := by
  have h := (((normSquareCutoff.contDiff (n := 1)).differentiable (by simp)) (‖z‖ ^ 2)).hasDerivAt
  have hd := (h.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt).fderiv
  have hv := congrArg (fun L => L v) hd
  have he : fderiv ℝ ComplexCutoffForm.radialCutoff z v =
      (deriv normSquareCutoff (‖z‖ ^ 2) • (2 • innerSL ℝ z)) v := hv
  simpa [mul_add] using he

theorem curvatureForm_apply_off_zero (z : ℂ) (hz : z ≠ 0) (v w : ℂ) :
    curvatureForm z ![v,w] =
      fderiv ℝ radialCutoff z v * angularCovector z w -
      fderiv ℝ radialCutoff z w * angularCovector z v := by
  have haDiff := (angularCovector_contDiffAt hz).differentiableAt (by simp)
  have hd := ((hasFDerivAt_const (1 : ℝ) z).sub
    (radialCutoff_contDiff.differentiable (by simp) z).hasFDerivAt).smul
      haDiff.hasFDerivAt
  have hfd := hd.fderiv
  change fderiv ℝ complementaryCovector z = _ at hfd
  rw [curvatureForm_apply, hfd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, zero_sub, neg_apply]
  have ha := angularCovector_derivative_symmetric hz v w
  rw [ha]
  ring

/-- Coefficient relative to the positively ordered real basis (1,i). -/
theorem curvatureForm_density_off_zero (z : ℂ) (hz : z ≠ 0) :
    curvatureForm z ![(1 : ℂ), Complex.I] = -deriv normSquareCutoff (‖z‖ ^ 2) / Real.pi := by
  rw [curvatureForm_apply_off_zero z hz, radialCutoff_fderiv, radialCutoff_fderiv,
    angularCovector_apply, angularCovector_apply]
  simp only [Complex.inner, Complex.mul_re, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
    Complex.mul_im, Complex.inv_re, Complex.inv_im]
  have hn : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  have he : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
  field_simp
  rw [he]
  ring

theorem normSquareCutoff_deriv_zero : deriv normSquareCutoff 0 = 0 := by
  simpa using normSquareCutoff.eventuallyEq_one.deriv_eq

theorem complementaryCovector_fderiv_zero : fderiv ℝ complementaryCovector 0 = 0 := by
  have h : complementaryCovector =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
    filter_upwards [radialCutoff_eventually_one] with z hz
    simp [complementaryCovector, hz]
  simpa using h.fderiv_eq

/-- The actual global form coefficient includes the origin, with no singular value omitted. -/
theorem curvatureForm_density (z : ℂ) :
    curvatureForm z ![(1 : ℂ), Complex.I] = -deriv normSquareCutoff (‖z‖ ^ 2) / Real.pi := by
  by_cases hz : z = 0
  · subst z
    rw [curvatureForm_apply, complementaryCovector_fderiv_zero]
    simp [normSquareCutoff_deriv_zero]
  · exact curvatureForm_density_off_zero z hz

end IndexTheory.SpinCIndex.ComplexCutoffDensity
