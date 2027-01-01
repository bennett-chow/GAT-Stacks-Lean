import IndexTheory.SpinCIndex.Applications.ComplexCutoffDensity
import IndexTheory.Integration.ModelTopFormIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Positive normalization of the fixed complex-plane cutoff curvature form. Actual polar change of variables and the compact-support fundamental theorem of calculus prove integral one, including the genuine manifold integral in the orientation of (1,i). -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ComplexCutoffIntegral
open DeterminantTotalSpaceGeometry4 ComplexCutoffForm ComplexCutoffDensity

/-- Scalar radial profile on the whole real axis. -/
def realRadialCutoff (r : ℝ) : ℝ := normSquareCutoff (r ^ 2)

theorem realRadialCutoff_contDiff : ContDiff ℝ ∞ realRadialCutoff :=
  normSquareCutoff.contDiff.comp (contDiff_id.pow 2)

theorem realRadialCutoff_hasCompactSupport : HasCompactSupport realRadialCutoff := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 2) ?_
  intro r hr
  have habs : 2 < |r| := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] using hr
  apply normSquareCutoff.zero_of_le_dist
  change 4 ≤ dist (r ^ 2) (0 : ℝ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_abs r]

theorem realRadialCutoff_deriv (r : ℝ) :
    deriv realRadialCutoff r = deriv normSquareCutoff (r ^ 2) * (2 * r) := by
  have h := (((normSquareCutoff.contDiff (n := 1)).differentiable (by simp)) (r ^ 2)).hasDerivAt
  have hg : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    convert (hasDerivAt_pow 2 r) using 1
    norm_num
  have hd : HasDerivAt (fun s : ℝ => normSquareCutoff (s ^ 2))
      (deriv normSquareCutoff (r ^ 2) * (2 * r)) r := h.comp (h := fun s : ℝ => s ^ 2) r hg
  exact hd.deriv

theorem realRadialCutoff_zero : realRadialCutoff 0 = 1 := by
  change normSquareCutoff (0 ^ 2) = 1
  simpa using normSquareCutoff.one_of_mem_closedBall (Metric.mem_closedBall_self (by change (0 : ℝ) ≤ 1; norm_num))

theorem radial_derivative_integral :
    (∫ r in Ioi (0 : ℝ), deriv normSquareCutoff (r ^ 2) * (2 * r)) = -1 := by
  have h := realRadialCutoff_hasCompactSupport.integral_Ioi_deriv_eq
    (realRadialCutoff_contDiff.of_le (by simp)) 0
  simpa only [realRadialCutoff_deriv, realRadialCutoff_zero] using h

/-- Positive coefficient integral in the actual complex Lebesgue measure. -/
theorem curvatureForm_coefficient_integral :
    (∫ z : ℂ, curvatureForm z ![(1 : ℂ), Complex.I]) = 1 := by
  simp_rw [curvatureForm_density]
  rw [← Complex.integral_comp_polarCoord_symm]
  simp only [polarCoord_target, Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul]
  have hfun : (fun p : ℝ × ℝ => p.1 * (-deriv normSquareCutoff (p.1 ^ 2) / Real.pi)) =
      fun p => ((-1 / (2 * Real.pi)) * (deriv normSquareCutoff (p.1 ^ 2) * (2 * p.1))) *
        (1 : ℝ) := by
    funext p
    field_simp
  rw [hfun]
  have hp := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))
    (fun r : ℝ => (-1 / (2 * Real.pi)) * (deriv normSquareCutoff (r ^ 2) * (2 * r)))
    (fun _ : ℝ => (1 : ℝ)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ((-1 / (2 * Real.pi)) * (deriv normSquareCutoff (p.1 ^ 2) * (2 * p.1))) * (1 : ℝ)) = _ at hp
  rw [hp, integral_const_mul, radial_derivative_integral]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  simp only [smul_eq_mul, mul_one]
  field_simp
  ring

/-- Actual positive complex-oriented manifold integral, using the basis (1,i). -/
theorem curvatureForm_integral :
    IndexTheory.integralTopForm euclideanMetric
      (ManifoldOrientation.modelSpace Complex.orthonormalBasisOneI.toBasis.orientation
        (by simpa using Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis))
      curvatureForm = 1 := by
  rw [IndexTheory.integralTopForm_euclidean_basis Complex.orthonormalBasisOneI]
  have hcoef : (fun x : ℂ => curvatureForm x Complex.orthonormalBasisOneI) =
      fun x : ℂ => curvatureForm x ![(1 : ℂ), Complex.I] := by
    funext x
    exact congrArg (fun v : Fin 2 → ℂ => curvatureForm x v) Complex.coe_orthonormalBasisOneI
  rw [hcoef]
  exact curvatureForm_coefficient_integral

end IndexTheory.SpinCIndex.ComplexCutoffIntegral
