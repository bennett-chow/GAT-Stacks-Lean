import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The actual negative angular covector in the complex plane

This local analytic support uses the standard complex coordinate and actual
Fréchet derivatives. Its alternating derivative vanishes off zero, its
product rule cancels the exact connection gauge term, and its integral along
the actual exponential circle parametrization is -1. No argument function or
global logarithm is chosen. It does not construct a global bundle form, a
relative Thom cochain, or a Chern-class comparison.
-/

noncomputable section
open scoped ContDiff

namespace IndexTheory.SpinCIndex.ComplexAngularCovector

/-- Linear dependence of the real angular covector on the inverse complex coordinate. -/
def angularCoefficient : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (-1 / (2 * Real.pi)) •
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp
      (ContinuousLinearMap.mul ℝ ℂ))

/-- Negative angular form. Smoothness is asserted only off the origin. -/
def angularCovector (z : ℂ) : ℂ →L[ℝ] ℝ := angularCoefficient z⁻¹

theorem angularCovector_apply (z v : ℂ) :
    angularCovector z v = (-1 / (2 * Real.pi)) * (z⁻¹ * v).im := rfl

theorem angularCovector_contDiffAt {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ angularCovector z :=
  angularCoefficient.contDiff.contDiffAt.comp z (contDiffAt_inv ℝ hz)

theorem angularCovector_hasFDerivAt {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt angularCovector
      (angularCoefficient.comp (-ContinuousLinearMap.mulLeftRight ℝ ℂ z⁻¹ z⁻¹)) z :=
  angularCoefficient.hasFDerivAt.comp z (hasFDerivAt_inv' hz)

/-- The actual derivative is symmetric, so its alternating exterior derivative vanishes. -/
theorem angularCovector_derivative_symmetric {z : ℂ} (hz : z ≠ 0) (v w : ℂ) :
    fderiv ℝ angularCovector z v w = fderiv ℝ angularCovector z w v := by
  rw [(angularCovector_hasFDerivAt hz).fderiv]
  change (-1 / (2 * Real.pi)) * ((-(z⁻¹ * v * z⁻¹)) * w).im =
    (-1 / (2 * Real.pi)) * ((-(z⁻¹ * w * z⁻¹)) * v).im
  congr 2
  ring

theorem angularCovector_exterior_zero {z : ℂ} (hz : z ≠ 0) (v w : ℂ) :
    fderiv ℝ angularCovector z v w - fderiv ℝ angularCovector z w v = 0 := by
  rw [angularCovector_derivative_symmetric hz v w, sub_self]

/-- Constant nonzero complex changes of frame preserve the same covector. -/
theorem angularCovector_scalar_invariant {a z : ℂ} (ha : a ≠ 0) (v : ℂ) :
    angularCovector (a * z) (a * v) = angularCovector z v := by
  rw [angularCovector_apply, angularCovector_apply]
  have h : (a * z)⁻¹ * (a * v) = z⁻¹ * v := by
    rw [mul_inv_rev]
    calc
      z⁻¹ * a⁻¹ * (a * v) = z⁻¹ * (a⁻¹ * a) * v := by ring
      _ = z⁻¹ * v := by rw [inv_mul_cancel₀ ha, mul_one]
  rw [h]

/-- Product-rule identity for a varying complex frame and fiber coordinate. -/
theorem angularCovector_product {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0)
    (da dz : ℂ) :
    angularCovector (a * z) (da * z + a * dz) =
      angularCovector a da + angularCovector z dz := by
  simp only [angularCovector_apply]
  have h : (a * z)⁻¹ * (da * z + a * dz) = a⁻¹ * da + z⁻¹ * dz := by
    field_simp
  rw [h, Complex.add_im, mul_add]

/-- The angular and connection terms cancel the exact gauge derivative.
This is the scalar identity needed for gluing; it does not assume a global logarithm. -/
theorem angularCovector_connection_gauge {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0)
    (da dz A : ℂ) :
    angularCovector (a * z) (da * z + a * dz) +
      (-1 / (2 * Real.pi)) * (A - a⁻¹ * da).im =
    angularCovector z dz + (-1 / (2 * Real.pi)) * A.im := by
  rw [angularCovector_product ha hz, angularCovector_apply a da, Complex.sub_im]
  ring

/-- The derivative is the derivative of the actual exponential circle map. -/
theorem angularCovector_circleVelocity (R : ℝ) (hR : R ≠ 0) (t : ℝ) :
    angularCovector (circleMap 0 R t) (deriv (circleMap 0 R) t) =
      -1 / (2 * Real.pi) := by
  rw [angularCovector_apply, deriv_circleMap]
  have h : circleMap 0 R t ≠ 0 := circleMap_ne_center hR
  rw [← mul_assoc, inv_mul_cancel₀ h, one_mul, Complex.I_im, mul_one]

/-- Exact negative period, without a chosen argument or a global logarithm. -/
theorem angularCovector_circleIntegral (R : ℝ) (hR : R ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      angularCovector (circleMap 0 R t) (deriv (circleMap 0 R) t)) = -1 := by
  simp_rw [angularCovector_circleVelocity R hR]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp

end IndexTheory.SpinCIndex.ComplexAngularCovector
