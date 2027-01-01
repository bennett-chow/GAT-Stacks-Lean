import SpinCIndex.evidence.ProDiagonalPolynomialFieldConsumer
import IndexTheory.SpinCIndex.LocalHeatAssembly

noncomputable section
open MeasureTheory ContinuousLinearMap
open IndexTheory.SpinCIndex.ProDiagonalPolynomialFieldConsumer
namespace IndexTheory.SpinCIndex.DiagonalPolynomialIntegralConsumer
variable {X : Type*} [MeasurableSpace X] {Ep Em : X → Type*}
  [∀ x, NormedAddCommGroup (Ep x)] [∀ x, InnerProductSpace ℂ (Ep x)]
  [∀ x, FiniteDimensional ℂ (Ep x)]
  [∀ x, NormedAddCommGroup (Em x)] [∀ x, InnerProductSpace ℂ (Em x)]
  [∀ x, FiniteDimensional ℂ (Em x)]

omit [MeasurableSpace X] [∀ x, FiniteDimensional ℂ (Ep x)] in
/-- The actual finite sum through order two is the explicit polynomial on the
same dependent fibers, with its unchanged dimension-four Gaussian factor. -/
theorem diagonalHeatPolynomial4_two
    (U : ℕ → ∀ x, Ep x →L[ℂ] Ep x) (t : ℝ) :
    diagonalHeatPolynomial4 U 2 t =
      ((4 * Real.pi * t)^2)⁻¹ • (U 0 + t • U 1 + t^2 • U 2) := by
  funext x
  simp only [diagonalHeatPolynomial4, Finset.sum_range_succ, Finset.sum_range_zero,
    pow_zero, one_smul, zero_add, pow_one, Pi.add_apply, Pi.smul_apply]

omit [MeasurableSpace X] in
/-- The complex supertrace of the actual finite polynomial is the same real
linear combination of the ORIGINAL coefficient supertraces, for every real t. -/
theorem fiberSupertrace_diagonalHeatPolynomial4_two
    (Up : ℕ → ∀ x, Ep x →L[ℂ] Ep x)
    (Un : ℕ → ∀ x, Em x →L[ℂ] Em x) (t : ℝ) (x : X) :
    fiberSupertrace (diagonalHeatPolynomial4 Up 2 t)
      (diagonalHeatPolynomial4 Un 2 t) x =
      ((4 * Real.pi * t)^2)⁻¹ *
        (fiberSupertrace (Up 0) (Un 0) x + t * fiberSupertrace (Up 1) (Un 1) x +
          t^2 * fiberSupertrace (Up 2) (Un 2) x) := by
  rw [diagonalHeatPolynomial4_two, diagonalHeatPolynomial4_two,
    fiberSupertrace_real_smul, fiberSupertrace_add, fiberSupertrace_add,
    fiberSupertrace_real_smul, fiberSupertrace_real_smul]

/-- Integrability of three actual coefficient supertraces gives integrability
and the exact integral of the same finite diagonal polynomial. -/
theorem integrable_and_integral_diagonalHeatPolynomial4_two
    (μ : Measure X)
    (Up : ℕ → ∀ x, Ep x →L[ℂ] Ep x)
    (Un : ℕ → ∀ x, Em x →L[ℂ] Em x)
    (h0 : Integrable (fiberSupertrace (Up 0) (Un 0)) μ)
    (h1 : Integrable (fiberSupertrace (Up 1) (Un 1)) μ)
    (h2 : Integrable (fiberSupertrace (Up 2) (Un 2)) μ) (t : ℝ) :
    Integrable (fiberSupertrace (diagonalHeatPolynomial4 Up 2 t)
      (diagonalHeatPolynomial4 Un 2 t)) μ ∧
    (∫ x, fiberSupertrace (diagonalHeatPolynomial4 Up 2 t)
      (diagonalHeatPolynomial4 Un 2 t) x ∂μ) =
      ((4 * Real.pi * t)^2)⁻¹ *
        ((∫ x, fiberSupertrace (Up 0) (Un 0) x ∂μ) +
          t * (∫ x, fiberSupertrace (Up 1) (Un 1) x ∂μ) +
          t^2 * (∫ x, fiberSupertrace (Up 2) (Un 2) x ∂μ)) := by
  have heq : fiberSupertrace (diagonalHeatPolynomial4 Up 2 t)
      (diagonalHeatPolynomial4 Un 2 t) = fun x =>
      ((4 * Real.pi * t)^2)⁻¹ *
        (fiberSupertrace (Up 0) (Un 0) x + t * fiberSupertrace (Up 1) (Un 1) x +
          t^2 * fiberSupertrace (Up 2) (Un 2) x) :=
    funext (fiberSupertrace_diagonalHeatPolynomial4_two Up Un t)
  rw [heq]
  constructor
  · exact ((h0.add (h1.const_mul t)).add (h2.const_mul (t^2))).const_mul _
  · have h01 : Integrable (fun x => fiberSupertrace (Up 0) (Un 0) x +
        t * fiberSupertrace (Up 1) (Un 1) x) μ := h0.add (h1.const_mul t)
    rw [integral_const_mul, integral_add h01 (h2.const_mul (t^2)),
      integral_add h0 (h1.const_mul t), integral_const_mul, integral_const_mul]

#check @diagonalHeatPolynomial4_two
#print axioms diagonalHeatPolynomial4_two
#check @fiberSupertrace_diagonalHeatPolynomial4_two
#print axioms fiberSupertrace_diagonalHeatPolynomial4_two
#check @integrable_and_integral_diagonalHeatPolynomial4_two
#print axioms integrable_and_integral_diagonalHeatPolynomial4_two
end IndexTheory.SpinCIndex.DiagonalPolynomialIntegralConsumer
