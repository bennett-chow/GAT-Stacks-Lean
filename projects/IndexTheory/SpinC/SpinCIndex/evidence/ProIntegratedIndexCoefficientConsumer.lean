import SpinCIndex.evidence.ProHeatCoefficientExtractionConsumer
import SpinCIndex.evidence.ProDiagonalPolynomialIntegralConsumer
import SpinCIndex.evidence.ProIntegratedRemainderPredicateConsumer

noncomputable section
open ContinuousLinearMap MeasureTheory Filter Set
open scoped Topology
open IndexTheory.SpinCIndex.ProDiagonalPolynomialFieldConsumer
open IndexTheory.SpinCIndex.ProIntegratedRemainderPredicateConsumer
open IndexTheory.SpinCIndex.HeatCoefficientExtractionConsumer
open IndexTheory.SpinCIndex.DiagonalPolynomialIntegralConsumer
namespace IndexTheory.SpinCIndex.ProIntegratedIndexCoefficientConsumer
variable {X : Type*} [MeasurableSpace X] {Ep Em : X → Type*}
  [∀ x, NormedAddCommGroup (Ep x)] [∀ x, InnerProductSpace ℂ (Ep x)]
  [∀ x, FiniteDimensional ℂ (Ep x)]
  [∀ x, NormedAddCommGroup (Em x)] [∀ x, InnerProductSpace ℂ (Em x)]
  [∀ x, FiniteDimensional ℂ (Em x)]

/-- A constant analytic heat supertrace and the SAME actual integrated
remainder identify the integral of the second coefficient. Both lower
coefficient integrals are proved zero; no pointwise cancellation is assumed.
The original geometry/Fredholm consumer supplies these analytic conclusions. -/
theorem constant_supertrace_eq_integral_second_coefficient
    (μ : Measure X)
    (Hp : ℝ → ∀ x, Ep x →L[ℂ] Ep x)
    (Hn : ℝ → ∀ x, Em x →L[ℂ] Em x)
    (Up : ℕ → ∀ x, Ep x →L[ℂ] Ep x)
    (Un : ℕ → ∀ x, Em x →L[ℂ] Em x)
    (hrem : IntegratedDiagonalRemainder4 μ Hp Hn Up Un)
    (k : ℝ) (htrace : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫ x, fiberSupertrace (Hp t) (Hn t) x ∂μ = k) :
    (∫ x, fiberSupertrace (Up 0) (Un 0) x ∂μ) = 0 ∧
    (∫ x, fiberSupertrace (Up 1) (Un 1) x ∂μ) = 0 ∧
    k = ((4 * Real.pi)^2)⁻¹ * ∫ x, fiberSupertrace (Up 2) (Un 2) x ∂μ := by
  obtain ⟨Cb, hCb, hb, hU, hRi, hlim⟩ := hrem
  let R (t : ℝ) := ∫ x, fiberSupertrace
    (fun x => Hp t x - diagonalHeatPolynomial4 Up 2 t x)
    (fun x => Hn t x - diagonalHeatPolynomial4 Un 2 t x) x ∂μ
  apply constant_eq_second_coefficient_of_remainder_limit k ((4 * Real.pi)^2)⁻¹
    (∫ x, fiberSupertrace (Up 0) (Un 0) x ∂μ)
    (∫ x, fiberSupertrace (Up 1) (Un 1) x ∂μ)
    (∫ x, fiberSupertrace (Up 2) (Un 2) x ∂μ)
    (inv_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) Real.pi_ne_zero))) R hlim
  intro t ht ht1
  have hp := integrable_and_integral_diagonalHeatPolynomial4_two μ Up Un
    (hU 0) (hU 1) (hU 2) t
  have hsplit : (∫ x, fiberSupertrace (Hp t) (Hn t) x ∂μ) =
      (∫ x, fiberSupertrace (diagonalHeatPolynomial4 Up 2 t)
        (diagonalHeatPolynomial4 Un 2 t) x ∂μ) + R t := by
    calc
      _ = ∫ x, fiberSupertrace (diagonalHeatPolynomial4 Up 2 t)
            (diagonalHeatPolynomial4 Un 2 t) x +
          fiberSupertrace
            (fun x => Hp t x - diagonalHeatPolynomial4 Up 2 t x)
            (fun x => Hn t x - diagonalHeatPolynomial4 Un 2 t x) x ∂μ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        simp only [fiberSupertrace, map_sub, Complex.sub_re]
        ring
      _ = _ := integral_add hp.1 (hRi t ht ht1).1
  rw [htrace t ht ht1, hp.2] at hsplit
  rw [hsplit]
  simp only [mul_pow, mul_inv_rev]
  ring

#check @constant_supertrace_eq_integral_second_coefficient
#print axioms constant_supertrace_eq_integral_second_coefficient
end IndexTheory.SpinCIndex.ProIntegratedIndexCoefficientConsumer
