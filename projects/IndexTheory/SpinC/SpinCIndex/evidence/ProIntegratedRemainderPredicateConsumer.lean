import SpinCIndex.evidence.ProDiagonalPolynomialFieldConsumer

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open IndexTheory.SpinCIndex.ProDiagonalPolynomialFieldConsumer
namespace IndexTheory.SpinCIndex.ProIntegratedRemainderPredicateConsumer
variable {X : Type*} [MeasurableSpace X] {Ep Em : X → Type*}
  [∀ x, NormedAddCommGroup (Ep x)] [∀ x, InnerProductSpace ℂ (Ep x)]
  [∀ x, FiniteDimensional ℂ (Ep x)]
  [∀ x, NormedAddCommGroup (Em x)] [∀ x, InnerProductSpace ℂ (Em x)]
  [∀ x, FiniteDimensional ℂ (Em x)]

/-- Transparent OUTPUT property for one fixed four-dimensional chiral
expansion: a common nonnegative O(t) operator bound, integrable original
coefficient traces, and the rank-2+2 quantitative error integral and limit.
The error is the actual difference from the displayed finite polynomial. -/
def IntegratedDiagonalRemainder4 (μ : Measure X)
    (Hp : ℝ → ∀ x, Ep x →L[ℂ] Ep x)
    (Hn : ℝ → ∀ x, Em x →L[ℂ] Em x)
    (Up : ℕ → ∀ x, Ep x →L[ℂ] Ep x)
    (Un : ℕ → ∀ x, Em x →L[ℂ] Em x) : Prop :=
        ∃ Cb ≥ 0, (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : X,
          ‖Hp t x - diagonalHeatPolynomial4 Up 2 t x‖ ≤ Cb * t ∧
          ‖Hn t x - diagonalHeatPolynomial4 Un 2 t x‖ ≤ Cb * t) ∧
        (∀ k : ℕ, Integrable (fiberSupertrace (Up k) (Un k))
          μ) ∧
        (∀ t : ℝ, 0 < t → t ≤ 1 →
          Integrable (fiberSupertrace
            (fun x => Hp t x - diagonalHeatPolynomial4 Up 2 t x)
            (fun x => Hn t x - diagonalHeatPolynomial4 Un 2 t x))
            μ ∧
          |∫ x, fiberSupertrace
            (fun x => Hp t x - diagonalHeatPolynomial4 Up 2 t x)
            (fun x => Hn t x - diagonalHeatPolynomial4 Un 2 t x) x
            ∂μ| ≤
            4 * (Cb * t) * μ.real univ) ∧
        Tendsto (fun t : ℝ => ∫ x, fiberSupertrace
          (fun x => Hp t x - diagonalHeatPolynomial4 Up 2 t x)
          (fun x => Hn t x - diagonalHeatPolynomial4 Un 2 t x) x
          ∂μ) (𝓝[>] 0) (𝓝 0)

#check @IntegratedDiagonalRemainder4
#print IntegratedDiagonalRemainder4
#print axioms IntegratedDiagonalRemainder4
end IndexTheory.SpinCIndex.ProIntegratedRemainderPredicateConsumer
