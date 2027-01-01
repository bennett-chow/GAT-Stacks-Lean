import IndexTheory.SpinCIndex.IntegratedRemainder

/-! Transparent fixed-dimension diagonal Gaussian polynomial. Naming the
repeated dependent-fiber expression keeps the original geometric consumer
statements tractable to elaborate, without changing any coefficient or scale. -/

noncomputable section
open ContinuousLinearMap
namespace IndexTheory.SpinCIndex.ProDiagonalPolynomialFieldConsumer

variable {X : Type*} {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]

/-- The exact dimension-four diagonal Gaussian polynomial through order N.
This is an algebraic expression, also totalized at t=0; its heat interpretation
is used only at positive time. Coefficient maps remain on the original fibers. -/
def diagonalHeatPolynomial4 (U : ℕ → ∀ x, E x →L[ℂ] E x) (N : ℕ) (t : ℝ)
    (x : X) : E x →L[ℂ] E x :=
  ((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • U k x

#check @diagonalHeatPolynomial4
#print axioms diagonalHeatPolynomial4

end IndexTheory.SpinCIndex.ProDiagonalPolynomialFieldConsumer
