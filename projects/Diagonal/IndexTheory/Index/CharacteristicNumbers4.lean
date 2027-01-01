import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-four characteristic-polynomial algebra

The variable `X` below records **half** the differential-form degree. In a
commutative rational algebra, `c` represents a degree-two class and `p` a
degree-four class. The polynomial multiplication computes the degree-four
part of `exp(c / 2) * Ahat`; it does not define or compute an analytic index.

A linear functional on the coefficient algebra models evaluation of a
four-class on a fundamental class. In particular, the number denoted `q`
is the evaluation of `c ^ 2`, never the square of the evaluation of `c`.
The final integer consequences take the signature and Dirac index
identities as explicit hypotheses. Their geometric and analytic proofs
remain separate obligations.
-/

namespace IndexTheory.Index

noncomputable section

open Polynomial

section CharacteristicPolynomials

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The terms of the Hirzebruch L-polynomial through form degree four.
The formal variable has form degree two. -/
def lPolynomialThroughFour (p : R) : R[X] :=
  1 + C ((1 / 3 : ℚ) • p) * X ^ 2

/-- The terms of the A-hat polynomial through form degree four. -/
def aHatPolynomialThroughFour (p : R) : R[X] :=
  1 - C ((1 / 24 : ℚ) • p) * X ^ 2

/-- The exponential of half the determinant first Chern class, truncated
through form degree four. This determinant normalization is the spin-c one. -/
def expHalfChernPolynomialThroughFour (c : R) : R[X] :=
  1 + C ((1 / 2 : ℚ) • c) * X + C ((1 / 8 : ℚ) • c ^ 2) * X ^ 2

/-- Product used to extract the spin-c characteristic expression.
The product can contain terms of form degrees six and eight; only its
coefficient at `2` is used for a four-manifold. -/
def spinCPolynomialThroughFour (c p : R) : R[X] :=
  expHalfChernPolynomialThroughFour c * aHatPolynomialThroughFour p

@[simp] theorem lPolynomialThroughFour_coeff_two (p : R) :
    (lPolynomialThroughFour p).coeff 2 = (1 / 3 : ℚ) • p := by
  simp [lPolynomialThroughFour, Polynomial.coeff_one]

@[simp] theorem aHatPolynomialThroughFour_coeff_two (p : R) :
    (aHatPolynomialThroughFour p).coeff 2 = -(1 / 24 : ℚ) • p := by
  simp [aHatPolynomialThroughFour, Polynomial.coeff_one]

@[simp] theorem spinCPolynomialThroughFour_coeff_zero (c p : R) :
    (spinCPolynomialThroughFour c p).coeff 0 = 1 := by
  simp [spinCPolynomialThroughFour, expHalfChernPolynomialThroughFour,
    aHatPolynomialThroughFour]

@[simp] theorem spinCPolynomialThroughFour_coeff_one (c p : R) :
    (spinCPolynomialThroughFour c p).coeff 1 = (1 / 2 : ℚ) • c := by
  simp [spinCPolynomialThroughFour, Polynomial.mul_coeff_one,
    expHalfChernPolynomialThroughFour, aHatPolynomialThroughFour, Polynomial.coeff_one]

/-- A genuine coefficient computation in the product of the two truncated
characteristic series. The answer is `c₁² / 8 - p₁ / 24`. -/
@[simp] theorem spinCPolynomialThroughFour_coeff_two (c p : R) :
    (spinCPolynomialThroughFour c p).coeff 2 =
      (1 / 8 : ℚ) • c ^ 2 - (1 / 24 : ℚ) • p := by
  rw [spinCPolynomialThroughFour, Polynomial.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ,
    expHalfChernPolynomialThroughFour, aHatPolynomialThroughFour,
    Polynomial.coeff_one, Polynomial.coeff_X, sub_eq_add_neg, add_comm]

/-- Evaluation of the L-polynomial coefficient is one third of the
Pontryagin number, for any rational-linear evaluation. -/
theorem evaluate_lPolynomialThroughFour (evaluate : R →ₗ[ℚ] ℚ) (p : R) :
    evaluate ((lPolynomialThroughFour p).coeff 2) = evaluate p / 3 := by
  simp [div_eq_mul_inv, mul_comm]

/-- Evaluation of the A-hat coefficient is minus one twenty-fourth of the
Pontryagin number. -/
theorem evaluate_aHatPolynomialThroughFour (evaluate : R →ₗ[ℚ] ℚ) (p : R) :
    evaluate ((aHatPolynomialThroughFour p).coeff 2) = -evaluate p / 24 := by
  simp [div_eq_mul_inv, mul_comm]

/-- Linear evaluation of the spin-c coefficient. The square is taken in
`R` before applying the linear functional. -/
theorem evaluate_spinCPolynomialThroughFour (evaluate : R →ₗ[ℚ] ℚ) (c p : R) :
    evaluate ((spinCPolynomialThroughFour c p).coeff 2) =
      evaluate (c ^ 2) / 8 - evaluate p / 24 := by
  simp [div_eq_mul_inv, mul_comm]

/-- Real-valued evaluation is the interface used by curvature integrals.
This lemma only uses linearity; it supplies no integration or Chern-Weil
comparison theorem. -/
theorem evaluate_real_lPolynomialThroughFour (evaluate : R →ₗ[ℚ] ℝ) (p : R) :
    evaluate ((lPolynomialThroughFour p).coeff 2) = evaluate p / 3 := by
  simp [Rat.smul_def, div_eq_mul_inv, mul_comm]

/-- Real-valued evaluation of the degree-four A-hat coefficient. -/
theorem evaluate_real_aHatPolynomialThroughFour (evaluate : R →ₗ[ℚ] ℝ) (p : R) :
    evaluate ((aHatPolynomialThroughFour p).coeff 2) = -evaluate p / 24 := by
  simp [Rat.smul_def, div_eq_mul_inv, mul_comm]

/-- Real-valued evaluation of the spin-c coefficient, retaining the square
of the degree-two class inside the coefficient algebra. -/
theorem evaluate_real_spinCPolynomialThroughFour
    (evaluate : R →ₗ[ℚ] ℝ) (c p : R) :
    evaluate ((spinCPolynomialThroughFour c p).coeff 2) =
      evaluate (c ^ 2) / 8 - evaluate p / 24 := by
  simp [Rat.smul_def, div_eq_mul_inv, mul_comm]

/-- The degree-four expression commutes with rational algebra maps.
Geometric comparison maps must separately be constructed as such maps. -/
theorem map_spinCPolynomialThroughFour_coeff_two
    {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (c p : R) :
    f ((spinCPolynomialThroughFour c p).coeff 2) =
      (spinCPolynomialThroughFour (f c) (f p)).coeff 2 := by
  simp

end CharacteristicPolynomials

section IndexConsequences

/-- Eliminating the Pontryagin number between the two index formulas.
Both formulas are hypotheses: this is an arithmetic bridge to Donaldson,
not a proof of either geometric index theorem. -/
theorem spinC_index_identity_of_characteristic_numbers (q sigma k : ℤ) (p : ℚ)
    (hSignature : (sigma : ℚ) = p / 3)
    (hDirac : (k : ℚ) = (q : ℚ) / 8 - p / 24) :
    8 * k = q - sigma := by
  have h : (8 : ℚ) * k = q - sigma := by linarith
  exact_mod_cast h

/-- The same elimination when characteristic numbers are obtained as real
integrals. Integrality of the two indices and of `q` is supplied separately. -/
theorem spinC_index_identity_of_real_characteristic_numbers
    (q sigma k : ℤ) (p : ℝ)
    (hSignature : (sigma : ℝ) = p / 3)
    (hDirac : (k : ℝ) = (q : ℝ) / 8 - p / 24) :
    8 * k = q - sigma := by
  have h : (8 : ℝ) * k = q - sigma := by linarith
  exact_mod_cast h

/-- Conditional elimination starting from the actual polynomial coefficients
and a linear evaluation on the coefficient algebra. -/
theorem spinC_index_identity_of_evaluated_polynomials
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (evaluate : R →ₗ[ℚ] ℚ) (c p : R) (q sigma k : ℤ)
    (hSquare : evaluate (c ^ 2) = q)
    (hSignature : (sigma : ℚ) = evaluate ((lPolynomialThroughFour p).coeff 2))
    (hDirac : (k : ℚ) = evaluate ((spinCPolynomialThroughFour c p).coeff 2)) :
    8 * k = q - sigma := by
  apply spinC_index_identity_of_characteristic_numbers q sigma k (evaluate p)
  · simpa only [evaluate_lPolynomialThroughFour] using hSignature
  · simpa only [evaluate_spinCPolynomialThroughFour, hSquare] using hDirac

/-- The same bridge with a real-valued linear evaluation, as provided by
integration after the relevant geometric identifications have been proved. -/
theorem spinC_index_identity_of_real_evaluated_polynomials
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (evaluate : R →ₗ[ℚ] ℝ) (c p : R) (q sigma k : ℤ)
    (hSquare : evaluate (c ^ 2) = q)
    (hSignature : (sigma : ℝ) = evaluate ((lPolynomialThroughFour p).coeff 2))
    (hDirac : (k : ℝ) = evaluate ((spinCPolynomialThroughFour c p).coeff 2)) :
    8 * k = q - sigma := by
  apply spinC_index_identity_of_real_characteristic_numbers q sigma k (evaluate p)
  · simpa only [evaluate_real_lPolynomialThroughFour] using hSignature
  · simpa only [evaluate_real_spinCPolynomialThroughFour, hSquare] using hDirac

/-- The integer equation, rather than integer division, gives the required
modulo-eight constraint. -/
theorem spinC_index_identity_implies_divisibility (q sigma k : ℤ)
    (hIndex : 8 * k = q - sigma) : 8 ∣ q - sigma :=
  ⟨k, hIndex.symm⟩

/-- Specialization to a negative definite form of rank `n`. The geometric
signature computation is the explicit hypothesis `sigma = -n`. -/
theorem spinC_index_identity_negative_definite (q sigma k n : ℤ)
    (hIndex : 8 * k = q - sigma) (hSignature : sigma = -n) :
    8 * k = q + n := by
  simpa only [hSignature, sub_neg_eq_add] using hIndex

/-- Real dimension doubles complex dimension on finite-dimensional kernel
and cokernel spaces. This does not assert the Fredholm property of any
geometric operator. Subtractions occur in the integers, not the naturals. -/
theorem real_index_eq_twice_complex_index
    (K C : Type*) [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ K]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C] :
    (Module.finrank ℝ K : ℤ) - (Module.finrank ℝ C : ℤ) =
      2 * ((Module.finrank ℂ K : ℤ) - (Module.finrank ℂ C : ℤ)) := by
  have hK : Module.finrank ℝ K = 2 * Module.finrank ℂ K := by
    rw [Module.finrank_eq_card_basis
      (Complex.basisOneI.smulTower (Module.finBasis ℂ K))]
    simp
  have hC : Module.finrank ℝ C = 2 * Module.finrank ℂ C := by
    rw [Module.finrank_eq_card_basis
      (Complex.basisOneI.smulTower (Module.finBasis ℂ C))]
    simp
  rw [hK, hC]
  push_cast
  ring

/-- Relates the real deformation dimension to the usual characteristic
number expression, once the index and Betti-number identities have been
proved. No existence, smoothness, or compactness of a moduli space is assumed
or concluded. The formula allows disconnected closed four-manifolds. -/
theorem sw_expected_dimension_of_index_and_betti_numbers
    (q sigma chi k d bZero bOne bPlus bMinus : ℤ)
    (hIndex : 8 * k = q - sigma)
    (hSignature : sigma = bPlus - bMinus)
    (hEuler : chi = 2 * bZero - 2 * bOne + bPlus + bMinus)
    (hDimension : d = 2 * k - (bZero - bOne + bPlus)) :
    4 * d = q - (2 * chi + 3 * sigma) := by
  linarith

/-- Connected, simply connected, negative definite specialization of the
real deformation-index formula. The three Betti values are explicit inputs. -/
theorem sw_expected_dimension_negative_definite
    (k d bZero bOne bPlus : ℤ)
    (hDimension : d = 2 * k - (bZero - bOne + bPlus))
    (hZero : bZero = 1) (hOne : bOne = 0) (hPlus : bPlus = 0) :
    d = 2 * k - 1 := by
  simpa only [hZero, hOne, hPlus, sub_zero, add_zero] using hDimension

end IndexConsequences

end

end IndexTheory.Index
