import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Four-dimensional normalization algebra

These are scalar algebra lemmas. Geometric norm identities and the
Chern–Gauss–Bonnet theorem remain separate blueprint obligations.
-/

namespace IndexTheory

noncomputable section

/-- The Euler polynomial in full tensor squared norms and scalar curvature. -/
def eulerPolynomial4 (rmSq ricSq scalar : ℝ) : ℝ :=
  rmSq - 4 * ricSq + scalar ^ 2

/-- Scalar multiplying oriented Riemannian volume in the four-dimensional Euler form. -/
def eulerDensity4 (rmSq ricSq scalar : ℝ) : ℝ :=
  eulerPolynomial4 rmSq ricSq scalar / (32 * Real.pi ^ 2)

/-- Converts the polynomial using the separately proved trace-free Ricci norm identity. -/
theorem eulerPolynomial4_traceFree (rmSq ricSq ricZeroSq scalar : ℝ)
    (hRic : ricSq = ricZeroSq + scalar ^ 2 / 4) :
    eulerPolynomial4 rmSq ricSq scalar = rmSq - 4 * ricZeroSq := by
  rw [eulerPolynomial4, hRic]
  ring

/-- The tensor-norm Weyl version. The curvature decomposition is an explicit hypothesis. -/
theorem eulerPolynomial4_weylTensor (rmSq ricSq ricZeroSq weylTensorSq scalar : ℝ)
    (hRic : ricSq = ricZeroSq + scalar ^ 2 / 4)
    (hRm : rmSq = weylTensorSq + 2 * ricZeroSq + scalar ^ 2 / 6) :
    eulerPolynomial4 rmSq ricSq scalar =
      weylTensorSq - 2 * ricZeroSq + scalar ^ 2 / 6 := by
  rw [eulerPolynomial4, hRic, hRm]
  ring

/-- Converts full Weyl tensor norm to the Hilbert–Schmidt norms on Λ²₊ and Λ²₋.
The essential factor four is a hypothesis here, not an unproved geometric assertion. -/
theorem eulerDensity4_weylOperator
    (rmSq ricSq ricZeroSq weylTensorSq wPlusSq wMinusSq scalar : ℝ)
    (hRic : ricSq = ricZeroSq + scalar ^ 2 / 4)
    (hRm : rmSq = weylTensorSq + 2 * ricZeroSq + scalar ^ 2 / 6)
    (hW : weylTensorSq = 4 * (wPlusSq + wMinusSq)) :
    eulerDensity4 rmSq ricSq scalar =
      (wPlusSq + wMinusSq - ricZeroSq / 2 + scalar ^ 2 / 24) /
        (8 * Real.pi ^ 2) := by
  unfold eulerDensity4
  rw [eulerPolynomial4_weylTensor _ _ _ _ _ hRic hRm, hW]
  field_simp
  ring

@[simp] theorem eulerDensity4_ricciFlat (rmSq : ℝ) :
    eulerDensity4 rmSq 0 0 = rmSq / (32 * Real.pi ^ 2) := by
  simp [eulerDensity4, eulerPolynomial4]

/-- Scalar rearrangement after an ALE CGB integral identity has been proved. -/
theorem ricciFlat_energy_of_normalized_identity (energy chi defect : ℝ)
    (h : energy / (32 * Real.pi ^ 2) = chi - defect) :
    energy = 32 * Real.pi ^ 2 * (chi - defect) := by
  have hpi : 32 * Real.pi ^ 2 ≠ 0 := by positivity
  exact (div_eq_iff hpi).mp h |>.trans (mul_comm _ _)

/-- Unit round S⁴: the full tensor norm is 24, Ricci norm 36, scalar curvature 12. -/
theorem eulerPolynomial4_roundSphere : eulerPolynomial4 24 36 12 = 24 := by
  norm_num [eulerPolynomial4]

/-- Product of two surfaces of constant curvatures a,b. This detects the cross term. -/
theorem eulerPolynomial4_surfaceProduct (a b : ℝ) :
    eulerPolynomial4 (4 * (a ^ 2 + b ^ 2)) (2 * (a ^ 2 + b ^ 2))
      (2 * (a + b)) = 8 * a * b := by
  unfold eulerPolynomial4
  ring

/-- Numerical cancellation in Chern's rank-four transgression formula.
The differential-form identities producing `b` and `f` are separate obligations. -/
theorem angularCoefficientCancellation (b f : ℝ) :
    (-(3 / 2 : ℝ) * b) / (12 * Real.pi ^ 2) +
      (b - f / 4) / (8 * Real.pi ^ 2) = -f / (32 * Real.pi ^ 2) := by
  field_simp
  ring

end
end IndexTheory
