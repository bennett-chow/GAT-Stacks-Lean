import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Verified theta-function reuse

Only the standard lattice factor is treated here. There is no assertion of
Elkies' theorem, general-lattice Poisson summation, or theta nonvanishing.
-/
namespace IndexTheory.Donaldson
open Complex
open scoped UpperHalfPlane

/-- The theta function of the standard rank-n lattice, in product form. -/
noncomputable def standardTheta (n : ℕ) (τ : ℂ) : ℂ := jacobiTheta τ ^ n

theorem standardTheta_T_sq (n : ℕ) (τ : ℍ) :
    standardTheta n (ModularGroup.T ^ 2 • τ : ℍ) = standardTheta n τ := by
  simp only [standardTheta, jacobiTheta_T_sq_smul]

theorem standardTheta_S (n : ℕ) (τ : ℍ) :
    standardTheta n (ModularGroup.S • τ : ℍ) =
      ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ n * standardTheta n τ := by
  simp only [standardTheta, jacobiTheta_S_smul, mul_pow]

/-- Rank zero requires neither a theta quotient nor a nonvanishing argument. -/
@[simp] theorem standardTheta_zero (τ : ℂ) : standardTheta 0 τ = 1 := by
  simp [standardTheta]

end IndexTheory.Donaldson
