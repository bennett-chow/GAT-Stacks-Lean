import IndexTheory.Donaldson.ThetaModularTransport
import IndexTheory.Donaldson.HalfShiftedTransform

/-!
# Global nonvanishing of the actual Jacobi theta constant

The high-strip half-shift estimate supplies the last input to modular transport.
This closes the denominator-nonvanishing obligation in the Elkies quotient;
arbitrary-lattice theta identities and their cusp bounds remain separate work.
-/

namespace IndexTheory.Donaldson

open Complex
open scoped UpperHalfPlane

theorem thetaTripleNonvanishing_all (τ : ℍ) : thetaTripleNonvanishing τ :=
  thetaTripleNonvanishing_of_high_strip jacobiTheta_TS_ne_zero_of_half_le_im τ

/-- The actual Jacobi theta function has no zeros in the upper half-plane. -/
theorem jacobiTheta_ne_zero (τ : ℍ) : jacobiTheta τ ≠ 0 :=
  (thetaTripleNonvanishing_all τ).1

theorem jacobiTheta_ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ ≠ 0 :=
  jacobiTheta_ne_zero ⟨τ, hτ⟩

theorem standardTheta_ne_zero (n : ℕ) (τ : ℍ) : standardTheta n τ ≠ 0 :=
  pow_ne_zero n (jacobiTheta_ne_zero τ)

/-- Holomorphy of the reciprocal denominator is a consequence of the genuine
global nonvanishing theorem, not an extra input to the quotient construction. -/
theorem differentiableAt_inv_standardTheta (n : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (fun z => (standardTheta n z)⁻¹) τ := by
  exact ((differentiableAt_jacobiTheta hτ).pow n).inv
    (pow_ne_zero n (jacobiTheta_ne_zero_of_im_pos hτ))

end IndexTheory.Donaldson
