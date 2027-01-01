import IndexTheory.Donaldson.ThetaSupport
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The actual Euclidean Gaussian and its Fourier transform

The square root uses mathlib's principal complex power. Its inverse law is
justified in the right half-plane, not assumed as an unrestricted power rule.
-/

namespace IndexTheory.Donaldson

open Complex ModularGroup
open scoped UpperHalfPlane FourierTransform Real

noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def euclideanGaussian (τ : ℍ) (v : V) : ℂ :=
  Complex.exp (π * Complex.I * (‖v‖ : ℂ) ^ 2 * (τ : ℂ))

theorem gaussianParameter_re_pos (τ : ℍ) : 0 < (-Complex.I * (τ : ℂ)).re := by
  simpa using τ.im_pos

theorem gaussianFactor_inv_cpow (τ : ℍ) (n : ℕ) :
    ((-Complex.I * (τ : ℂ))⁻¹) ^ (n / 2 : ℂ) =
      (((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ n)⁻¹ := by
  rw [Complex.inv_cpow _ _ (ne_of_lt (Complex.arg_lt_pi_iff.mpr
    (Or.inl (gaussianParameter_re_pos τ).le)))]
  congr 1
  rw [div_eq_mul_inv, Complex.cpow_nat_mul]
  simp only [one_div]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem gaussianFourier (τ : ℍ) (w : V) :
    𝓕 (euclideanGaussian (V := V) τ) w =
      (((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ Module.finrank ℝ V)⁻¹ *
        euclideanGaussian (S • τ) w := by
  let b : ℂ := -(π * Complex.I * (τ : ℂ))
  have hb : 0 < b.re := by
    simpa [b, Complex.mul_re, Complex.mul_im] using mul_pos Real.pi_pos τ.im_pos
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hdiv : (π : ℂ) / b = (-Complex.I * (τ : ℂ))⁻¹ := by
    dsimp [b]
    field_simp
  have hexp : - (π : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / b =
      π * Complex.I * (‖w‖ : ℂ) ^ 2 * ((S • τ : ℍ) : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    dsimp [b]
    field_simp
    simp [Complex.I_sq]
    ring
  have hfun : (fun v : V => Complex.exp (-b * (‖v‖ : ℂ) ^ 2)) =
      euclideanGaussian τ := by
    funext v
    dsimp [b, euclideanGaussian]
    congr 1
    ring
  rw [← hfun, fourier_gaussian_innerProductSpace hb w, hdiv,
    gaussianFactor_inv_cpow, hexp]
  rfl

end
end IndexTheory.Donaldson
