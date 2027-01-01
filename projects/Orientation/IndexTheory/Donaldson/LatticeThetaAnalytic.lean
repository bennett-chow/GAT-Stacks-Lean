import IndexTheory.Donaldson.RealLattice
import IndexTheory.Donaldson.FiniteGaussianSummability
import IndexTheory.Donaldson.GaussianThetaHolomorphic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Actual lattice theta convergence, holomorphy and shadow bounds

The positive constant in the Gaussian majorant is produced from the actual
integral bilinear form.  Consequently these results require only a finite free
integral module and a symmetric positive form, with no additional convergence
or real-positivity hypothesis.
-/

namespace IndexTheory.Donaldson
open Complex
open scoped BigOperators UpperHalfPlane Manifold

universe u
variable {V : Type u} [AddCommGroup V] [Module ℤ V]

/-- The actual quadratic exponent is nonnegative, including at zero. -/
theorem integralForm_nonneg (B : LinearMap.BilinForm ℤ V) (hP : PositiveDefinite B) (v : V) :
    0 ≤ (B v v : ℝ) := by
  by_cases hv : v = 0
  · simp [hv]
  · exact_mod_cast (hP v hv).le

/-- A uniform lower bound for the ordinary standard-lattice denominator in
a high strip.  It is independent of the real part. -/
theorem half_le_norm_jacobiTheta_of_one_le_im {τ : ℂ} (hτ : 1 ≤ τ.im) :
    1 / 2 ≤ ‖jacobiTheta τ‖ := by
  have him : 0 < τ.im := by linarith
  have hq : Real.exp (-Real.pi * τ.im) < 1 / 5 := by
    have he : 5 < Real.exp (Real.pi * τ.im) := by
      have hp : 3 < Real.pi * τ.im := by nlinarith [Real.pi_gt_three]
      have := Real.quadratic_le_exp_of_nonneg (mul_pos Real.pi_pos him).le
      nlinarith
    rw [neg_mul, Real.exp_neg]
    simpa only [one_div] using
      (inv_lt_inv₀ (Real.exp_pos (Real.pi * τ.im)) (by norm_num : (0 : ℝ) < 5)).mpr he
  have hb : 2 / (1 - Real.exp (-Real.pi * τ.im)) * Real.exp (-Real.pi * τ.im) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div,
      div_le_iff₀ (by linarith : 0 < 1 - Real.exp (-Real.pi * τ.im))]
    linarith
  have hn := (norm_jacobiTheta_sub_one_le him).trans hb
  have ht := norm_sub_le (jacobiTheta τ) (jacobiTheta τ - 1)
  rw [sub_sub_cancel, norm_one] at ht
  linarith

variable [Module.Free ℤ V] [Module.Finite ℤ V]

/-- Every positive-height Gaussian of the actual integral form converges. -/
theorem summable_integralForm_gaussian (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) {y : ℝ} (hy : 0 < y) :
    Summable (fun v : V => Real.exp (-Real.pi * (B v v : ℝ) * y)) := by
  classical
  let b := Module.finBasis ℤ V
  obtain ⟨δ, hδ, hbound⟩ := integralForm_exists_coordinate_lower_bound b B hS hP
  apply summable_gaussian_of_integral_coordinates b.equivFun hδ hy (C := 0)
  intro v
  simpa only [sub_zero] using hbound v

/-- Absolute convergence of the actual ordinary integral theta series. -/
theorem summable_norm_integralForm_theta (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun v : V => ‖exp (Real.pi * I * ((B v v : ℝ) : ℂ) * τ)‖) := by
  simpa only [norm_gaussianTheta_term] using summable_integralForm_gaussian B hS hP hτ

/-- Normal convergence of the ordinary theta series on the upper half-plane. -/
theorem summableLocallyUniformlyOn_integralForm_theta (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) :
    SummableLocallyUniformlyOn
      (fun (v : V) (τ : ℂ) => exp (Real.pi * I * ((B v v : ℝ) : ℂ) * τ))
      {τ : ℂ | 0 < τ.im} :=
  summableLocallyUniformlyOn_gaussianTheta (integralForm_nonneg B hP)
    (fun _ hy => summable_integralForm_gaussian B hS hP hy)

/-- Genuine manifold holomorphy of the ordinary theta series. -/
theorem mdifferentiable_integralForm_theta (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) :
    MDiff (fun τ : ℍ => gaussianTheta (fun v => (B v v : ℝ)) τ) :=
  mdifferentiable_gaussianTheta (integralForm_nonneg B hP)
    (fun _ hy => summable_integralForm_gaussian B hS hP hy)

/-- The ordinary theta quotient is uniformly bounded at the infinite cusp.
Since the estimate is independent of the real part, it also applies after
translation by one. -/
theorem integralForm_quotient_uniformly_bounded (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) :
    ∃ C : ℝ, ∀ τ : ℍ, 1 ≤ τ.im →
      ‖gaussianTheta (fun v => (B v v : ℝ)) τ / jacobiTheta τ ^ Module.finrank ℤ V‖ ≤ C := by
  let C₀ : ℝ := ∑' v : V, Real.exp (-Real.pi * (B v v : ℝ) * 1)
  refine ⟨C₀ / ((1 / 2 : ℝ) ^ Module.finrank ℤ V), ?_⟩
  intro τ hτ
  have hnum : ‖gaussianTheta (fun v => (B v v : ℝ)) τ‖ ≤ C₀ := by
    have hh := norm_gaussianTheta_le (integralForm_nonneg B hP)
      (summable_integralForm_gaussian B hS hP (by norm_num : (0 : ℝ) < 1)) hτ
    simpa only [mul_zero, zero_mul, Real.exp_zero, one_mul] using hh
  have hden := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (half_le_norm_jacobiTheta_of_one_le_im hτ) (Module.finrank ℤ V)
  rw [norm_div, norm_pow]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden).trans
    (div_le_div_of_nonneg_right hnum (by positivity))

/-- The shadow Gaussian converges at every positive height, for every shift.
No characteristic property is needed for convergence. -/
theorem summable_integralForm_shadow_gaussian (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) (c : V) {y : ℝ} (hy : 0 < y) :
    Summable (fun v : V => Real.exp (-Real.pi * integralShadowExponent B c v * y)) := by
  let : IsAddTorsionFree V := IsAddTorsionFree.of_isTorsionFree ℤ V
  exact summable_integralShadow_of_summable B c
    (summable_integralForm_gaussian B hS hP (div_pos hy (by norm_num)))

/-- Holomorphy of the actual integral-coordinate shadow theta series. -/
theorem mdifferentiable_integralForm_shadow_theta (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) (c : V) :
    MDiff (fun τ : ℍ => integralShadowTheta B c τ) := by
  apply mdifferentiable_gaussianTheta
  · intro v
    exact div_nonneg (integralForm_nonneg B hP _) (by norm_num)
  · intro y hy
    exact summable_integralForm_shadow_gaussian B hS hP c hy

/-- A completed uniform shadow quotient bound from the actual lattice
hypotheses.  The constant is finite and independent of both coordinates of
`τ` throughout the high strip. -/
theorem integralForm_shadow_quotient_uniformly_bounded (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) (hbound : CharacteristicBound B)
    {c : V} (hc : IsCharacteristic B c) :
    ∃ C : ℝ, ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖integralShadowTheta B c τ / halfShiftedTheta τ ^ Module.finrank ℤ V‖ ≤ C := by
  refine ⟨Real.exp (Real.pi * ((Module.finrank ℤ V : ℝ) / 4) * (1 / 2)) *
    ∑' v, Real.exp (-Real.pi * integralShadowExponent B c v * (1 / 2)), ?_⟩
  intro τ hτ
  exact norm_integralShadowTheta_div_halfShiftedTheta_pow_le B hbound hc
    (summable_integralForm_shadow_gaussian B hS hP c (by norm_num : (0 : ℝ) < 1 / 2)) hτ hτ

end IndexTheory.Donaldson
