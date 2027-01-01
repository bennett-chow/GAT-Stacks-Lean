import IndexTheory.Donaldson.LatticeThetaAnalytic
import IndexTheory.Donaldson.ThetaUnitVector

/-!
# Normalization of lattice theta quotients at the infinite cusp

The zero vector supplies the constant term one.  Every nonzero integral
positive norm is at least one, so its Gaussian tail tends to zero uniformly
in the real part.  This determines the value of a constant theta quotient.
-/

namespace IndexTheory.Donaldson
open Complex Filter
open scoped UpperHalfPlane Topology

universe u
variable {V : Type u} [AddCommGroup V] [Module ℤ V]
  [Module.Free ℤ V] [Module.Finite ℤ V]

/-- The actual theta series tends to one along the entire infinite cusp. -/
theorem integralTheta_tendsto_one_atImInfty (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) :
    Tendsto (fun τ : ℍ => integralTheta B τ) UpperHalfPlane.atImInfty (𝓝 1) := by
  have hw : ∀ v : {v : V // v ≠ 0}, (1 : ℝ) ≤ (B v v : ℝ) := by
    intro v
    have hv := hP v v.property
    have hv' : (1 : ℤ) ≤ B v v := by omega
    exact_mod_cast hv'
  have ht := tendsto_gaussianTheta_zero_atImInfty (by norm_num : (0 : ℝ) < 1) hw
    ((summable_integralForm_gaussian B hS hP (by norm_num : (0 : ℝ) < 1)).subtype (· ≠ 0))
  have hh := ht.const_add 1
  simp only [add_zero] at hh
  convert hh using 1
  ext τ
  exact integralTheta_eq_one_add_nonzero B
    (summable_norm_integralForm_theta B hS hP τ.im_pos).of_norm

omit [Module.Free ℤ V] [Module.Finite ℤ V] in
/-- Normalization of mathlib's standard one-dimensional theta series. -/
theorem jacobiTheta_tendsto_one_atImInfty :
    Tendsto (fun τ : ℍ => jacobiTheta τ) UpperHalfPlane.atImInfty (𝓝 1) := by
  have him : Tendsto Complex.im (comap Complex.im atTop) atTop := tendsto_comap
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (him.const_mul_atTop Real.pi_pos)
  have he' : Tendsto (fun τ : ℂ => Real.exp (-Real.pi * τ.im))
      (comap Complex.im atTop) (𝓝 0) := by
    convert he using 1
    ext τ
    congr 1
    ring
  have ht := (isBigO_at_im_infty_jacobiTheta_sub_one.trans_tendsto he').comp
    UpperHalfPlane.tendsto_coe_atImInfty
  have hh := ht.add_const 1
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hh

omit [Module.Free ℤ V] [Module.Finite ℤ V] in
/-- Rank zero is included in the standard theta normalization. -/
theorem standardTheta_tendsto_one_atImInfty (n : ℕ) :
    Tendsto (fun τ : ℍ => standardTheta n τ) UpperHalfPlane.atImInfty (𝓝 1) := by
  simpa only [standardTheta, one_pow] using jacobiTheta_tendsto_one_atImInfty.pow n

/-- The actual normalized theta quotient tends to one. -/
theorem integralTheta_quotient_tendsto_one_atImInfty (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) (n : ℕ) :
    Tendsto (fun τ : ℍ => integralTheta B τ / standardTheta n τ)
      UpperHalfPlane.atImInfty (𝓝 1) := by
  have hd := (integralTheta_tendsto_one_atImInfty B hS hP).div
    (standardTheta_tendsto_one_atImInfty n) (by norm_num : (1 : ℂ) ≠ 0)
  rw [div_one] at hd
  convert hd using 1

end IndexTheory.Donaldson
