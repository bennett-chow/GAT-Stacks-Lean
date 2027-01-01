import IndexTheory.Donaldson.LatticeRealization
import IndexTheory.Donaldson.ElkiesAnalyticReduction
import IndexTheory.Donaldson.External.SpherePacking.CohnElkies.PoissonSummationGeneral
import IndexTheory.Donaldson.GaussianFourierAdapter
import IndexTheory.Donaldson.GaussianSchwartz

/-!
# Poisson transformations of the actual integral theta sums

The integral summation index is transported through the concrete Euclidean
lattice equivalence. The characteristic condition supplies the exact phase of
the half-shifted Poisson formula.
-/

namespace IndexTheory.Donaldson

open Complex Matrix Module ModularGroup
open scoped BigOperators UpperHalfPlane FourierTransform
noncomputable section

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℤ V]

theorem tsum_integralLattice_eq
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B)
    (f : EuclideanSpace ℝ ι → ℂ) :
    (∑' x : integralEuclideanLattice b B hS hU hP, f x) =
      ∑' v : V, f (integralRealization b B v) :=
  ((integralLatticeEquiv b B hS hU hP).toEquiv.tsum_eq (f := fun x => f x)).symm

theorem gaussian_integralRealization
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) (v : V) (τ : ℂ) :
    exp (Real.pi * I * (‖integralRealization b B v‖ : ℂ) ^ 2 * τ) =
      exp (Real.pi * I * ((B v v : ℝ) : ℂ) * τ) := by
  rw [← ofReal_pow, integralRealization_norm_sq b B hS hP]

theorem gaussian_integralRealization_shadow
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) (c v : V) (τ : ℂ) :
    exp (Real.pi * I *
      (‖(1 / 2 : ℝ) • integralRealization b B c + integralRealization b B v‖ : ℂ) ^ 2 * τ) =
      exp (Real.pi * I * (integralShadowExponent B c v : ℂ) * τ) := by
  rw [← ofReal_pow, integralRealization_shadow_norm_sq b B hS hP]
  rfl

/-- Characteristic parity is exactly the Fourier phase needed at the other cusp. -/
theorem characteristic_exp_pi_pairing
    (B : LinearMap.BilinForm ℤ V) {c : V} (hc : IsCharacteristic B c) (v : V) :
    exp (Real.pi * I * ((B c v : ℝ) : ℂ)) =
      exp (Real.pi * I * ((B v v : ℝ) : ℂ)) := by
  obtain ⟨k, hk⟩ := hc v
  apply exp_eq_exp_iff_exists_int.mpr
  refine ⟨k, ?_⟩
  have hh : ((B c v : ℝ) : ℂ) - ((B v v : ℝ) : ℂ) = 2 * (k : ℂ) := by
    exact_mod_cast hk
  linear_combination (Real.pi * I) * hh

theorem characteristic_realization_phase
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) {c : V}
    (hc : IsCharacteristic B c) (v : V) :
    exp (2 * Real.pi * I *
      (inner ℝ ((1 / 2 : ℝ) • integralRealization b B c)
        (integralRealization b B v) : ℂ)) =
      exp (Real.pi * I * ((B v v : ℝ) : ℂ)) := by
  rw [real_inner_smul_left, integralRealization_inner b B hS hP]
  have he : 2 * (Real.pi : ℂ) * I * ((1 / 2 : ℝ) * (B c v : ℝ)) =
      Real.pi * I * ((B c v : ℝ) : ℂ) := by push_cast; ring
  rw [ofReal_mul, he, characteristic_exp_pi_pairing B hc v]

/-- Translation by one is the characteristic phase, checked on each actual
integral term before taking the sum. -/
theorem integralTheta_one_add_eq_characteristic
    (B : LinearMap.BilinForm ℤ V) {c : V} (hc : IsCharacteristic B c) (τ : ℂ) :
    integralTheta B (1 + τ) =
      ∑' v : V, exp (Real.pi * I * ((B v v : ℝ) : ℂ) * τ) *
        exp (Real.pi * I * ((B c v : ℝ) : ℂ)) := by
  apply tsum_congr
  intro v
  rw [characteristic_exp_pi_pairing B hc v, ← exp_add]
  congr 1
  push_cast
  ring

/-- Poisson summation with both indices reidentified with the original integral
module. The actual lattice covolume and actual dual disappear by proved facts. -/
theorem integralForm_poisson {d : ℕ}
    (b : Basis (Fin d) ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑' v : V, f (x + integralRealization b B v)) =
      ∑' v : V, (𝓕 (fun y => f y) (integralRealization b B v)) *
        exp (2 * Real.pi * I * (inner ℝ x (integralRealization b B v) : ℂ)) := by
  let L := integralEuclideanLattice b B hS hU hP
  have hdual : SchwartzMap.dualLattice L = L :=
    integralEuclideanLattice_dualSubmodule b B hS hU hP
  have hp := SchwartzMap.poissonSummation_lattice (L := L) f x
  rw [hdual] at hp
  have hvolume : ZLattice.covolume L
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) = 1 :=
    integralEuclideanLattice_covolume b B hS hU hP
  rw [hvolume] at hp
  simp only [ofReal_one, div_one, one_mul, ← RCLike.inner_eq_wInner_one] at hp
  change (∑' y : integralEuclideanLattice b B hS hU hP, f (x + y)) =
    ∑' y : integralEuclideanLattice b B hS hU hP,
      𝓕 (fun y => f y) y * exp (2 * Real.pi * I * (inner ℝ x y : ℂ)) at hp
  rw [tsum_integralLattice_eq b B hS hU hP (fun y => f (x + y)),
    tsum_integralLattice_eq b B hS hU hP
      (fun y => 𝓕 (fun z => f z) y * exp (2 * Real.pi * I * (inner ℝ x y : ℂ)))] at hp
  exact hp

/-- The S transformation after supplying the actual Gaussian Schwartz function
and its exact Fourier transform. These are explicit proved-producer inputs,
not an assumed functional equation. -/
theorem integralTheta_S_of_gaussian {d : ℕ}
    (b : Basis (Fin d) ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) (τ : ℍ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hf : ∀ x, f x = exp (Real.pi * I * (‖x‖ : ℂ) ^ 2 * (τ : ℂ)))
    (hfourier : ∀ x, 𝓕 (fun y => f y) x =
      (((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ d)⁻¹ *
        exp (Real.pi * I * (‖x‖ : ℂ) ^ 2 * ((S • τ : ℍ) : ℂ))) :
    integralTheta B (S • τ : ℍ) =
      ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ d * integralTheta B τ := by
  have hp := integralForm_poisson b B hS hU hP f 0
  simp only [zero_add, inner_zero_left, ofReal_zero, mul_zero, exp_zero, mul_one] at hp
  have hleft : (∑' v : V, f (integralRealization b B v)) = integralTheta B τ := by
    apply tsum_congr
    intro v
    rw [hf, gaussian_integralRealization b B hS hP]
  have hright : (∑' v : V, 𝓕 (fun y => f y) (integralRealization b B v)) =
      (((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ d)⁻¹ * integralTheta B (S • τ : ℍ) := by
    simp_rw [hfourier, gaussian_integralRealization b B hS hP]
    rw [tsum_mul_left]
    rfl
  rw [hleft, hright] at hp
  have hfactor : ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ d ≠ 0 :=
    pow_ne_zero _ (theta_S_factor_ne_zero τ)
  have hh := congrArg (fun z : ℂ => ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ d * z) hp
  simpa only [← mul_assoc, mul_inv_cancel₀ hfactor, one_mul] using hh.symm

/-- Physical translation by half a characteristic vector gives the TS law,
with the same principal-root Fourier multiplier as the S law. -/
theorem integralTheta_TS_of_gaussian {d : ℕ}
    (b : Basis (Fin d) ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B)
    (c : V) (hc : IsCharacteristic B c) (τ : ℍ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hf : ∀ x, f x = exp (Real.pi * I * (‖x‖ : ℂ) ^ 2 * (τ : ℂ)))
    (hfourier : ∀ x, 𝓕 (fun y => f y) x =
      (((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ d)⁻¹ *
        exp (Real.pi * I * (‖x‖ : ℂ) ^ 2 * ((S • τ : ℍ) : ℂ))) :
    integralTheta B (T • (S • τ) : ℍ) =
      ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ d * integralShadowTheta B c τ := by
  have hp := integralForm_poisson b B hS hU hP f
    ((1 / 2 : ℝ) • integralRealization b B c)
  have hleft : (∑' v : V,
      f ((1 / 2 : ℝ) • integralRealization b B c + integralRealization b B v)) =
      integralShadowTheta B c τ := by
    apply tsum_congr
    intro v
    rw [hf, gaussian_integralRealization_shadow b B hS hP]
  have harg : ((T • (S • τ) : ℍ) : ℂ) = 1 + ((S • τ : ℍ) : ℂ) := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    simp
  have hright : (∑' v : V,
      (𝓕 (fun y => f y) (integralRealization b B v)) *
        exp (2 * Real.pi * I *
          (inner ℝ ((1 / 2 : ℝ) • integralRealization b B c)
            (integralRealization b B v) : ℂ))) =
      (((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ d)⁻¹ *
        integralTheta B (T • (S • τ) : ℍ) := by
    rw [harg, integralTheta_one_add_eq_characteristic B hc, ← tsum_mul_left]
    apply tsum_congr
    intro v
    rw [hfourier, gaussian_integralRealization b B hS hP,
      characteristic_realization_phase b B hS hP hc,
      characteristic_exp_pi_pairing B hc]
    ring
  rw [hleft, hright] at hp
  have hfactor : ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ d ≠ 0 :=
    pow_ne_zero _ (theta_S_factor_ne_zero τ)
  have hh := congrArg (fun z : ℂ => ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ d * z) hp
  simpa only [← mul_assoc, mul_inv_cancel₀ hfactor, one_mul] using hh.symm

/-- The independent Gaussian Fourier theorem supplies the exact transform of
any Schwartz representative of the actual Gaussian. -/
theorem gaussianSchwartz_fourier_of_apply {d : ℕ} (τ : ℍ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hf : ∀ x, f x = euclideanGaussian τ x) (x : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun y => f y) x = (((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ d)⁻¹ *
      exp (Real.pi * I * (‖x‖ : ℂ) ^ 2 * ((S • τ : ℍ) : ℂ)) := by
  have he : (fun y => f y) = euclideanGaussian τ := funext hf
  rw [he, gaussianFourier]
  simp only [finrank_euclideanSpace_fin, euclideanGaussian]

variable [Module.Free ℤ V] [Module.Finite ℤ V]

/-- The S transformation of the actual theta series of any positive definite
symmetric unimodular integral lattice. -/
theorem integralTheta_S
    (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm)
    (hU : IsUnimodular B) (hP : PositiveDefinite B) (τ : ℍ) :
    integralTheta B (S • τ : ℍ) =
      ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ Module.finrank ℤ V * integralTheta B τ := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℤ V))
  exact integralTheta_S_of_gaussian (Module.finBasis ℤ V) B hS hU hP τ
    (gaussianSchwartz E τ)
    (fun x => gaussianSchwartz_apply E τ x)
    (gaussianSchwartz_fourier_of_apply τ (gaussianSchwartz E τ)
      (fun x => gaussianSchwartz_apply E τ x))

/-- The TS transformation of the actual theta series, with physical
half-characteristic shadow and the exact principal-root multiplier. -/
theorem integralTheta_TS
    (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm)
    (hU : IsUnimodular B) (hP : PositiveDefinite B)
    (c : V) (hc : IsCharacteristic B c) (τ : ℍ) :
    integralTheta B (T • (S • τ) : ℍ) =
      ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ Module.finrank ℤ V * integralShadowTheta B c τ := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℤ V))
  exact integralTheta_TS_of_gaussian (Module.finBasis ℤ V) B hS hU hP c hc τ
    (gaussianSchwartz E τ)
    (fun x => gaussianSchwartz_apply E τ x)
    (gaussianSchwartz_fourier_of_apply τ (gaussianSchwartz E τ)
      (fun x => gaussianSchwartz_apply E τ x))

/-- Both arbitrary-lattice Poisson identities, with all geometric and analytic
inputs discharged by their concrete producers. -/
theorem latticePoissonStatement : LatticePoissonStatement := by
  intro L _ _ _ _ B hS hU hP
  exact ⟨integralTheta_S B hS hU hP, integralTheta_TS B hS hU hP⟩

end
end IndexTheory.Donaldson
