import IndexTheory.Donaldson.LatticeThetaLimits
import IndexTheory.Donaldson.ThetaGlobal
import IndexTheory.Donaldson.ThetaCuspConstancy
import IndexTheory.Donaldson.CharacteristicCoset
import IndexTheory.Donaldson.UnitSplitting

/-!
# Elkies reduced to two exact lattice Poisson identities

All convergence, denominator nonvanishing, holomorphy, cusp bounds, constancy,
unit-vector extraction and rank induction used below are proved. The two actual
arbitrary-lattice transformation identities remain an explicit open input.
They are not installed as axioms or typeclass fields.
-/

namespace IndexTheory.Donaldson

open Complex ModularGroup UpperHalfPlane Filter
open scoped UpperHalfPlane Manifold Topology

universe u
variable {V : Type u} [AddCommGroup V] [Module ℤ V]
  [Module.Free ℤ V] [Module.Finite ℤ V]

noncomputable def integralThetaQuotient (B : LinearMap.BilinForm ℤ V) (τ : ℍ) : ℂ :=
  integralTheta B τ / standardTheta (Module.finrank ℤ V) τ

theorem mdifferentiable_integralThetaQuotient (B : LinearMap.BilinForm ℤ V)
    (hSym : B.IsSymm) (hP : PositiveDefinite B) : MDiff (integralThetaQuotient B) := by
  intro τ
  have hnum := differentiableAt_gaussianTheta (integralForm_nonneg B hP)
    (fun _ hy => summable_integralForm_gaussian B hSym hP hy) τ.im_pos
  have hden := (differentiableAt_jacobiTheta τ.im_pos).pow (Module.finrank ℤ V)
  exact (hnum.div hden (standardTheta_ne_zero _ τ)).mdifferentiableAt.comp τ
    τ.mdifferentiable_coe

omit [Module.Free ℤ V] [Module.Finite ℤ V] in
theorem integralTheta_T_sq (B : LinearMap.BilinForm ℤ V) (τ : ℍ) :
    integralTheta B (T ^ 2 • τ : ℍ) = integralTheta B τ := by
  have harg : ((T ^ 2 • τ : ℍ) : ℂ) = 2 + (τ : ℂ) := by
    have he : T ^ (2 : ℕ) = T ^ (2 : ℤ) := rfl
    rw [he, modular_T_zpow_smul, coe_vadd]
    norm_cast
  unfold integralTheta
  rw [harg]
  exact gaussianTheta_two_add_of_int (fun v => B v v) τ

omit [Module.Free ℤ V] [Module.Finite ℤ V] in
theorem integralThetaQuotient_T_sq (B : LinearMap.BilinForm ℤ V) (τ : ℍ) :
    integralThetaQuotient B (T ^ 2 • τ) = integralThetaQuotient B τ := by
  simp only [integralThetaQuotient, integralTheta_T_sq, standardTheta_T_sq]

omit [Module.Free ℤ V] [Module.Finite ℤ V] in
theorem integralThetaQuotient_S (B : LinearMap.BilinForm ℤ V)
    (hS : ∀ τ : ℍ, integralTheta B (S • τ : ℍ) =
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ Module.finrank ℤ V * integralTheta B τ)
    (τ : ℍ) : integralThetaQuotient B (S • τ) = integralThetaQuotient B τ := by
  simp only [integralThetaQuotient, hS, standardTheta_S]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (theta_S_factor_ne_zero τ))

omit [Module.Free ℤ V] [Module.Finite ℤ V] in
theorem integralThetaQuotient_TS (B : LinearMap.BilinForm ℤ V) (c : V)
    (hTS : ∀ τ : ℍ, integralTheta B (T • (S • τ) : ℍ) =
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ Module.finrank ℤ V * integralShadowTheta B c τ)
    (τ : ℍ) : integralThetaQuotient B (T • (S • τ)) =
      integralShadowTheta B c τ / halfShiftedTheta τ ^ Module.finrank ℤ V := by
  simp only [integralThetaQuotient, hTS, standardTheta, jacobiTheta_TS_smul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (theta_S_factor_ne_zero τ))

/-- The actual theta quotient is one once the two precise transformation
identities have been supplied. Every other analytic input is a proved producer. -/
theorem integralThetaQuotient_eq_one_of_transformations
    (B : LinearMap.BilinForm ℤ V) (hSym : B.IsSymm) (hP : PositiveDefinite B)
    (hbound : CharacteristicBound B) (c : V) (hc : IsCharacteristic B c)
    (hS : ∀ τ : ℍ, integralTheta B (S • τ : ℍ) =
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ Module.finrank ℤ V * integralTheta B τ)
    (hTS : ∀ τ : ℍ, integralTheta B (T • (S • τ) : ℍ) =
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ Module.finrank ℤ V * integralShadowTheta B c τ) :
    ∀ τ, integralThetaQuotient B τ = 1 := by
  apply theta_eq_one_of_two_cusp_bounds (integralThetaQuotient B)
    (integralThetaQuotient_S B hS) (integralThetaQuotient_T_sq B)
    (mdifferentiable_integralThetaQuotient B hSym hP)
    (integralTheta_quotient_tendsto_one_atImInfty B hSym hP (Module.finrank ℤ V))
  obtain ⟨C, hC⟩ := integralForm_shadow_quotient_uniformly_bounded B hSym hP hbound hc
  apply isBoundedAtImInfty_iff.mpr
  refine ⟨C, 1 / 2, fun τ hτ => ?_⟩
  rw [integralThetaQuotient_TS B c hTS]
  exact hC τ hτ

theorem exists_unit_of_lattice_transformations
    (B : LinearMap.BilinForm ℤ V) (hSym : B.IsSymm) (hU : IsUnimodular B)
    (hP : PositiveDefinite B) (hbound : CharacteristicBound B)
    (hn : 0 < Module.finrank ℤ V)
    (hS : ∀ τ : ℍ, integralTheta B (S • τ : ℍ) =
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ Module.finrank ℤ V * integralTheta B τ)
    (hTS : ∀ c : V, IsCharacteristic B c → ∀ τ : ℍ,
      integralTheta B (T • (S • τ) : ℍ) =
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ Module.finrank ℤ V * integralShadowTheta B c τ) :
    ∃ v, B v v = 1 := by
  obtain ⟨c, hc⟩ := exists_characteristic B hSym hU
  have hq := integralThetaQuotient_eq_one_of_transformations B hSym hP hbound c hc hS (hTS c hc)
  apply exists_unit_of_integralTheta_eq_standard B hP (Module.finrank ℤ V) hn
    (summable_integralForm_gaussian B hSym hP (by norm_num : (0 : ℝ) < 1))
  intro y hy
  let τ : ℍ := ⟨Complex.I * (y : ℂ), by simpa using hy⟩
  exact (div_eq_one_iff_eq (standardTheta_ne_zero _ τ)).mp (hq τ)

/-- The remaining open analytic input. These are identities of the actual
theta sums for every finite free positive symmetric unimodular integer lattice.
This proposition has no assumed instance or axiom. -/
def LatticePoissonStatement : Prop :=
  ∀ (L : Type) [AddCommGroup L] [Module ℤ L] [Module.Free ℤ L] [Module.Finite ℤ L],
    ∀ B : LinearMap.BilinForm ℤ L, B.IsSymm → IsUnimodular B → PositiveDefinite B →
      (∀ τ : ℍ, integralTheta B (S • τ : ℍ) =
        ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ Module.finrank ℤ L * integralTheta B τ) ∧
      (∀ c : L, IsCharacteristic B c → ∀ τ : ℍ, integralTheta B (T • (S • τ) : ℍ) =
        ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ Module.finrank ℤ L * integralShadowTheta B c τ)

/-- Conditional reduction: the two arbitrary-lattice Poisson identities are
now sufficient to finish the original analytic unit-vector statement. -/
theorem elkiesUnitVector_of_latticePoisson (hPoisson : LatticePoissonStatement) :
    ElkiesUnitVectorStatement := by
  intro L _ _ _ _ B hSym hU hP hbound hn
  obtain ⟨hS, hTS⟩ := hPoisson L B hSym hU hP
  exact exists_unit_of_lattice_transformations B hSym hU hP hbound hn hS hTS

/-- This remains conditional until `LatticePoissonStatement` is proved. -/
theorem elkies_of_latticePoisson (hPoisson : LatticePoissonStatement) : ElkiesStatement :=
  elkies_of_unitVectorStatement (elkiesUnitVector_of_latticePoisson hPoisson)

end IndexTheory.Donaldson
