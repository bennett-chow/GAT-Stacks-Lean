/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import IndexTheory.Donaldson.IntegralEvaluation

/-! # Actual degree-two cohomology maps detected by natural integral evaluation -/

public section

noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [SimplyConnectedSpace X] [SimplyConnectedSpace Y]

/-- For simply connected spaces an actual H₂ isomorphism induces an actual H²
isomorphism by natural integral universal coefficients. -/
theorem integralH2Map_bijective_of_homologyMap (f : C(X, Y))
    (hf : Function.Bijective (integralSingularHomologyMap 2 f)) :
    Function.Bijective (integralSingularCohomologyMap 2 f) := by
  let e := LinearEquiv.ofBijective (integralSingularHomologyMap 2 f) hf
  let D : (integralSingularHomology 2 Y →ₗ[ℤ] ℤ) ≃ₗ[ℤ]
      (integralSingularHomology 2 X →ₗ[ℤ] ℤ) :=
    LinearEquiv.arrowCongr e.symm (LinearEquiv.refl ℤ ℤ)
  let ex := integralEvaluationTwoEquiv (X := X)
  let ey := integralEvaluationTwoEquiv (X := Y)
  have he : (integralSingularCohomologyMap 2 f : _ → _) = ex.symm ∘ D ∘ ey := by
    funext a
    apply ex.injective
    simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
    ext c
    change capEvaluation 2 (integralSingularCohomologyMap 2 f a) c =
      capEvaluation 2 a (integralSingularHomologyMap 2 f c)
    exact capEvaluation_natural 2 f a c
  rw [he]
  exact ex.symm.bijective.comp (D.bijective.comp ey.bijective)

/-- The natural H² equivalence retains the original cohomology pullback as forward map. -/
@[expose] def integralH2EquivOfHomologyMap (f : C(X, Y))
    (hf : Function.Bijective (integralSingularHomologyMap 2 f)) :
    IntegralH2 Y ≃ₗ[ℤ] IntegralH2 X :=
  LinearEquiv.ofBijective _ (integralH2Map_bijective_of_homologyMap f hf)

@[simp]
theorem integralH2EquivOfHomologyMap_apply (f : C(X, Y))
    (hf : Function.Bijective (integralSingularHomologyMap 2 f)) (a : IntegralH2 Y) :
    integralH2EquivOfHomologyMap f hf a = integralSingularCohomologyMap 2 f a := rfl

end Smoothability
