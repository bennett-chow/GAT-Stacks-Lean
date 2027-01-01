/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCrossPairing

/-! # Field-valued slant products through the original Kronecker pairing and shuffle product -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology
open scoped TensorProduct
noncomputable section
namespace Smoothability
variable (K : Type) [CommRing K] {X Y X' Y' : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

/-- The original shuffle cross product is natural in both continuous maps. -/
theorem singularModuleHomologyCross_natural (f : C(X, X')) (g : C(Y, Y'))
    (p q n : ℕ) (h : p + q = n)
    (a : singularModuleHomology K p X) (b : singularModuleHomology K q Y) :
    singularModuleHomologyMap K n (f.prodMap g)
      (singularModuleHomologyCross K p q n h (a ⊗ₜ[K] b)) =
    singularModuleHomologyCross K p q n h
      (singularModuleHomologyMap K p f a ⊗ₜ[K] singularModuleHomologyMap K q g b) := by
  let R := ModuleCat.of K K
  let η := (singularHomologyFunctor.{0} (ModuleCat.{0} K) n).map (λ_ R).hom
  have hc := TopCat.singularHomologyCross_naturality (TopCat.ofHom f) (TopCat.ofHom g)
    R R p q n h
  have hp := ConcreteCategory.congr_hom hc (a ⊗ₜ[K] b)
  have he := congrArg (η.app (TopCat.of (X' × Y'))) hp
  have hu := ConcreteCategory.congr_hom
    (η.naturality (TopCat.ofHom f ⊗ₘ TopCat.ofHom g))
    (TopCat.singularHomologyCross (TopCat.of X) (TopCat.of Y) R R p q n h (a ⊗ₜ[K] b))
  exact (he.trans hu).symm

end Smoothability

namespace Smoothability
variable (K : Type) [Field K] {X Y X' Y' : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

/-- The slant product uses the original shuffle cross product and actual Kronecker equivalence. -/
@[expose] def singularModuleSlant (p q n : ℕ) (h : p + q = n)
    (u : singularModuleCohomology K n (X × Y)) (z : singularModuleHomology K q Y) :
    singularModuleCohomology K p X :=
  (singularModuleEvaluationEquiv p K).symm
    ((singularModuleEvaluation K n u).comp ((singularModuleHomologyCross K p q n h).comp
      ((TensorProduct.mk K (singularModuleHomology K p X)
        (singularModuleHomology K q Y)).flip z)))

/-- The defining slant identity is an equality of the actual singular evaluations. -/
theorem singularModuleSlant_evaluation (p q n : ℕ) (h : p + q = n)
    (u : singularModuleCohomology K n (X × Y)) (z : singularModuleHomology K q Y)
    (c : singularModuleHomology K p X) :
    singularModuleEvaluation K p (singularModuleSlant K p q n h u z) c =
      singularModuleEvaluation K n u (singularModuleHomologyCross K p q n h (c ⊗ₜ[K] z)) := by
  rw [← singularModuleEvaluationEquiv_apply]
  exact LinearMap.congr_fun ((singularModuleEvaluationEquiv p K).apply_symm_apply _) c

/-- Slant is additive in the cohomology class. -/
theorem singularModuleSlant_add_left (p q n : ℕ) (h : p + q = n)
    (u v : singularModuleCohomology K n (X × Y)) (z : singularModuleHomology K q Y) :
    singularModuleSlant K p q n h (u + v) z =
      singularModuleSlant K p q n h u z + singularModuleSlant K p q n h v z := by
  apply (singularModuleEvaluationEquiv p K).injective
  ext c
  simp only [singularModuleEvaluationEquiv_apply, map_add, LinearMap.add_apply,
    singularModuleSlant_evaluation]

/-- Slant is linear in the cohomology coefficient. -/
theorem singularModuleSlant_smul_left (p q n : ℕ) (h : p + q = n)
    (r : K) (u : singularModuleCohomology K n (X × Y)) (z : singularModuleHomology K q Y) :
    singularModuleSlant K p q n h (r • u) z = r • singularModuleSlant K p q n h u z := by
  apply (singularModuleEvaluationEquiv p K).injective
  ext c
  simp only [singularModuleEvaluationEquiv_apply, map_smul, LinearMap.smul_apply,
    singularModuleSlant_evaluation]

/-- Slant is additive in the homology class. -/
theorem singularModuleSlant_add_right (p q n : ℕ) (h : p + q = n)
    (u : singularModuleCohomology K n (X × Y)) (z w : singularModuleHomology K q Y) :
    singularModuleSlant K p q n h u (z + w) =
      singularModuleSlant K p q n h u z + singularModuleSlant K p q n h u w := by
  apply (singularModuleEvaluationEquiv p K).injective
  ext c
  simp only [singularModuleEvaluationEquiv_apply, map_add, LinearMap.add_apply,
    singularModuleSlant_evaluation, TensorProduct.tmul_add]

/-- Slant is linear in the homology coefficient. -/
theorem singularModuleSlant_smul_right (p q n : ℕ) (h : p + q = n)
    (r : K) (u : singularModuleCohomology K n (X × Y)) (z : singularModuleHomology K q Y) :
    singularModuleSlant K p q n h u (r • z) = r • singularModuleSlant K p q n h u z := by
  apply (singularModuleEvaluationEquiv p K).injective
  ext c
  simp only [singularModuleEvaluationEquiv_apply, map_smul, LinearMap.smul_apply,
    singularModuleSlant_evaluation, TensorProduct.tmul_smul]

/-- The actual slant product as a bilinear map on the original cohomology and homology. -/
@[expose] def singularModuleSlantLinear (p q n : ℕ) (h : p + q = n) :
    singularModuleCohomology K n (X × Y) →ₗ[K]
      singularModuleHomology K q Y →ₗ[K] singularModuleCohomology K p X where
  toFun u :=
    { toFun := singularModuleSlant K p q n h u
      map_add' := singularModuleSlant_add_right K p q n h u
      map_smul' := fun r z ↦ singularModuleSlant_smul_right K p q n h r u z }
  map_add' u v := LinearMap.ext (singularModuleSlant_add_left K p q n h u v)
  map_smul' r u := LinearMap.ext (singularModuleSlant_smul_left K p q n h r u)

/-- The bundled bilinear map retains the original slant product. -/
theorem singularModuleSlantLinear_apply (p q n : ℕ) (h : p + q = n)
    (u : singularModuleCohomology K n (X × Y)) (z : singularModuleHomology K q Y) :
    singularModuleSlantLinear K p q n h u z = singularModuleSlant K p q n h u z := rfl

/-- Slant on an actual external product multiplies the first class by the second evaluation. -/
theorem singularModuleSlant_cross (p q n : ℕ) (h : p + q = n)
    (a : singularModuleCohomology K p X) (b : singularModuleCohomology K q Y)
    (z : singularModuleHomology K q Y) :
    singularModuleSlant K p q n h (singularModuleCross K p q n h a b) z =
      singularModuleEvaluation K q b z • a := by
  apply (singularModuleEvaluationEquiv p K).injective
  ext c
  simp only [singularModuleEvaluationEquiv_apply, singularModuleSlant_evaluation,
    singularModuleEvaluation_cross, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_comm _ _

/-- A cross product in a different bidegree has zero slant in the displayed degree. -/
theorem singularModuleSlant_cross_of_ne (p q i j n : ℕ)
    (h : p + q = n) (hij : i + j = n) (hne : p ≠ i)
    (a : singularModuleCohomology K i X) (b : singularModuleCohomology K j Y)
    (z : singularModuleHomology K q Y) :
    singularModuleSlant K p q n h (singularModuleCross K i j n hij a b) z = 0 := by
  apply (singularModuleEvaluationEquiv p K).injective
  ext c
  simp only [singularModuleEvaluationEquiv_apply, singularModuleSlant_evaluation,
    map_zero, LinearMap.zero_apply]
  exact singularModuleEvaluation_cross_of_ne K i j p q n hij h
    hne a b c z

/-- Naturality uses the original product pullback and actual pushforward of the slant cycle. -/
theorem singularModuleSlant_natural (f : C(X, X')) (g : C(Y, Y'))
    (p q n : ℕ) (h : p + q = n)
    (u : singularModuleCohomology K n (X' × Y')) (z : singularModuleHomology K q Y) :
    singularModuleSlant K p q n h (singularModuleCohomologyMap K n (f.prodMap g) u) z =
      singularModuleCohomologyMap K p f
        (singularModuleSlant K p q n h u (singularModuleHomologyMap K q g z)) := by
  apply (singularModuleEvaluationEquiv p K).injective
  ext c
  simp only [singularModuleEvaluationEquiv_apply, singularModuleSlant_evaluation,
    singularModuleEvaluation_natural, singularModuleHomologyCross_natural]

end Smoothability
