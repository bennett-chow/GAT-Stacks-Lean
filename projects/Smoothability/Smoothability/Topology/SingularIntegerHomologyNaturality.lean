/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularIntegerHomology

/-! # Integer coefficient change commutes with actual homological pushforward -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

variable (k : Type) [CommRing k]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The original chain coefficient comparison is natural in continuous maps. -/
theorem singularChainIntegerCastMap_naturality (f : C(X, Y)) :
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) ≫
        singularChainIntegerCastMap k Y =
      singularChainIntegerCastMap k X ≫
        ((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex (.down ℕ)).map
          (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of k k)) :=
  (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (integerCoefficientMap k)) ≫
    (SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars (Int.castRingHom k))
      (ModuleCat.of k k)).inv).naturality (TopCat.toSSet.map (TopCat.ofHom f))

/-- Actual integer homology coefficient change preserves every original induced map. -/
theorem singularHomologyIntegerCast_naturality (f : C(X, Y)) (n : ℕ)
    (a : singularModuleHomology ℤ n X) :
    singularHomologyIntegerCast k Y n (singularModuleHomologyMap ℤ n f a) =
      singularModuleHomologyMap k n f (singularHomologyIntegerCast k X n a) := by
  let fℤ := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)
  let fₖ := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of k k)
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (singularChainIntegerCastMap_naturality k f)
  erw [HomologicalComplex.homologyMap_comp fℤ (singularChainIntegerCastMap k Y) n,
    HomologicalComplex.homologyMap_comp (singularChainIntegerCastMap k X)
      (((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex
        (.down ℕ)).map fₖ) n] at h
  have hn := homologyRestrictIntegerIso_naturality k _ n fₖ
  have he := congrArg (fun g => g ≫
    (homologyRestrictIntegerIso k
      ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex (ModuleCat.of k k)) n).hom) h
  erw [Category.assoc, Category.assoc, hn, ← Category.assoc] at he
  exact ConcreteCategory.congr_hom he a

end Smoothability
