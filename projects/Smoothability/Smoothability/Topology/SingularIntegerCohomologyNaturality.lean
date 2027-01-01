/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularIntegerCohomology

/-! # Integer coefficient change retains the actual cohomological pullbacks -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

local instance integerCohomologyNaturalityLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (k : Type) [CommRing k]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Simplexwise coefficient change commutes with the original singular cochain pullback. -/
theorem singularCochainIntegerCast_naturality (f : C(X, Y)) (n : ℕ)
    (φ : singularModuleCochain ℤ Y n) :
    singularCochainIntegerCast k X n
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)).f n ≫ φ) =
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of k k)).f n ≫
      singularCochainIntegerCast k Y n φ := by
  apply (TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
    (TopCat.toSSet.obj (TopCat.of X)) n).injective
  funext σ
  simp only [singularCochainIntegerCast_values, TauCeti.cochainValuesEquiv_chainComplexMap]

/-- The actual cochain complexes form the expected coefficient-change square. -/
theorem singularCochainIntegerCastMap_naturality (f : C(X, Y)) :
    TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom f) ≫ singularCochainIntegerCastMap k X =
    singularCochainIntegerCastMap k Y ≫
      ((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex (.up ℕ)).map
        (TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) (TopCat.ofHom f)) := by
  ext n φ : 3
  change singularCochainIntegerCast k X n
      ((TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom f)).f n φ) =
    (TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom f)).f n (singularCochainIntegerCast k Y n φ)
  erw [TopCat.singularCochainComplexMap_f_apply, TopCat.singularCochainComplexMap_f_apply]
  exact singularCochainIntegerCast_naturality k f n φ

/-- Integer coefficient change commutes with pullback along every original continuous map. -/
theorem singularCohomologyIntegerCast_naturality (f : C(X, Y)) (n : ℕ)
    (a : singularModuleCohomology ℤ n Y) :
    singularCohomologyIntegerCast k X n (singularModuleCohomologyMap ℤ n f a) =
      singularModuleCohomologyMap k n f (singularCohomologyIntegerCast k Y n a) := by
  let fℤ := TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
    (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom f)
  let fₖ := TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom f)
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (singularCochainIntegerCastMap_naturality k f)
  erw [HomologicalComplex.homologyMap_comp fℤ (singularCochainIntegerCastMap k X) n,
    HomologicalComplex.homologyMap_comp (singularCochainIntegerCastMap k Y)
      (((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex
        (.up ℕ)).map fₖ) n] at h
  have hn := homologyRestrictIntegerIso_naturality k _ n fₖ
  have he := congrArg (fun g => g ≫
    (homologyRestrictIntegerIso k
      ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) n).hom) h
  erw [Category.assoc, Category.assoc, hn, ← Category.assoc] at he
  exact ConcreteCategory.congr_hom he a

end Smoothability
