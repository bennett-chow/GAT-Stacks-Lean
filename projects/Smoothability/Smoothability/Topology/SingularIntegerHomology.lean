/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularIntegerCohomology
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing

/-! # Integer coefficient change on the original singular chains and homology -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial

namespace Smoothability

variable (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]

/-- The actual singular chains over the new coefficient ring, restricted to integer scalars. -/
@[expose] def singularChainsOverIntegers : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex (.down ℕ)).obj
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k))

/-- The coefficient map sends each integer to that same integer in the new ring. -/
@[expose] def integerCoefficientMap : ModuleCat.of ℤ ℤ ⟶
    (ModuleCat.restrictScalars (Int.castRingHom k)).obj (ModuleCat.of k k) :=
  ModuleCat.ofHom (X := ModuleCat.of ℤ ℤ)
    (Y := (ModuleCat.restrictScalars (Int.castRingHom k)).obj (ModuleCat.of k k))
    (intLinearMapOfAdd (mA := ModuleCat.isModule (ModuleCat.of ℤ ℤ))
      (mB := ModuleCat.isModule
        ((ModuleCat.restrictScalars (Int.castRingHom k)).obj (ModuleCat.of k k)))
      (Int.castRingHom k).toAddMonoidHom)

/-- Coefficient change on the original singular complex, through its coproduct comparison. -/
@[expose] def singularChainIntegerCastMap :
    (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ) ⟶
      singularChainsOverIntegers k X :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (integerCoefficientMap k)).app
    (TopCat.toSSet.obj (TopCat.of X)) ≫
      ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars (Int.castRingHom k))
        (ModuleCat.of k k)).inv.app (TopCat.toSSet.obj (TopCat.of X)))

/-- The coefficient map retains each actual simplex and changes only its scalar coefficient. -/
theorem singularChainIntegerCastMap_simplex (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (a : ℤ) :
    (singularChainIntegerCastMap k X).f n
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ a) =
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of k k) σ
      ((Int.castRingHom k) a) := by
  have h := congrArg (fun f => f ≫
    ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars (Int.castRingHom k))
      (ModuleCat.of k k)).inv.app (TopCat.toSSet.obj (TopCat.of X))).f n)
    (TauCeti.SSet.ιChainComplex_chainComplexFunctor_map_app_f (integerCoefficientMap k) σ)
  simp only [Category.assoc,
    SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f] at h
  exact ConcreteCategory.congr_hom h a

/-- Integer coefficient change on actual singular homology. -/
@[expose] def singularHomologyIntegerCast (n : ℕ) :
    singularModuleHomology ℤ n X →+ singularModuleHomology k n X :=
  ((homologyRestrictIntegerIso k
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)) n).hom.hom.comp
      (HomologicalComplex.homologyMap (singularChainIntegerCastMap k X) n).hom).toAddMonoidHom

/-- The target cycle of the coefficient change is a cycle of the original target complex. -/
@[expose] def singularCycleIntegerCast (n : ℕ)
    (c : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).cycles n) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).cycles n :=
  (cyclesRestrictIntegerIso k
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)) n).hom
      (HomologicalComplex.cyclesMap (singularChainIntegerCastMap k X) n c)

/-- The homology coefficient map carries the class of a cycle to its original image cycle. -/
theorem singularHomologyIntegerCast_homologyπ (n : ℕ)
    (c : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).cycles n) :
    singularHomologyIntegerCast k X n
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ n c) =
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).homologyπ n
      (singularCycleIntegerCast k X n c) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (singularChainIntegerCastMap k X) n) c
  simp only [ModuleCat.comp_apply] at h
  change (homologyRestrictIntegerIso k
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)) n).hom
    (HomologicalComplex.homologyMap (singularChainIntegerCastMap k X) n _) = _
  rw [h]
  exact homologyRestrictIntegerIso_homologyπ k _ n _

/-- The cycle comparison retains the coefficient-changed original chain. -/
theorem singularCycleIntegerCast_iCycles (n : ℕ)
    (c : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).cycles n) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).iCycles n
      (singularCycleIntegerCast k X n c) =
    (singularChainIntegerCastMap k X).f n
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).iCycles n c) :=
  (cyclesRestrictIntegerIso_iCycles k _ n
    (HomologicalComplex.cyclesMap (singularChainIntegerCastMap k X) n c)).trans
      (ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (singularChainIntegerCastMap k X) n) c)

end Smoothability
