/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularIntegerCup
public import Smoothability.Topology.HomologyScalarRestriction

/-! # Actual coefficient change on singular cohomology -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

local instance integerCohomologyCastSourceLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]

/-- Integer coefficient change on actual cohomology, retaining the target's original carrier. -/
@[expose] def singularCohomologyIntegerCast (n : ℕ) :
    singularModuleCohomology ℤ n X →+ singularModuleCohomology k n X :=
  ((homologyRestrictIntegerIso k
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) n).hom.hom.comp
      (HomologicalComplex.homologyMap (singularCochainIntegerCastMap k X) n).hom).toAddMonoidHom

/-- The image cocycle retains the original target cochain complex. -/
@[expose] def singularCocycleIntegerCast (n : ℕ)
    (φ : ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ)).cycles n) :
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).cycles n :=
  (cyclesRestrictIntegerIso k
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) n).hom
      (HomologicalComplex.cyclesMap (singularCochainIntegerCastMap k X) n φ)

/-- The cohomology coefficient map sends the original cocycle class to the class of its image. -/
theorem singularCohomologyIntegerCast_homologyπ (n : ℕ)
    (φ : ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ)).cycles n) :
    singularCohomologyIntegerCast k X n
      (((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ)).homologyπ n φ) =
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).homologyπ n (singularCocycleIntegerCast k X n φ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (singularCochainIntegerCastMap k X) n) φ
  simp only [ModuleCat.comp_apply] at h
  change (homologyRestrictIntegerIso k
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) n).hom
    (HomologicalComplex.homologyMap (singularCochainIntegerCastMap k X) n _) = _
  rw [h]
  exact homologyRestrictIntegerIso_homologyπ k _ n _

/-- The underlying cocycle is precisely the coefficient-changed cochain. -/
theorem singularCocycleIntegerCast_iCycles (n : ℕ)
    (φ : ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ)).cycles n) :
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).iCycles n (singularCocycleIntegerCast k X n φ) =
    singularCochainIntegerCast k X n
      (((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ)).iCycles n φ) := by
  exact (cyclesRestrictIntegerIso_iCycles k _ n
    (HomologicalComplex.cyclesMap (singularCochainIntegerCastMap k X) n φ)).trans
      (ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (singularCochainIntegerCastMap k X) n) φ)

/-- Integer coefficient change preserves the original cup cocycle. -/
theorem singularCocycleIntegerCast_cup (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ)).cycles p)
    (ψ : ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ)).cycles q) :
    singularCocycleIntegerCast k X n (singularModuleCocycleCup ℤ X p q n h φ ψ) =
      singularModuleCocycleCup k X p q n h
        (singularCocycleIntegerCast k X p φ) (singularCocycleIntegerCast k X q ψ) := by
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [singularCocycleIntegerCast_iCycles, singularModuleCocycleCup_iCycles,
    singularModuleCocycleCup_iCycles, singularCocycleIntegerCast_iCycles,
    singularCocycleIntegerCast_iCycles]
  exact singularCochainIntegerCast_cup k X p q n h _ _

/-- Coefficient change preserves the actual singular cup product on cohomology classes. -/
theorem singularCohomologyIntegerCast_cup (p q n : ℕ) (h : p + q = n)
    (a : singularModuleCohomology ℤ p X) (b : singularModuleCohomology ℤ q X) :
    singularCohomologyIntegerCast k X n (singularModuleCup ℤ p q n h a b) =
      singularModuleCup k p q n h (singularCohomologyIntegerCast k X p a)
        (singularCohomologyIntegerCast k X q b) := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)) p a
  obtain ⟨ψ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)) q b
  rw [singularModuleCup_homologyπ, singularCohomologyIntegerCast_homologyπ,
    singularCohomologyIntegerCast_homologyπ, singularCohomologyIntegerCast_homologyπ,
    singularModuleCup_homologyπ, singularCocycleIntegerCast_cup]

end Smoothability
