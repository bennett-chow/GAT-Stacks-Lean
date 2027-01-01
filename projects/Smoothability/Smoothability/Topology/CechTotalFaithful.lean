/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechSingularComparison
public import Smoothability.Topology.CechOverlapNerve

/-! # The total-cochain comparison retains every original coefficient

Degreewise injectivity is a statement about cochains, not a claim that the resulting cohomology
comparison is injective for an arbitrary cover.
-/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace
open scoped Simplicial

universe u

namespace Smoothability
variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
  {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]

/-- No original continuous coefficient value is lost in the singular-degree-zero row. -/
theorem cechNerveSingularZeroCochain_injective (n : ℕ) :
    Function.Injective (cechNerveSingularZeroCochain (R := R) (A := A) U n) := by
  intro c d h
  funext a
  apply ContinuousMap.ext
  intro x
  let v := TopCat.toSSetObj₀Equiv.symm (cechOverlapToNerve U a x)
  have he := congrArg (fun φ => (TopCat.toSSet.obj (CechNerveSpace U n)).ιChainComplex
    (R := ModuleCat.of R R) v ≫ φ) h
  rw [ι_cechNerveSingularZeroCochain, ι_cechNerveSingularZeroCochain] at he
  have hv := congrArg (fun φ : ModuleCat.of R R ⟶ ModuleCat.of R A => φ.hom 1) he
  change (1 : R) • cechNerveCochainValue U n c (TopCat.toSSetObj₀Equiv v) =
    (1 : R) • cechNerveCochainValue U n d (TopCat.toSSetObj₀Equiv v) at hv
  calc
    c a x = cechNerveCochainValue U n c (cechOverlapToNerve U a x) :=
      (cechNerveCochainValue_overlap U c a x).symm
    _ = cechNerveCochainValue U n d (cechOverlapToNerve U a x) := by
      simpa only [v, Equiv.apply_symm_apply, one_smul] using hv
    _ = d a x := cechNerveCochainValue_overlap U d a x

/-- The actual total-cochain comparison is degreewise injective. -/
theorem cechTotalCochainLinear_injective (n : ℕ) :
    Function.Injective (cechTotalCochainLinear (R := R) (A := A) U n) := by
  intro c d h
  apply cechNerveSingularZeroCochain_injective (R := R) U n
  have he := congrArg (fun φ =>
    (TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).ιTotal
      (ComplexShape.down ℕ) n 0 n (Nat.add_zero n) ≫ φ) h
  exact (ι_cechTotalCochain_zero U n c).symm.trans
    (he.trans (ι_cechTotalCochain_zero U n d))

/-- In degree zero the actual cohomology comparison is injective, for every open cover.
No corresponding claim in positive degree is made without further cover hypotheses. -/
theorem continuousCechToSingularCohomology_zero_injective [DiscreteTopology A]
    (hU : ⋃ i, (U i : Set X) = Set.univ) :
    Function.Injective (continuousCechToSingularCohomology (R := R) (A := A) U hU 0) := by
  have : Mono ((continuousCechToSingularTotal (R := R) (A := A) U).f 0) :=
    (ModuleCat.mono_iff_injective _).mpr (cechTotalCochainLinear_injective (R := R) U 0)
  have : Mono (HomologicalComplex.homologyMap
      (continuousCechToSingularTotal (R := R) (A := A) U) 0) :=
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 (fun i => by simp)
  have hi := (ModuleCat.mono_iff_injective
    (singularCechSingularCohomologyIso U (ModuleCat.of R R) (ModuleCat.of R A) hU 0).inv).mp
      inferInstance
  exact hi.comp ((ModuleCat.mono_iff_injective _).mp ‹Mono
    (HomologicalComplex.homologyMap (continuousCechToSingularTotal (R := R) (A := A) U) 0)›)

end Smoothability
