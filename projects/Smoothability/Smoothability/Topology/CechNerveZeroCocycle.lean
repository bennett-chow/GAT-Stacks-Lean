/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechNervePoint
public import Smoothability.Topology.CechNerveSingularZero
public import Smoothability.Topology.SingularZeroCocycle

/-! # Every actual singular zero-cocycle on a nerve comes from continuous Čech coefficients -/

public section
noncomputable section
open CategoryTheory TopologicalSpace

universe u

namespace Smoothability
variable {X : TopCat.{u}} [LocallyPathConnectedSpace X] {ι : Type u} (U : ι → Opens X)
  {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]

/-- Recover continuous intersection coefficients from the actual vertex values of a cocycle. -/
@[expose] def cechNerveZeroCocycleCoefficients (n : ℕ)
    (c : ((TopCat.toSSet.obj (CechNerveSpace U n)).chainComplex (ModuleCat.of R R)).X 0 ⟶
      ModuleCat.of R A)
    (hc : ((TopCat.toSSet.obj (CechNerveSpace U n)).chainComplex (ModuleCat.of R R)).d 1 0 ≫
      c = 0) : CechContinuousCochain (fun i => (U i : Set X)) A n := by
  intro a
  have := cechOverlap_locallyPathConnectedSpace U a
  refine ⟨fun x => singularZeroCochainValues (CechNerveSpace U n) c (cechOverlapToNerve U a x),
    IsLocallyConstant.continuous ?_⟩
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  refine ⟨pathComponent x, IsOpen.pathComponent x, Joined.refl x, ?_⟩
  intro y hy
  exact (singularZeroCochainValues_path (CechNerveSpace U n) c hc
    (hy.somePath.map (cechOverlapToNerve U a).hom.continuous)).symm

omit [IsTopologicalAddGroup A] [ContinuousConstSMul R A] in
/-- The recovered coefficients retain the value at every point of the original nerve. -/
theorem cechNerveZeroCocycleCoefficients_value (n : ℕ)
    (c : ((TopCat.toSSet.obj (CechNerveSpace U n)).chainComplex (ModuleCat.of R R)).X 0 ⟶
      ModuleCat.of R A)
    (hc : ((TopCat.toSSet.obj (CechNerveSpace U n)).chainComplex (ModuleCat.of R R)).d 1 0 ≫
      c = 0) (x : CechNerveSpace U n) :
    cechNerveCochainValue U n (cechNerveZeroCocycleCoefficients U n c hc) x =
      singularZeroCochainValues (CechNerveSpace U n) c x := by
  change singularZeroCochainValues (CechNerveSpace U n) c
    (cechOverlapToNerve U (fun i => (cechNerveComponent U n i x).1)
      ⟨cechNerveBase U n x, fun i => cechNerveBase_mem U n i x⟩) = _
  rw [cechOverlapToNerve_recover]

/-- Every actual singular zero-cocycle on the nerve is evaluation of continuous coefficients on
all original cover intersections. -/
theorem cechNerveSingularZeroCochain_recover (n : ℕ)
    (c : ((TopCat.toSSet.obj (CechNerveSpace U n)).chainComplex (ModuleCat.of R R)).X 0 ⟶
      ModuleCat.of R A)
    (hc : ((TopCat.toSSet.obj (CechNerveSpace U n)).chainComplex (ModuleCat.of R R)).d 1 0 ≫
      c = 0) :
    cechNerveSingularZeroCochain (R := R) U n
      (cechNerveZeroCocycleCoefficients U n c hc) = c := by
  change singularZeroCochain (CechNerveSpace U n)
    (cechNerveCochainValue U n (cechNerveZeroCocycleCoefficients U n c hc)) = c
  exact (congrArg (singularZeroCochain (R := R) (CechNerveSpace U n))
    (funext (cechNerveZeroCocycleCoefficients_value U n c hc))).trans
      (singularZeroCochain_values (CechNerveSpace U n) c)

end Smoothability
