/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechNerveZeroCocycle
public import Smoothability.Topology.CechTotalFaithful
public import Smoothability.Topology.TotalDegreeTwoPrimitive

/-! # Extracting a continuous Čech primitive from an actual total primitive in degree two -/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace

universe u

namespace Smoothability
variable {X : TopCat.{u}} [LocallyPathConnectedSpace X] {ι : Type u} (U : ι → Opens X)
  {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]

/-- Under the actual degree-one vanishing hypothesis on the disjoint cover space, every total
primitive of a continuous Čech two-cochain gives an actual continuous Čech primitive. -/
theorem exists_cech_primitive_of_total_primitive
    (hH : IsZero (TopCat.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R A)
      (CechNerveSpace U 0) 1))
    (c : CechContinuousCochain (fun i => (U i : Set X)) A 2)
    (b : ((TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).total
      (ComplexShape.down ℕ)).X 1 ⟶ ModuleCat.of R A)
    (hb : ((TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).total
      (ComplexShape.down ℕ)).d 2 1 ≫ b = cechTotalCochain (R := R) U 2 c) :
    ∃ a : CechContinuousCochain (fun i => (U i : Set X)) A 1,
      cechContinuousDifferential (R := R) (fun i => (U i : Set X)) 1 a = c := by
  let B := TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)
  have h02 : B.ιTotal (ComplexShape.down ℕ) 0 2 2 rfl ≫
      (B.total (ComplexShape.down ℕ)).d 2 1 ≫ b = 0 :=
    (congrArg (fun φ => B.ιTotal (ComplexShape.down ℕ) 0 2 2 rfl ≫ φ) hb).trans
      (ι_cechTotalCochain_succ U 2 0 1 rfl c)
  have h11 : B.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl ≫
      (B.total (ComplexShape.down ℕ)).d 2 1 ≫ b = 0 :=
    (congrArg (fun φ => B.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl ≫ φ) hb).trans
      (ι_cechTotalCochain_succ U 2 1 0 rfl c)
  obtain ⟨a, ha, he⟩ := exists_vertical_cocycle_primitive B (ModuleCat.of R A) hH b h02 h11
  refine ⟨cechNerveZeroCocycleCoefficients U 1 a ha, ?_⟩
  apply cechNerveSingularZeroCochain_injective (R := R) U 2
  exact (cechNerveSingularZeroCochain_horizontal U 1 _).symm.trans
    ((congrArg (fun φ => (B.d 2 1).f 0 ≫ φ)
      (cechNerveSingularZeroCochain_recover U 1 a ha)).trans
        (he.trans ((congrArg (fun φ => B.ιTotal (ComplexShape.down ℕ) 2 0 2 rfl ≫ φ) hb).trans
          (ι_cechTotalCochain_zero U 2 c))))

end Smoothability
