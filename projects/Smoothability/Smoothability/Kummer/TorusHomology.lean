/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusCarrier
public import TauCeti.AlgebraicTopology.Singular.Torus.Basic
public import TauCeti.Geometry.Sphere.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Homology of the original four-dimensional period torus -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability.Kummer

/-- The original period circle identified with the standard singular-homology circle. -/
@[expose] def periodCircleSphereHomeomorph : PeriodCircle ≃ₜ TopCat.sphere.{0} 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.trans Homeomorph.ulift.symm)

/-- Regrouping the four original coordinates, with no change to the torus topology. -/
@[expose] def torusPeriodProductHomeomorph : Torus ≃ₜ (Fin 2 × Fin 2 → PeriodCircle) :=
  (Homeomorph.finTwoArrow (X := PeriodCircle × PeriodCircle)).symm.trans
    ((Homeomorph.piCongrRight fun _ : Fin 2 =>
      (Homeomorph.finTwoArrow (X := PeriodCircle)).symm).trans
        (Homeomorph.piCurry (X := Fin 2) (Y := Fin 2) (Z := PeriodCircle)).symm)

/-- The original torus is the actual product of four standard circles. -/
@[expose] def torusSphereProductHomeomorph : Torus ≃ₜ (Fin 2 × Fin 2 → TopCat.sphere.{0} 1) :=
  torusPeriodProductHomeomorph.trans
    (Homeomorph.piCongrRight fun _ => periodCircleSphereHomeomorph)

variable (k : Type) [CommRing k]

/-- The homology comparison is induced by the displayed homeomorphism itself. -/
@[expose] def torusHomologyProductEquiv (n : ℕ) :
    (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of Torus)) ≃ₗ[k]
      (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (Fin 2 × Fin 2 → TopCat.sphere.{0} 1))) :=
  (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).mapIso
    (TopCat.isoOfHomeo torusSphereProductHomeomorph)).toLinearEquiv

instance torus_homology_free (n : ℕ) :
    Module.Free k (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of Torus)) :=
  Module.Free.of_equiv (torusHomologyProductEquiv k n).symm

variable [Nontrivial k]

instance torus_homology_finite (n : ℕ) :
    Module.Finite k (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of Torus)) :=
  Module.Finite.equiv (torusHomologyProductEquiv k n).symm

/-- The binomial rank formula applies to the original period quotient carrier. -/
theorem torus_homology_finrank (n : ℕ) :
    Module.finrank k (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of Torus)) = Nat.choose 4 n := by
  rw [(torusHomologyProductEquiv k n).finrank_eq, ModuleCat.finrank_singularHomology_torus]
  simp only [Nat.card_prod, Nat.card_fin, ModuleCat.coe_of, Module.finrank_self, mul_one]

/-- Its actual second homology has rank six over every nontrivial commutative coefficient ring. -/
theorem torus_homologyTwo_finrank :
    Module.finrank k (((singularHomologyFunctor.{0} (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
      (TopCat.of Torus)) = 6 := by
  rw [torus_homology_finrank]
  decide

end Smoothability.Kummer
