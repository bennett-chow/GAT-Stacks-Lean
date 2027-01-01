/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Actual scheme-point output contracts, frozen before the substantive proof. -/
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The literal point map of a scheme morphism compatible with the complex base. -/
def complexPointMap {X Y : Scheme} (fX : X ⟶ S) (fY : Y ⟶ S)
    (p : X ⟶ Y) (hp : p ≫ fY = fX) :
    {a : S ⟶ X // a ≫ fX = 𝟙 S} → {a : S ⟶ Y // a ≫ fY = 𝟙 S} :=
  fun a => ⟨a.1 ≫ p, by rw [Category.assoc, hp]; exact a.2⟩

/-- Output specification for the literal over-base map and canonical identity/composition laws. -/
def ComplexPointFunctorContract : Prop :=
  (∀ (X Y : Scheme) (fX : X ⟶ S) (fY : Y ⟶ S)
      (p : X ⟶ Y) (hp : p ≫ fY = fX) (a : {a : S ⟶ X // a ≫ fX = 𝟙 S}),
      (complexPointMap fX fY p hp a).1 = a.1 ≫ p ∧
        (complexPointMap fX fY p hp a).1 ≫ fY = 𝟙 S) ∧
    (∀ (X : Scheme) (fX : X ⟶ S) (a : {a : S ⟶ X // a ≫ fX = 𝟙 S}),
      complexPointMap fX fX (𝟙 X) (Category.id_comp fX) a = a) ∧
    ∀ (X Y Z : Scheme) (fX : X ⟶ S) (fY : Y ⟶ S) (fZ : Z ⟶ S)
      (p : X ⟶ Y) (q : Y ⟶ Z) (hp : p ≫ fY = fX) (hq : q ≫ fZ = fY)
      (a : {a : S ⟶ X // a ≫ fX = 𝟙 S}),
      complexPointMap fX fZ (p ≫ q) (by rw [Category.assoc, hq, hp]) a =
        complexPointMap fY fZ q hq (complexPointMap fX fY p hp a)

/-- Both actual canonical closed-point evaluations commute with the given scheme morphism. -/
def ComplexPointEvaluationContract : Prop :=
  ∀ (X Y : Scheme) (fX : X ⟶ S) (fY : Y ⟶ S)
    [LocallyOfFiniteType fX] [LocallyOfFiniteType fY]
    (p : X ⟶ Y) (hp : p ≫ fY = fX) (a : {a : S ⟶ X // a ≫ fX = 𝟙 S}),
    ((pointEquivClosedPoint fY) (complexPointMap fX fY p hp a)).1 =
      p (((pointEquivClosedPoint fX) a).1)

/-- The inverse canonical evaluations are also compatible, with image closedness produced. -/
def ComplexPointInverseEvaluationContract : Prop :=
  ∀ (X Y : Scheme) (fX : X ⟶ S) (fY : Y ⟶ S)
    [LocallyOfFiniteType fX] [LocallyOfFiniteType fY]
    (p : X ⟶ Y) (hp : p ≫ fY = fX) (x : closedPoints X),
    ∃ hpx : IsClosed ({p x.1} : Set Y),
      complexPointMap fX fY p hp ((pointEquivClosedPoint fX).symm x) =
        (pointEquivClosedPoint fY).symm ⟨p x.1, hpx⟩

/-- Actual inverse images on the original underlying scheme sets. -/
def ComplexPointPreimageContract : Prop :=
  ∀ (X Y : Scheme) (fX : X ⟶ S) (fY : Y ⟶ S)
    [LocallyOfFiniteType fX] [LocallyOfFiniteType fY]
    (p : X ⟶ Y) (hp : p ≫ fY = fX) (V : Set Y),
    complexPointMap fX fY p hp ⁻¹'
        {a | ((pointEquivClosedPoint fY) a).1 ∈ V} =
      {a | ((pointEquivClosedPoint fX) a).1 ∈ p ⁻¹' V}

end AlgebraicGeometry
end
