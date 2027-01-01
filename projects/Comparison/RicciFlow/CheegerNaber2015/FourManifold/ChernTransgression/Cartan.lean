/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernTransgression.ExteriorCalculus

/-! Relative Euler transgression for an arbitrary smooth orthogonal connection
written in an adapted four-frame. The first vector is the distinguished unit section.
The proof uses the actual exterior derivative and curvature structure equations. -/
noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

local notation "F" => DifferentialForm I M
local infixl:70 " ⋏ " => DifferentialForm.wedge
local notation "d" => DifferentialForm.exteriorDerivative

private theorem swap111 (a : F 1) (b : F 1) (c : F 1) :
    a ⋏ (b ⋏ c) = -(b ⋏ (a ⋏ c)) := by
  rw [← assoc111, comm11 a b, negWedge, assoc111]

private theorem swap112 (a : F 1) (b : F 1) (c : F 2) :
    a ⋏ (b ⋏ c) = -(b ⋏ (a ⋏ c)) := by
  rw [← assoc112, comm11 a b, negWedge, assoc112]

private theorem swap121 (a : F 1) (b : F 2) (c : F 1) :
    a ⋏ (b ⋏ c) = (b ⋏ (a ⋏ c)) := by
  rw [← assoc121, comm12 a b, assoc211]

private theorem repeated111 (a : F 1) (c : F 1) : a ⋏ (a ⋏ c) = 0 := by
  rw [← assoc111, equalOneForms, zeroWedge]

private theorem repeated112 (a : F 1) (c : F 2) : a ⋏ (a ⋏ c) = 0 := by
  rw [← assoc112, equalOneForms, zeroWedge]


variable [BoundarylessManifold I M]

/-- The six independent scalar entries of a skew connection matrix in an adapted
orthonormal frame. The normal column is (a,b,c), and the tangential entries are
x=ω₂₃, y=ω₃₁ and z=ω₁₂. -/
structure AdaptedConnectionForms (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  a : DifferentialForm I M 1
  b : DifferentialForm I M 1
  c : DifferentialForm I M 1
  x : DifferentialForm I M 1
  y : DifferentialForm I M 1
  z : DifferentialForm I M 1

/-- The 01 curvature entry, with its cyclic versions obtained by rotating the
three tangential indices. The sign uses ω₀₁ = −a. -/
def mixed (a b c y z : F 1) : F 2 := -(d a) + b ⋏ z - c ⋏ y

/-- The 23 curvature entry, with the second fundamental and the tangential
connection terms of the Cartan structure equation. -/
def tangential (b c x y z : F 1) : F 2 := d x - b ⋏ c + z ⋏ y

/-- The normalized Pfaffian of the curvature matrix dω+ω∧ω of these connection forms. -/
def AdaptedConnectionForms.euler (A : AdaptedConnectionForms I M) : F 4 :=
  ((2 * Real.pi) ^ 2)⁻¹ •
    (mixed A.a A.b A.c A.y A.z ⋏ tangential A.b A.c A.x A.y A.z +
     mixed A.b A.c A.a A.z A.x ⋏ tangential A.c A.a A.y A.z A.x +
     mixed A.c A.a A.b A.x A.y ⋏ tangential A.a A.b A.z A.x A.y)

/-- The boundary form with the convention that the unit outward normal of a round
Euclidean ball has positive principal curvatures. -/
def AdaptedConnectionForms.boundary (A : AdaptedConnectionForms I M) : F 3 :=
  ((2 * Real.pi) ^ 2)⁻¹ •
    (A.a ⋏ tangential A.b A.c A.x A.y A.z +
     A.b ⋏ tangential A.c A.a A.y A.z A.x +
     A.c ⋏ tangential A.a A.b A.z A.x A.y +
     (A.a ⋏ A.b) ⋏ A.c + (A.a ⋏ A.b) ⋏ A.c)

/-- Chern's relative transgression on a smooth four-frame with a distinguished
unit section. Both sides are actual differential four-forms. -/
theorem AdaptedConnectionForms.exteriorDerivative_boundary (A : AdaptedConnectionForms I M) :
    d A.boundary = -A.euler := by
  rcases A with ⟨a,b,c,x,y,z⟩
  unfold AdaptedConnectionForms.euler AdaptedConnectionForms.boundary mixed tangential
  dsimp only
  rw [exteriorDerivative_smul, ← smul_neg]
  congr 1
  simp only [sub_eq_add_neg, exteriorDerivative_add, derivativeNeg, derivative12, derivative11,
    exteriorDerivative_sq, add_wedge, wedge_add, negWedge, wedgeNeg, wedgeZero, assoc111, assoc112]
  simp only [comm12 _ (d a), comm12 _ (d b), comm12 _ (d c), comm12 _ (d x), comm12 _ (d y),
    comm12 _ (d z), swap121 _ (d a), swap121 _ (d b), swap121 _ (d c), swap121 _ (d x),
    swap121 _ (d y), swap121 _ (d z), comm11 b a, comm11 c a, comm11 c b, comm11 x b, comm11 x c,
    comm11 y b, comm11 y c, comm11 y x, comm11 z c, comm11 z y, swap111 x a, swap111 y a,
    swap111 y b, swap111 y x, swap111 z a, swap111 z b, swap111 z x, swap111 z y, swap112 b a,
    swap112 c a, swap112 c b, equalOneForms, repeated111, repeated112, wedgeNeg, wedgeZero,
    neg_neg]
  abel

end DifferentialGeometry.FourManifold.Chern
