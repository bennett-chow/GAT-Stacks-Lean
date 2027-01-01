/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoThomSquare
public import Smoothability.Topology.ModTwoDiagonalSquare
/-! # The original tangent Thom square controls the actual Wu class and integral parity. -/
public section
open Bundle CategoryTheory TauCeti DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

theorem cohomologicalWuTwo_eq_zero_of_thom_square_zero (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (h : relativeSqTwoFour (thomPair E (TangentSpace I : X → Type))
      (hE ▸ modTwoThomClass E (TangentSpace I : X → Type)) = 0) :
    cohomologicalWuTwo u hu = 0 :=
  cohomologicalWuTwo_eq_zero_of_diagonal_square_zero I X hE u hu
    (singularSqTwoFour_modTwoDiagonalClass_eq_zero_of_thom_square_zero I X hE h)

theorem integralIntersection_even_of_thom_square_zero (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (h : relativeSqTwoFour (thomPair E (TangentSpace I : X → Type))
      (hE ▸ modTwoThomClass E (TangentSpace I : X → Type)) = 0) :
    ∀ a : IntegralH2 X, Even (intersectionForm u a a) :=
  (integralIntersection_even_iff_cohomologicalWuTwo_zero u hu).mpr
    (cohomologicalWuTwo_eq_zero_of_thom_square_zero I X hE u hu h)

theorem integralIntersection_even_iff_diagonal_square_zero (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    (∀ a : IntegralH2 X, Even (intersectionForm u a a)) ↔
      singularSqTwoFour (X × X) (hE ▸ modTwoDiagonalClass I X) = 0 := by
  rw [integralIntersection_even_iff_cohomologicalWuTwo_zero u hu,
    cohomologicalWuTwo_eq_zero_iff_diagonal_square_zero I X hE u hu]
end Smoothability
