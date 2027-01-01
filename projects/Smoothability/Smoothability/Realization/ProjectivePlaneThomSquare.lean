/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ThomSquareParity
public import Smoothability.Realization.ProjectivePlane
/-! # A nonzero original relative Sq2 class on the actual projective-plane tangent bundle. -/
public section
open Bundle CategoryTheory TauCeti DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability.Realization

theorem projectivePlane_tangent_thom_square_ne_zero :
    relativeSqTwoFour (thomPair Model4 (TangentSpace (𝓡 4) : ProjectivePlane → Type))
      (modTwoTangentThomClassFour (𝓡 4) ProjectivePlane (by simp)) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 ProjectivePlane
  intro h
  exact projectivePlane_intersectionForm_odd u hu
    (integralIntersection_even_of_thom_square_zero (𝓡 4) ProjectivePlane
      (by simp) u hu h)

theorem projectivePlane_diagonal_square_ne_zero :
    singularSqTwoFour (ProjectivePlane × ProjectivePlane)
      ((show Module.finrank ℝ Model4 = 4 by simp [Model4]) ▸
        modTwoDiagonalClass (𝓡 4) ProjectivePlane) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 ProjectivePlane
  intro h
  exact projectivePlane_intersectionForm_odd u hu
    ((integralIntersection_even_iff_diagonal_square_zero (𝓡 4) ProjectivePlane
      (by simp) u hu).mpr h)
end Smoothability.Realization
