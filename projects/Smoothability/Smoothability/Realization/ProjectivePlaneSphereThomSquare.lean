/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SphereThomSquareDetection
public import Smoothability.Realization.ProjectivePlaneThomSquare

/-! # An actual rank-four sphere pullback of the projective-plane tangent bundle -/

public section
noncomputable section
open Bundle CategoryTheory TauCeti DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Bundle Manifold

namespace Smoothability.Realization
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The actual projective-plane tangent bundle has an actual rank-four sphere
restriction with nonzero original Thom square. This is not the tangent bundle of S². -/
theorem exists_sphere_projectivePlane_pullback_tangent_thom_square_ne_zero :
    ∃ f : C(SphereTwo, ProjectivePlane),
      relativeSqTwoFour
        (thomPair Model4 ((⇑f) *ᵖ (TangentSpace (𝓡 4) : ProjectivePlane → Type)))
        (Eq.rec (motive := fun n _ =>
          ↥((thomPair Model4
            ((⇑f) *ᵖ (TangentSpace (𝓡 4) : ProjectivePlane → Type))).singularCohomology
            R₂ (ZMod 2) R₂ n))
          (modTwoThomClass Model4
            ((⇑f) *ᵖ (TangentSpace (𝓡 4) : ProjectivePlane → Type)))
          (show Module.finrank ℝ Model4 = 4 by simp [Model4])) ≠ 0 := by
  exact exists_sphere_pullback_thom_square_ne_zero
    Model4 (TangentSpace (𝓡 4) : ProjectivePlane → Type) (by simp [Model4])
    projectivePlane_tangent_thom_square_ne_zero

end Smoothability.Realization
