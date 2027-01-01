/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps

/-! # Detecting relative orientation reversal from an absolute homology action -/

public section
noncomputable section

open Set DifferentialGeometry.Topology

namespace Smoothability

universe u
variable {X : Type u} [TopologicalSpace X]

/-- A map acting by minus the identity on absolute homology also acts by minus
the identity on any quotient relative group reached surjectively by that homology. -/
theorem relativeHomologyMap_eq_neg_of_absolute_surjective
    (n : ℕ) (A : Set X) (f : C(X, X)) (hf : MapsTo f A A)
    (hA : Function.Surjective (integralAbsoluteToRelative n A))
    (hneg : ∀ u, integralSingularHomologyMap n f u = -u)
    (a : integralRelativeHomology n A) : integralRelativeHomologyMap n f hf a = -a := by
  obtain ⟨u, rfl⟩ := hA a
  have h := LinearMap.congr_fun (integralAbsoluteToRelative_natural n f hf) u
  change integralAbsoluteToRelative n A (integralSingularHomologyMap n f u) = _ at h
  rw [hneg, map_neg] at h
  exact h.symm

end Smoothability
