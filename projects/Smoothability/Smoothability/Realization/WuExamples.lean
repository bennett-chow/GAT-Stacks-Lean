/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CohomologicalWuTwo
public import Smoothability.Realization.ProjectivePlane
public import Smoothability.Realization.SphereProduct
public import Smoothability.Realization.Sphere

/-! # Actual even and odd geometric examples of the cohomological Wu class -/

public section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Realization

/-- The actual complex projective plane has nonzero degree-two Wu class in either orientation. -/
theorem projectivePlane_cohomologicalWuTwo_ne_zero
    (u : integralSingularHomology 4 ProjectivePlane) (hu : IsFundamentalClass4 u) :
    cohomologicalWuTwo u hu ≠ 0 := by
  intro h
  exact projectivePlane_intersectionForm_odd u hu
    ((integralIntersection_even_iff_cohomologicalWuTwo_zero u hu).mpr h)

/-- The actual product of two spheres has zero degree-two Wu class. -/
theorem sphereProduct_cohomologicalWuTwo_eq_zero
    (u : integralSingularHomology 4 SphereProduct) (hu : IsFundamentalClass4 u) :
    cohomologicalWuTwo u hu = 0 :=
  (integralIntersection_even_iff_cohomologicalWuTwo_zero u hu).mp
    (sphereProduct_intersectionForm_even u hu)

/-- The actual four-sphere has zero degree-two Wu class. -/
theorem sphere4_cohomologicalWuTwo_eq_zero
    (u : integralSingularHomology 4 Sphere4) (hu : IsFundamentalClass4 u) :
    cohomologicalWuTwo u hu = 0 := by
  apply (integralIntersection_even_iff_cohomologicalWuTwo_zero u hu).mp
  intro a
  rw [sphere4_intersectionForm]
  exact ⟨0, rfl⟩

end Smoothability.Realization
