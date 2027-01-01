/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SimplyConnected
public import Smoothability.Kummer.SurfaceSmooth
public import Smoothability.Topology.UnorientedInvariants
public import Smoothability.Topology.Smoothable

/-! # The actual integral intersection pairing of the smooth Kummer carrier -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Kummer

/-- Smoothability retains the original resolved quotient topology. -/
theorem surface_smoothable : Smoothable (𝓡 4) Surface := smoothable_of_isManifold

/-- The actual surface admits a local-generator integral fundamental class.
Its sign is not fixed by this existence statement. -/
theorem exists_surface_fundamentalClass :
    ∃ u : integralSingularHomology 4 Surface, IsFundamentalClass4 u :=
  exists_fundamentalClass4 Surface

/-- Actual integral singular cohomology of the resolved carrier is finitely generated. -/
instance surface_integralH2_finite : Module.Finite ℤ (IntegralH2 Surface) :=
  integralH2_finite_of_closed_simplyConnected Surface

/-- Simple connectivity and integral duality give freeness, independently of a rational rank
calculation. This does not yet identify the rank as twenty-two. -/
instance surface_integralH2_free : Module.Free ℤ (IntegralH2 Surface) :=
  integralH2_free_of_closed_simplyConnected Surface

/-- The actual singular pairing is symmetric and perfect for an actual fundamental class. -/
theorem exists_surface_perfect_intersectionForm :
    ∃ u : integralSingularHomology 4 Surface, IsFundamentalClass4 u ∧
      (intersectionForm u).IsSymm ∧ (intersectionForm u).IsPerfPair :=
  exists_perfect_intersectionForm Surface

end Smoothability.Kummer
