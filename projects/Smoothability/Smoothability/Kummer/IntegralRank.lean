/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.RationalRank
public import Smoothability.Kummer.Intersection
public import Smoothability.Topology.HomologyBaseChange
public import Smoothability.Topology.IntegralHomologyCoefficients
public import IndexTheory.Donaldson.CapDuality

/-! # Rank twenty-two of the actual integral Kummer intersection lattice -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- Cap duality and the coefficient-lift comparison identify the actual cohomology lattice
with ordinary integral singular homology of the same surface. -/
@[expose] def surfaceIntegralH2HomologyEquiv
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u) :
    IntegralH2 Surface ≃ₗ[ℤ] singularModuleHomology ℤ 2 Surface :=
  (capTwoEquiv u hu).trans (integralSingularHomologyModuleEquiv 2 Surface)

/-- The actual integral intersection lattice has rank twenty-two. No candidate Gram matrix,
finite-index generating set, or claimed integral basis is used in this rank computation. -/
theorem surface_integralH2_finrank_twentyTwo :
    Module.finrank ℤ (IntegralH2 Surface) = 22 := by
  obtain ⟨u, hu⟩ := exists_surface_fundamentalClass
  let e := surfaceIntegralH2HomologyEquiv u hu
  let : Module.Free ℤ (singularModuleHomology ℤ 2 Surface) := Module.Free.of_equiv e
  rw [e.finrank_eq, ← singularHomology_rational_finrank 2 Surface]
  exact surface_rationalHomologyTwo_finrank_twentyTwo

end Smoothability.Kummer
