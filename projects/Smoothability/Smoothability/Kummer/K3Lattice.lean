/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SpinWuComparison
public import Smoothability.Kummer.WuClass

/-! # The full integral K3 lattice of the independently constructed Kummer surface. -/
public section
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
namespace Smoothability.Kummer

/-- The actual original integral Kummer lattice is two negative E8 blocks and three
hyperbolic planes, with no remaining geometric premise. -/
theorem surface_k3_lattice :
    Nonempty (TauCeti.IntegralLattice.Isometry
      (intersectionLattice negativeExceptionalFundamentalClass
        negativeExceptionalFundamentalClass_isFundamental)
      (TauCeti.IntegralLattice.e8HyperbolicLattice (-1) 2 3)) :=
  surface_k3_lattice_of_wu_zero surfaceWuTwo_eq_zero
end Smoothability.Kummer
