/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalProjectiveLine
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective

/-! # Integral singular homology of the local Kummer resolution -/

public section
noncomputable section

open CategoryTheory DifferentialGeometry.Topology

namespace Smoothability.Kummer

/-- The actual second integral singular homology of the resolution is infinite cyclic. -/
@[expose] def resolutionHomologyTwoEquiv : integralSingularHomology 2 Resolution ≃ₗ[ℤ] ℤ :=
  (integralSingularHomologyHomotopyEquiv 2 resolutionProjectiveLineHomotopyEquiv).trans
    ((TauCeti.ComplexProjectiveSpace.singularHomologyIso (A := ModuleCat.{0} ℤ)
      integralSingularCoefficients (n := 1) (i := 1) (by omega)).toLinearEquiv.trans
        ULift.moduleEquiv)

/-- Its second homology has rank one, computed from the actual retraction and
the cellular-to-singular comparison for the projective line. -/
theorem resolution_homologyTwo_finrank :
    Module.finrank ℤ (integralSingularHomology 2 Resolution) = 1 := by
  rw [resolutionHomologyTwoEquiv.finrank_eq, Module.finrank_self]

theorem resolution_homology_subsingleton_of_odd {n : ℕ} (hn : Odd n) :
    Subsingleton (integralSingularHomology n Resolution) := by
  let : Subsingleton (integralSingularHomology n ProjectiveLine) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd
        (A := ModuleCat.{0} ℤ) integralSingularCoefficients (n := 1) hn)
  exact (integralSingularHomologyHomotopyEquiv n
    resolutionProjectiveLineHomotopyEquiv).injective.subsingleton

theorem resolution_homology_subsingleton_of_two_lt {n : ℕ} (hn : 2 < n) :
    Subsingleton (integralSingularHomology n Resolution) := by
  let : Subsingleton (integralSingularHomology n ProjectiveLine) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_lt
        (A := ModuleCat.{0} ℤ) integralSingularCoefficients (n := 1) hn)
  exact (integralSingularHomologyHomotopyEquiv n
    resolutionProjectiveLineHomotopyEquiv).injective.subsingleton

end Smoothability.Kummer
