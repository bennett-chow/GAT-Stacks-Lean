/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

Adapted from the source recorded in source-provenance.json for the isolated
Lean 4.36 integration. The original producer file is unchanged.
-/
module

public import IndexTheory.Donaldson.IntersectionForm
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import DifferentialGeometry.Topology.Homology.HurewiczOne

/-! # Integral first homology of a simply connected space -/

@[expose] public section

namespace IndexTheory.Donaldson
noncomputable section
open DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- An actual singular-homology vanishing theorem, from the upstream Hurewicz map. -/
theorem integralHomology_one_eq_zero (a : integralSingularHomology 1 X) : a = 0 := by
  let x : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨p, hp⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd a)
  have h : p = 1 := Subsingleton.elim _ _
  have hp' : Multiplicative.ofAdd a = 1 :=
    hp.symm.trans ((congrArg (hurewiczOne x) h).trans (map_one _))
  exact congrArg Multiplicative.toAdd hp'

end
end IndexTheory.Donaldson
