/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

Adapted from the producer source recorded in source-provenance.json for the
isolated Lean 4.36 integration. The original producer file is unchanged.
-/
module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.PathCones
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Cochains

/-! # The actual degree-one cohomology contraction -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- The same path cone gives an actual primitive for every original
integral 1-cocycle. -/
theorem integralSingularCocycle_one_primitive (a : X) (φ : integralSingularCochain 1 X)
    (hφ : integralSingularCoboundary X 1 2 φ = 0) :
    integralSingularCoboundary X 0 1 (φ.comp (integralSingularConeZero a)) = φ := by
  apply LinearMap.ext
  intro c
  have h := LinearMap.congr_fun (integralSingularConeOne_equation a) c
  change (integralSingularChains X).d 2 1 (integralSingularConeOne a c) =
    c - integralSingularConeZero a ((integralSingularChains X).d 1 0 c) at h
  have hz := LinearMap.congr_fun hφ (integralSingularConeOne a c)
  change φ ((integralSingularChains X).d 2 1 (integralSingularConeOne a c)) = 0 at hz
  rw [h, map_sub, sub_eq_zero] at hz
  exact hz.symm

/-- First integral singular cohomology vanishes on every simply connected
space. This supplies the exact H¹-vanishing needed in the source's duality
step directly at the cochain level. -/
theorem integralSingularCohomology_one_subsingleton :
    Subsingleton (integralSingularCohomology 1 X) := by
  apply (integralSingularCohomology_one_vanishing_iff X).mpr
  intro φ hφ
  let a : X := Classical.choice (inferInstance : Nonempty X)
  exact ⟨φ.comp (integralSingularConeZero a), integralSingularCocycle_one_primitive a φ hφ⟩

end DifferentialGeometry.Topology
