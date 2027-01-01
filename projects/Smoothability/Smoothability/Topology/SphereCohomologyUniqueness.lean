/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomology
public import Smoothability.Topology.TrivialThomUniqueness
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Topology.Sphere.Suspension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Uniqueness of a nonzero original degree-two sphere class modulo two

The original Euclidean two-sphere has one-dimensional ordinary singular
cohomology over every field. This follows from its original reduced homology
and the singular Kronecker equivalence. Over the two-element field, a class
is therefore determined by whether it vanishes.
-/

public section
noncomputable section

open CategoryTheory TauCeti

namespace Smoothability

/-- The original two-sphere has one-dimensional ordinary singular cohomology
in degree two over any field. -/
theorem singularModuleCohomologyTwo_sphere_finrank (K : Type) [Field K] :
    Module.finrank K (singularModuleCohomology K 2 Sphere2) = 1 := by
  let e : singularModuleHomology K 2 Sphere2 ≅ ModuleCat.of K K :=
    ((reducedSingularHomologySuccIso (ModuleCat.of K K) 1).app
      (TopCat.of Sphere2)).symm ≪≫
        reducedSingularHomologySphereIso (ModuleCat.of K K)
          (EuclideanSpace.basisFun (Fin 3) ℝ)
  rw [singularModuleCohomology_finrank]
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self K)

/-- Any two nonzero original degree-two mod-two classes on the two-sphere agree. -/
theorem singularCohomologyTwo_sphere_eq_of_ne_zero
    (a b : singularModuleCohomology (ZMod 2) 2 Sphere2)
    (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  exact eq_of_span_singleton_eq_top_modTwo
    ((finrank_eq_one_iff_of_nonzero a ha).mp
      (singularModuleCohomologyTwo_sphere_finrank (ZMod 2)))
    ((finrank_eq_one_iff_of_nonzero b hb).mp
      (singularModuleCohomologyTwo_sphere_finrank (ZMod 2)))

/-- Original degree-two mod-two classes on the two-sphere agree exactly when
they have the same vanishing criterion. -/
theorem singularCohomologyTwo_sphere_eq_iff_eq_zero_iff
    (a b : singularModuleCohomology (ZMod 2) 2 Sphere2) :
    a = b ↔ (a = 0 ↔ b = 0) := by
  constructor
  · rintro rfl
    exact Iff.rfl
  · intro h
    by_cases ha : a = 0
    · exact ha.trans (h.mp ha).symm
    · exact singularCohomologyTwo_sphere_eq_of_ne_zero a b ha
        (fun hb => ha (h.mpr hb))

end Smoothability
