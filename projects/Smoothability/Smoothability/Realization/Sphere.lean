/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.UnorientedInvariants
public import Smoothability.Topology.Smoothable
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # The actual smooth four-sphere and its zero intersection form -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Realization

/-- The standard four-sphere, as the unit sphere in Euclidean five-space. -/
abbrev Sphere4 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

instance : SimplyConnectedSpace Sphere4 :=
  TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 4) (by omega)

/-- The standard sphere atlas supplies an actual smoothing on its fixed topology. -/
theorem sphere4_smoothable : Smoothable (𝓡 4) Sphere4 := smoothable_of_isManifold

/-- The actual integral singular second homology of the four-sphere vanishes. -/
theorem sphere4_homologyTwo_subsingleton : Subsingleton (integralSingularHomology 2 Sphere4) := by
  apply ModuleCat.subsingleton_of_isZero
  exact (TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne
    (E := EuclideanSpace ℝ (Fin 5)) integralSingularCoefficients
    (n := 4) (k := 2) (by simp) (by omega)).of_iso
    ((TauCeti.reducedSingularHomologySuccIso integralSingularCoefficients 1).app
      (TopCat.of Sphere4)).symm

/-- The actual integral singular H² module of the four-sphere is zero. -/
instance sphere4_integralH2_subsingleton : Subsingleton (IntegralH2 Sphere4) := by
  let := sphere4_homologyTwo_subsingleton
  exact (integralEvaluationTwoEquiv (X := Sphere4)).injective.subsingleton

/-- In particular the second Betti number is zero. -/
theorem sphere4_integralH2_finrank : Module.finrank ℤ (IntegralH2 Sphere4) = 0 :=
  Module.finrank_zero_of_subsingleton

/-- Every orientation has the actual zero intersection pairing. -/
theorem sphere4_intersectionForm (u : integralSingularHomology 4 Sphere4) :
    intersectionForm u = 0 := Subsingleton.elim _ _

/-- The empty connected-sum witness is an actual closed smooth simply connected
four-manifold carrying a local-generator fundamental class and zero form. -/
theorem sphere4_fundamentalClass_and_zero_form :
    ∃ u : integralSingularHomology 4 Sphere4, IsFundamentalClass4 u ∧
      intersectionForm u = 0 := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 Sphere4
  exact ⟨u, hu, sphere4_intersectionForm u⟩

/-- The orientation-free absolute signature of the four-sphere is zero. -/
theorem sphere4_absoluteIntersectionSignature : absoluteIntersectionSignature Sphere4 = 0 := by
  let u := chosenFundamentalClass4 Sphere4
  have hu := chosenFundamentalClass4_isFundamental Sphere4
  have h := integralH2_finrank_eq_inertia_sum u hu
  rw [sphere4_integralH2_finrank] at h
  have hp : (intersectionLattice u hu).sigPos = 0 := by omega
  have hn : (intersectionLattice u hu).sigNeg = 0 := by omega
  rw [absoluteIntersectionSignature_eq u hu]
  simp only [intersectionSignature, TauCeti.IntegralLattice.signatureNumber, hp, hn,
    Int.natCast_zero, sub_zero, Int.natAbs_zero]

end Smoothability.Realization
