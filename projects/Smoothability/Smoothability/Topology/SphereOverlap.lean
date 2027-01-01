/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CohomologyCover
public import Smoothability.Topology.SimplyConnectedUnion
public import IndexTheory.Donaldson.Model4
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-! # Simply connected covers whose overlap has the homotopy type of the three-sphere -/

public section

noncomputable section

open ContinuousMap DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {X : Type} [TopologicalSpace X]

/-- Outside degrees zero and three, the actual homology of a space homotopy equivalent
to S³ vanishes. -/
theorem integralHomology_subsingleton_of_sphereThree (n : ℕ) (hn : n ≠ 0) (hn3 : n ≠ 3)
    (e : X ≃ₕ Metric.sphere (0 : Model4) 1) :
    Subsingleton (integralSingularHomology n X) := by
  have hs : Subsingleton (integralSingularHomology n (Metric.sphere (0 : Model4) 1)) := by
    apply ModuleCat.subsingleton_of_isZero
    have hz := TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne
      (E := Model4) integralSingularCoefficients (n := 3) (k := n) (by simp) hn3
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact hz.of_iso ((TauCeti.reducedSingularHomologySuccIso integralSingularCoefficients m).app
      (TopCat.of (Metric.sphere (0 : Model4) 1))).symm
  exact (integralSingularHomologyHomotopyEquiv n e).injective.subsingleton

/-- The overlap and the two pieces give the actual van Kampen simple-connectivity theorem. -/
theorem simplyConnectedSpace_of_cover_sphereOverlap {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    (e : ↥(U ∩ V) ≃ₕ Metric.sphere (0 : Model4) 1) : SimplyConnectedSpace X := by
  let : SimplyConnectedSpace (Metric.sphere (0 : Model4) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by omega)
  let : SimplyConnectedSpace ↥(U ∩ V) := e.simplyConnectedSpace
  apply TauCeti.simplyConnectedSpace_of_interior_union (A := U) (B := V)
  · simpa only [hU.interior_eq, hV.interior_eq] using hUV
  · exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- Actual integral H² restrictions split for two simply connected open pieces with S³ overlap. -/
theorem integralH2CoverRestriction_bijective_of_sphereOverlap {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    (e : ↥(U ∩ V) ≃ₕ Metric.sphere (0 : Model4) 1) :
    Function.Bijective (cohomologyCoverRestriction U V 2) := by
  let : SimplyConnectedSpace X := simplyConnectedSpace_of_cover_sphereOverlap hU hV hUV e
  let : Subsingleton (integralSingularHomology 1 X) :=
    ⟨fun a b => (integralHomology_one_eq_zero a).trans (integralHomology_one_eq_zero b).symm⟩
  let : Subsingleton (integralSingularHomology 1 U) :=
    ⟨fun a b => (integralHomology_one_eq_zero a).trans (integralHomology_one_eq_zero b).symm⟩
  let : Subsingleton (integralSingularHomology 1 V) :=
    ⟨fun a b => (integralHomology_one_eq_zero a).trans (integralHomology_one_eq_zero b).symm⟩
  let := integralHomology_subsingleton_of_sphereThree 1 (by omega) (by omega) e
  let := integralHomology_subsingleton_of_sphereThree 2 (by omega) (by omega) e
  exact integralH2CoverRestriction_bijective hU hV hUV

/-- The H² equivalence for a cover with three-sphere overlap. -/
@[expose] def integralH2SphereOverlapEquiv {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    (e : ↥(U ∩ V) ≃ₕ Metric.sphere (0 : Model4) 1) :
    IntegralH2 X ≃ₗ[ℤ] (IntegralH2 U × IntegralH2 V) :=
  LinearEquiv.ofBijective _ (integralH2CoverRestriction_bijective_of_sphereOverlap hU hV hUV e)

@[simp]
theorem integralH2SphereOverlapEquiv_apply {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    (e : ↥(U ∩ V) ≃ₕ Metric.sphere (0 : Model4) 1) (a : IntegralH2 X) :
    integralH2SphereOverlapEquiv hU hV hUV e a = cohomologyCoverRestriction U V 2 a := rfl

end Smoothability
