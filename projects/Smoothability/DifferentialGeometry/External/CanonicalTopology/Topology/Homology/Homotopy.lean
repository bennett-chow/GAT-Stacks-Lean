/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

Adapted from the source recorded in source-provenance.json for the isolated
Lean 4.36 integration. The original producer file is unchanged.
-/
module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
public import Mathlib.Topology.Homotopy.Contractible

/-! # Actual homology under homotopy equivalences and contractions -/

@[expose] public section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The original continuous homotopy equivalence induces inverse maps of
the original integral singular homology groups. -/
def integralSingularHomologyHomotopyEquiv (n : ℕ) (e : X ≃ₕ Y) :
    integralSingularHomology n X ≃ₗ[ℤ] integralSingularHomology n Y where
  toLinearMap := integralSingularHomologyMap n e.toFun
  invFun := integralSingularHomologyMap n e.invFun
  left_inv a := by
    have h := (integralSingularHomologyMap_comp n e.toFun e.invFun).symm.trans
      ((integralSingularHomologyMap_homotopic n e.left_inv).trans
        (integralSingularHomologyMap_id n))
    exact LinearMap.congr_fun h a
  right_inv a := by
    have h := (integralSingularHomologyMap_comp n e.invFun e.toFun).symm.trans
      ((integralSingularHomologyMap_homotopic n e.right_inv).trans
        (integralSingularHomologyMap_id n))
    exact LinearMap.congr_fun h a

/-- The actual positive-degree homology vanishes on totally disconnected
spaces, using the pinned alternating constant-complex computation. -/
theorem integralSingularHomology_subsingleton_of_totallyDisconnected (n : ℕ) (hn : n ≠ 0)
    (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    Subsingleton (integralSingularHomology n X) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} ℤ) n
      integralSingularCoefficients (TopCat.of X) hn)

/-- A constant original map induces the zero map in positive homological
degree, by its actual factorization through a one-point space. -/
theorem integralSingularHomologyMap_const (n : ℕ) (hn : n ≠ 0) (y : Y) :
    integralSingularHomologyMap n (ContinuousMap.const X y) = 0 := by
  let f : C(X, PUnit.{u + 1}) := .const X PUnit.unit
  let g : C(PUnit.{u + 1}, Y) := .const _ y
  let := integralSingularHomology_subsingleton_of_totallyDisconnected n hn PUnit.{u + 1}
  have h : ContinuousMap.const X y = g.comp f := rfl
  rw [h, integralSingularHomologyMap_comp]
  ext a
  have ha : integralSingularHomologyMap n f a = 0 := Subsingleton.elim _ _
  simp only [LinearMap.comp_apply, ha, map_zero, LinearMap.zero_apply]

/-- An actual nullhomotopy annihilates the induced positive-degree map. -/
theorem integralSingularHomologyMap_nullhomotopic (n : ℕ) (hn : n ≠ 0)
    {f : C(X, Y)} (h : f.Nullhomotopic) : integralSingularHomologyMap n f = 0 := by
  obtain ⟨y, hy⟩ := h
  exact (integralSingularHomologyMap_homotopic n hy).trans
    (integralSingularHomologyMap_const n hn y)

/-- Contractibility kills the actual positive-degree singular homology,
without defining homology to be zero on such spaces. -/
theorem integralSingularHomology_subsingleton_of_contractible (n : ℕ) (hn : n ≠ 0)
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    Subsingleton (integralSingularHomology n X) := by
  have h := (integralSingularHomologyMap_id (X := X) n).symm.trans
    (integralSingularHomologyMap_nullhomotopic n hn (id_nullhomotopic X))
  have hz : ∀ a : integralSingularHomology n X, a = 0 := fun a => LinearMap.congr_fun h a
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end DifferentialGeometry.Topology
