/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CohomologyVanishing

/-! # Projection pullbacks and section restrictions in actual integral cohomology -/

public section

noncomputable section

open DifferentialGeometry.Topology

namespace Smoothability

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A constant map acts as zero in positive integral cohomological degree. -/
theorem integralSingularCohomologyMap_const (n : ℕ) (hn : n ≠ 0) (y : Y) :
    integralSingularCohomologyMap n (ContinuousMap.const X y) = 0 := by
  let f : C(X, PUnit.{u + 1}) := .const X PUnit.unit
  let g : C(PUnit.{u + 1}, Y) := .const _ y
  let := integralSingularCohomology_subsingleton_of_totallyDisconnectedSpace
    PUnit.{u + 1} n hn
  have h : ContinuousMap.const X y = g.comp f := rfl
  rw [h, integralSingularCohomologyMap_comp]
  ext a
  have ha : integralSingularCohomologyMap n g a = 0 := Subsingleton.elim _ _
  simp only [LinearMap.comp_apply, ha, map_zero, LinearMap.zero_apply]

/-- Linearize an additive map for the given (possibly bundled) integral module structures. -/
@[expose] def intLinearMapOfAdd {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {mA : Module ℤ A} {mB : Module ℤ B} (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' r a := by
    change f (mA.smul r a) = mB.smul r (f a)
    rw [int_smul_eq_zsmul, int_smul_eq_zsmul, map_zsmul]

/-- Add the actual pullbacks along the two projections. -/
@[expose] def cohomologyProductPullback (n : ℕ) :
    (integralSingularCohomology n X × integralSingularCohomology n Y) →ₗ[ℤ]
      integralSingularCohomology n (X × Y) :=
  intLinearMapOfAdd
    ((integralSingularCohomologyMap n
      (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))).toAddMonoidHom.coprod
    (integralSingularCohomologyMap n
      (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y))).toAddMonoidHom)

/-- Restrict an actual class to the two coordinate sections through a base point. -/
@[expose] def cohomologyProductRestriction (n : ℕ) (x : X) (y : Y) :
    integralSingularCohomology n (X × Y) →ₗ[ℤ]
      (integralSingularCohomology n X × integralSingularCohomology n Y) :=
  intLinearMapOfAdd
    ((integralSingularCohomologyMap n
      (⟨fun a => (a, y), continuous_id.prodMk continuous_const⟩ : C(X, X × Y))).toAddMonoidHom.prod
    (integralSingularCohomologyMap n
      (⟨fun b => (x, b), continuous_const.prodMk continuous_id⟩ : C(Y, X × Y))).toAddMonoidHom)

/-- In positive degree the two coordinate restrictions retract the projection pullbacks. -/
theorem cohomologyProductRestriction_pullback (n : ℕ) (hn : n ≠ 0) (x : X) (y : Y) :
    (cohomologyProductRestriction n x y).comp (cohomologyProductPullback n) =
      LinearMap.id := by
  have hff : (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)).comp
      ⟨fun a => (a, y), continuous_id.prodMk continuous_const⟩ = ContinuousMap.id X := rfl
  have hfs : (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)).comp
      ⟨fun a => (a, y), continuous_id.prodMk continuous_const⟩ = ContinuousMap.const X y := rfl
  have hsf : (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)).comp
      ⟨fun b => (x, b), continuous_const.prodMk continuous_id⟩ = ContinuousMap.const Y x := rfl
  have hss : (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)).comp
      ⟨fun b => (x, b), continuous_const.prodMk continuous_id⟩ = ContinuousMap.id Y := rfl
  ext a <;>
    simp only [cohomologyProductRestriction, cohomologyProductPullback, LinearMap.comp_apply,
      intLinearMapOfAdd, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coprod_apply,
      AddMonoidHom.prod_apply, LinearMap.toAddMonoidHom_coe, map_add, LinearMap.id_apply]
  all_goals
    simp only [← LinearMap.comp_apply, ← integralSingularCohomologyMap_comp,
      hff, hfs, hsf, hss, integralSingularCohomologyMap_id,
      integralSingularCohomologyMap_const n hn, LinearMap.id_apply, LinearMap.zero_apply,
      Prod.fst_add, Prod.snd_add, add_zero, zero_add]

end Smoothability
