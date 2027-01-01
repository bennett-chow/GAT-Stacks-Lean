/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleHomology
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-! # Winding and the actual first singular homology of the circle -/

public section
noncomputable section

open CategoryTheory TauCeti TauCeti.HurewiczOne

/-- The standard positive once-around loop has winding number one. -/
@[simp]
theorem Circle.degree_expLoop : Circle.degree Circle.expLoop = 1 := by
  have h := Circle.fundamentalGroupMulEquiv_fromPath Circle.expLoop
  rw [Circle.fundamentalGroupMulEquiv_expLoop] at h
  exact (congrArg Multiplicative.toAdd h).symm

namespace Smoothability

private def circleHomologyEquivAt (x : Circle) :
    ((singularChains ℤ).obj (TopCat.of Circle)).homology 1 ≃ₗ[ℤ] ℤ :=
  ((hurewiczHomologyAddEquiv (X := TopCat.of Circle) x).symm.trans
    (AddEquiv.toMultiplicativeRight.symm
      ((Circle.fundamentalGroupMulEquiv x).abelianizationCongr.trans
        Abelianization.equivOfComm.symm))).toIntLinearEquiv

private theorem circleHomologyEquivAt_loopClass {x : Circle} (γ : Path x x) :
    circleHomologyEquivAt x
      (H₁AddEquivHomology (TopCat.of Circle) (loopClass γ)) = Circle.degree γ := by
  have h := (AddEquiv.symm_apply_eq _).2
    (hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of Circle) γ).symm
  rw [circleHomologyEquivAt, AddEquiv.coe_toIntLinearEquiv, AddEquiv.trans_apply, h]
  simp [Circle.fundamentalGroupMulEquiv_fromPath]

/-- The first integral singular homology of the circle is the integers, normalized by winding. -/
def circleFirstHomologyEquiv : singularModuleHomology ℤ 1 Circle ≃ₗ[ℤ] ℤ :=
  circleHomologyEquivAt 1

private theorem loopClass_basepoint {X : TopCat} {x y : X} (γ : Path x x) (p : Path x y) :
    loopClass (p.symm.trans (γ.trans p)) = loopClass γ := by
  have h := hurewicz₁_fundamentalGroupMulEquivOfPath p
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply] at h
  simpa only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    hurewicz₁_mk, toAdd_ofAdd] using congrArg Multiplicative.toAdd h

/-- The canonical homology coordinate of a loop at any base point is its winding number. -/
theorem circleFirstHomologyEquiv_loopClass {x : Circle} (γ : Path x x) :
    circleFirstHomologyEquiv
      (H₁AddEquivHomology (TopCat.of Circle) (loopClass γ)) = Circle.degree γ := by
  let p : Path x (1 : Circle) := PathConnectedSpace.somePath x 1
  change circleHomologyEquivAt 1
    (H₁AddEquivHomology (TopCat.of Circle) (loopClass γ)) = _
  rw [← loopClass_basepoint (X := TopCat.of Circle) γ p]
  exact (circleHomologyEquivAt_loopClass _).trans (Circle.degree_symm_trans_trans γ p)

/-- The positive once-around loop represents the positive generator of integral homology. -/
theorem circleFirstHomologyEquiv_expLoop :
    circleFirstHomologyEquiv
      (H₁AddEquivHomology (TopCat.of Circle) (loopClass Circle.expLoop)) = 1 := by
  rw [circleFirstHomologyEquiv_loopClass, Circle.degree_expLoop]

/-- A circle map acts on actual first integral homology by the winding of the image of the
positive once-around loop. No condition on its value at the base point is required. -/
theorem circleFirstHomologyEquiv_map (f : C(Circle, Circle))
    (a : singularModuleHomology ℤ 1 Circle) :
    circleFirstHomologyEquiv (singularModuleHomologyMap ℤ 1 f a) =
      Circle.degree (Circle.expLoop.map f.continuous) * circleFirstHomologyEquiv a := by
  let g : singularModuleHomology ℤ 1 Circle :=
    H₁AddEquivHomology (TopCat.of Circle) (loopClass Circle.expLoop)
  have hg : circleFirstHomologyEquiv g = 1 := circleFirstHomologyEquiv_expLoop
  have ha : a = circleFirstHomologyEquiv a • g := by
    apply circleFirstHomologyEquiv.injective
    rw [map_zsmul, hg, zsmul_eq_mul, Int.cast_id, mul_one]
  have hf : circleFirstHomologyEquiv (singularModuleHomologyMap ℤ 1 f g) =
      Circle.degree (Circle.expLoop.map f.continuous) := by
    change circleHomologyEquivAt 1
      ((HomologicalComplex.homologyMap ((singularChains ℤ).map (TopCat.ofHom f)) 1).hom
        (H₁AddEquivHomology (TopCat.of Circle) (loopClass Circle.expLoop))) = _
    rw [homologyMap_H₁AddEquivHomology_loopClass]
    exact circleFirstHomologyEquiv_loopClass _
  conv_lhs => rw [ha]
  rw [map_zsmul, map_zsmul, hf, zsmul_eq_mul, Int.cast_id, mul_comm]

/-- The actual first integral homology map of a circle map is multiplication by its winding. -/
theorem singularModuleHomologyMap_circle (f : C(Circle, Circle))
    (a : singularModuleHomology ℤ 1 Circle) :
    singularModuleHomologyMap ℤ 1 f a =
      Circle.degree (Circle.expLoop.map f.continuous) • a := by
  apply circleFirstHomologyEquiv.injective
  rw [circleFirstHomologyEquiv_map, map_zsmul, zsmul_eq_mul, Int.cast_id]

end Smoothability
