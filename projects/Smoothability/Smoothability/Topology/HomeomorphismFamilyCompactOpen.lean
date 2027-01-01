/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OriginHomeomorphismTopology
public import Smoothability.Topology.TopologicalHomeomorphismFamily
public import Mathlib.Topology.ContinuousMap.Algebra

/-! # Original product families and compact-open homeomorphism-valued maps

The actual product homeomorphisms preserving the base and zero section are
identified with continuous maps into the original compact-open group TOP(E).
Both constructions retain the original forward and inverse fibre maps.
The identification respects multiplication and arbitrary continuous base
pullback. No classifying-space or PL comparison is inferred from it.
-/

public section
noncomputable section

namespace Smoothability.TopologicalHomeomorphismFamily

section General

variable {P Q E : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace E] [Zero E]

/-- The original fibre homeomorphism of an actual product family. -/
@[expose] def fiberHomeomorph (e : TopologicalHomeomorphismFamily P E) (p : P) : E ≃ₜ E where
  toFun x := (e.homeomorph (p, x)).2
  invFun y := (e.homeomorph.symm (p, y)).2
  left_inv x := by
    have h : (p, (e.homeomorph (p, x)).2) = e.homeomorph (p, x) :=
      Prod.ext (e.projection (p, x)).symm rfl
    change (e.homeomorph.symm (p, (e.homeomorph (p, x)).2)).2 = x
    rw [h, e.homeomorph.symm_apply_apply]
  right_inv y := by
    have h : (p, (e.homeomorph.symm (p, y)).2) = e.homeomorph.symm (p, y) :=
      Prod.ext (e.inverse_projection (p, y)).symm rfl
    change (e.homeomorph (p, (e.homeomorph.symm (p, y)).2)).2 = y
    rw [h, e.homeomorph.apply_symm_apply]
  continuous_toFun := e.continuous_evaluation.comp (continuous_const.prodMk continuous_id)
  continuous_invFun :=
    e.continuous_inverse_evaluation.comp (continuous_const.prodMk continuous_id)

/-- Each original fibre map fixes the original zero. -/
@[expose] def fiberElement (e : TopologicalHomeomorphismFamily P E) (p : P) :
    OriginHomeomorphism E :=
  ⟨e.fiberHomeomorph p, congrArg Prod.snd (e.zeroSection p)⟩

/-- An actual product family gives a continuous map for the forward compact-open topology. -/
@[expose] def asContinuousMap (e : TopologicalHomeomorphismFamily P E) :
    C(P, OriginHomeomorphism E) :=
  ⟨e.fiberElement, OriginHomeomorphism.isInducing_toContinuousMap.continuous_iff.mpr
    (ContinuousMap.continuous_of_continuous_uncurry _ e.continuous_evaluation)⟩

/-- The compact-open group-valued map retains the original forward fibre coordinate. -/
theorem asContinuousMap_apply (e : TopologicalHomeomorphismFamily P E) (p : P) (x : E) :
    (e.asContinuousMap p).val x = (e.homeomorph (p, x)).2 := rfl

/-- The inverse fibre coordinate is also unchanged. -/
theorem asContinuousMap_symm_apply (e : TopologicalHomeomorphismFamily P E)
    (p : P) (y : E) :
    (e.asContinuousMap p).val.symm y = (e.homeomorph.symm (p, y)).2 := rfl

/-- The identification commutes with every actual continuous parameter pullback. -/
theorem asContinuousMap_pullback (f : C(Q, P)) (e : TopologicalHomeomorphismFamily P E) :
    (pullback f e).asContinuousMap = e.asContinuousMap.comp f := by
  apply ContinuousMap.ext
  intro q
  exact Subtype.ext (Homeomorph.ext fun _ => rfl)

end General

section FiniteDimensional

variable {P Q E : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact-open continuous group-valued map produces an actual product homeomorphism.
Joint inverse continuity comes from the proved topology on the original group. -/
@[expose] def productHomeomorphOfContinuousMap (a : C(P, OriginHomeomorphism E)) :
    (P × E) ≃ₜ (P × E) where
  toFun z := (z.1, (a z.1).val z.2)
  invFun z := (z.1, (a z.1).val.symm z.2)
  left_inv z := Prod.ext rfl ((a z.1).val.symm_apply_apply z.2)
  right_inv z := Prod.ext rfl ((a z.1).val.apply_symm_apply z.2)
  continuous_toFun := continuous_fst.prodMk
    (OriginHomeomorphism.continuous_evaluation.comp (a.continuous.prodMap continuous_id))
  continuous_invFun := continuous_fst.prodMk
    (OriginHomeomorphism.continuous_inverse_evaluation.comp
      (a.continuous.prodMap continuous_id))

/-- The produced product homeomorphism preserves the actual base and zero section. -/
@[expose] def ofContinuousMap (a : C(P, OriginHomeomorphism E)) :
    TopologicalHomeomorphismFamily P E :=
  ⟨productHomeomorphOfContinuousMap a, fun _ => rfl,
    fun p => Prod.ext rfl (a p).property⟩

/-- Forward evaluation of the produced family. -/
theorem ofContinuousMap_apply (a : C(P, OriginHomeomorphism E)) (z : P × E) :
    (ofContinuousMap a).homeomorph z = (z.1, (a z.1).val z.2) := rfl

/-- Inverse evaluation of the produced family. -/
theorem ofContinuousMap_inverse_apply (a : C(P, OriginHomeomorphism E)) (z : P × E) :
    (ofContinuousMap a).homeomorph.symm z = (z.1, (a z.1).val.symm z.2) := rfl

/-- Recover the actual original product family, including its original total map. -/
theorem ofContinuousMap_asContinuousMap (e : TopologicalHomeomorphismFamily P E) :
    ofContinuousMap e.asContinuousMap = e := by
  apply ext
  intro z
  exact Prod.ext (e.projection z).symm rfl

/-- Recover the original compact-open group-valued map pointwise. -/
theorem asContinuousMap_ofContinuousMap (a : C(P, OriginHomeomorphism E)) :
    (ofContinuousMap a).asContinuousMap = a := by
  apply ContinuousMap.ext
  intro p
  exact Subtype.ext (Homeomorph.ext fun _ => rfl)

/-- The correspondence retains the original order of homeomorphism composition. -/
theorem asContinuousMap_mul (e d : TopologicalHomeomorphismFamily P E) :
    (e * d).asContinuousMap = e.asContinuousMap * d.asContinuousMap := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  change (e.homeomorph (d.homeomorph (p, x))).2 =
    (e.homeomorph (p, (d.homeomorph (p, x)).2)).2
  have h : (p, (d.homeomorph (p, x)).2) = d.homeomorph (p, x) :=
    Prod.ext (d.projection (p, x)).symm rfl
  rw [h]

/-- Actual product families are exactly continuous maps to the ORIGINAL compact-open group. -/
@[expose] def compactOpenMulEquiv :
    TopologicalHomeomorphismFamily P E ≃* C(P, OriginHomeomorphism E) where
  toFun := asContinuousMap
  invFun := ofContinuousMap
  left_inv := ofContinuousMap_asContinuousMap
  right_inv := asContinuousMap_ofContinuousMap
  map_mul' := asContinuousMap_mul

/-- Constructing a product family also commutes with the same actual base map. -/
theorem ofContinuousMap_comp (f : C(Q, P)) (a : C(P, OriginHomeomorphism E)) :
    ofContinuousMap (a.comp f) = pullback f (ofContinuousMap a) := by
  apply ext
  intro z
  rfl

end FiniteDimensional

end Smoothability.TopologicalHomeomorphismFamily
