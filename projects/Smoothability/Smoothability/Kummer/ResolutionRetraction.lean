/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionProper
public import Mathlib.Topology.Homotopy.Equiv

/-! # The local resolution retracts onto its actual exceptional fibre -/

public section
noncomputable section

open Set Topology unitInterval
open scoped ContinuousMap

namespace Smoothability.Kummer

/-- The fibre scaling maps, descended as continuous functions of the scalar. -/
@[expose] def resolutionScaleCurried : C(Resolution, C(ℂ, Resolution)) :=
  OpenGluing.desc resolutionTransition
    (ContinuousMap.curry ⟨fun p : (ℂ × ℂ) × ℂ =>
      OpenGluing.left resolutionTransition (p.2 * p.1.1, p.1.2), by fun_prop⟩)
    (ContinuousMap.curry ⟨fun p : (ℂ × ℂ) × ℂ =>
      OpenGluing.right resolutionTransition (p.2 * p.1.1, p.1.2), by fun_prop⟩)
    (by
      intro z
      ext a
      apply (OpenGluing.left_eq_right_iff resolutionTransition _ _).mpr
      refine ⟨⟨(a * z.1.1, z.1.2), z.property⟩, rfl, ?_⟩
      exact Prod.ext (mul_assoc _ _ _) rfl)

/-- Multiplication of the actual line-bundle fibre coordinate descends through
the original chart relation, continuously in both the scalar and the point. -/
@[expose] def resolutionScale : C(ℂ × Resolution, Resolution) :=
  resolutionScaleCurried.uncurry.comp ⟨Prod.swap, continuous_swap⟩

@[simp]
theorem resolutionScale_left (a : ℂ) (z : ℂ × ℂ) :
    resolutionScale (a, OpenGluing.left resolutionTransition z) =
      OpenGluing.left resolutionTransition (a * z.1, z.2) := by
  simp [resolutionScale, resolutionScaleCurried]

@[simp]
theorem resolutionScale_right (a : ℂ) (z : ℂ × ℂ) :
    resolutionScale (a, OpenGluing.right resolutionTransition z) =
      OpenGluing.right resolutionTransition (a * z.1, z.2) := by
  simp [resolutionScale, resolutionScaleCurried]

@[simp]
theorem resolutionScale_one (x : Resolution) : resolutionScale (1, x) = x := by
  have hx : x ∈ range (OpenGluing.left resolutionTransition) ∪
      range (OpenGluing.right resolutionTransition) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> simp

theorem resolutionScale_zero_mem_exceptional (x : Resolution) :
    resolutionMap (resolutionScale (0, x)) = coneVertex := by
  have hx : x ∈ range (OpenGluing.left resolutionTransition) ∪
      range (OpenGluing.right resolutionTransition) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> simp

theorem resolutionScale_fix_exceptional (a : ℂ) (x : Resolution)
    (hx : resolutionMap x = coneVertex) : resolutionScale (a, x) = x := by
  rcases (resolutionMap_eq_vertex_iff x).mp hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp

/-- The exceptional fibre is the full preimage of the singular cone point. -/
abbrev ExceptionalFibre := {x : Resolution // resolutionMap x = coneVertex}

instance : CompactSpace ExceptionalFibre :=
  isCompact_iff_compactSpace.mp isCompact_exceptionalFibre

/-- Projection onto the zero fibre in either of the actual resolution charts. -/
@[expose] def resolutionRetraction : C(Resolution, ExceptionalFibre) where
  toFun x := ⟨resolutionScale (0, x), resolutionScale_zero_mem_exceptional x⟩
  continuous_toFun := by fun_prop

@[simp]
theorem resolutionRetraction_exceptional (x : ExceptionalFibre) :
    resolutionRetraction x.1 = x :=
  Subtype.ext (resolutionScale_fix_exceptional 0 x.1 x.property)

/-- The fibre contraction is a strong deformation retraction: every point in
the actual exceptional fibre stays fixed throughout the homotopy. -/
@[expose] def resolutionDeformation :
    ContinuousMap.HomotopyRel (ContinuousMap.id Resolution)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(ExceptionalFibre, Resolution)).comp
        resolutionRetraction) {x | resolutionMap x = coneVertex} where
  toFun p := resolutionScale (1 - (p.1.1 : ℂ), p.2)
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp [resolutionRetraction]
  prop' t x hx := resolutionScale_fix_exceptional _ x hx

/-- The actual local resolution has the homotopy type of its exceptional fibre. -/
@[expose] def resolutionExceptionalHomotopyEquiv : Resolution ≃ₕ ExceptionalFibre where
  toFun := resolutionRetraction
  invFun := ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := ⟨resolutionDeformation.toHomotopy.symm⟩
  right_inv := by
    have h : resolutionRetraction.comp ⟨Subtype.val, continuous_subtype_val⟩ =
        ContinuousMap.id ExceptionalFibre := by
      apply ContinuousMap.ext
      exact resolutionRetraction_exceptional
    rw [h]

end Smoothability.Kummer
