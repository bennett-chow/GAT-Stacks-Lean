/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionRetraction
public import Smoothability.Kummer.ProjectiveLineCharts

/-! # The actual exceptional fibre is the complex projective line -/

public section
noncomputable section

open Set Topology
open scoped ContinuousMap

namespace Smoothability.Kummer

/-- The base point of the resolution's line-bundle charts. -/
@[expose] def resolutionBase : C(Resolution, ProjectiveLine) :=
  OpenGluing.desc resolutionTransition
    (projectiveLineLeft.comp ContinuousMap.snd)
    (projectiveLineRight.comp ContinuousMap.snd)
    (fun z => (projectiveLineLeft_eq_right_iff _ _).mpr ⟨z.property, rfl⟩)

@[simp]
theorem resolutionBase_left (z : ℂ × ℂ) :
    resolutionBase (OpenGluing.left resolutionTransition z) = projectiveLineLeft z.2 :=
  OpenGluing.desc_left _ _ _ _ _

@[simp]
theorem resolutionBase_right (z : ℂ × ℂ) :
    resolutionBase (OpenGluing.right resolutionTransition z) = projectiveLineRight z.2 :=
  OpenGluing.desc_right _ _ _ _ _

/-- The base projection restricted to the actual exceptional fibre. -/
@[expose] def exceptionalBase : C(ExceptionalFibre, ProjectiveLine) :=
  resolutionBase.comp ⟨Subtype.val, continuous_subtype_val⟩

private theorem zero_left_eq_right_of_base_eq (t u : ℂ)
    (h : projectiveLineLeft t = projectiveLineRight u) :
    OpenGluing.left resolutionTransition (0, t) =
      OpenGluing.right resolutionTransition (0, u) := by
  obtain ⟨ht, rfl⟩ := (projectiveLineLeft_eq_right_iff t u).mp h
  apply (OpenGluing.left_eq_right_iff resolutionTransition _ _).mpr
  exact ⟨⟨(0, t), ht⟩, rfl, Prod.ext (zero_mul _) rfl⟩

theorem exceptionalBase_bijective : Function.Bijective exceptionalBase := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    change resolutionBase x = resolutionBase y at h
    apply Subtype.ext
    rcases (resolutionMap_eq_vertex_iff x).mp hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
      rcases (resolutionMap_eq_vertex_iff y).mp hy with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simp only [resolutionBase_left] at h
      exact congrArg (fun t => OpenGluing.left resolutionTransition (0, t))
        (projectiveLineLeft_injective h)
    · simp only [resolutionBase_left, resolutionBase_right] at h
      exact zero_left_eq_right_of_base_eq t u h
    · simp only [resolutionBase_left, resolutionBase_right] at h
      exact (zero_left_eq_right_of_base_eq u t h.symm).symm
    · simp only [resolutionBase_right] at h
      exact congrArg (fun t => OpenGluing.right resolutionTransition (0, t))
        (projectiveLineRight_injective h)
  · intro p
    have hp : p ∈ range projectiveLineLeft ∪ range projectiveLineRight := by
      rw [projectiveLine_range_cover]
      trivial
    rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨⟨OpenGluing.left resolutionTransition (0, t), by simp⟩, resolutionBase_left _⟩
    · exact ⟨⟨OpenGluing.right resolutionTransition (0, t), by simp⟩, resolutionBase_right _⟩

/-- The exceptional fibre, with its actual subspace topology, is homeomorphic
to the standard sphere-quotient model of the complex projective line. -/
@[expose] def exceptionalProjectiveLineHomeomorph : ExceptionalFibre ≃ₜ ProjectiveLine :=
  (isHomeomorph_iff_continuous_bijective.mpr
    ⟨exceptionalBase.continuous, exceptionalBase_bijective⟩).homeomorph exceptionalBase

@[simp]
theorem exceptionalProjectiveLineHomeomorph_apply (x : ExceptionalFibre) :
    exceptionalProjectiveLineHomeomorph x = resolutionBase x.1 := rfl

/-- The local resolution has the homotopy type of the actual complex projective line. -/
@[expose] def resolutionProjectiveLineHomotopyEquiv : Resolution ≃ₕ ProjectiveLine :=
  resolutionExceptionalHomotopyEquiv.trans exceptionalProjectiveLineHomeomorph.toHomotopyEquiv

@[simp]
theorem resolutionBase_scale (a : ℂ) (x : Resolution) :
    resolutionBase (resolutionScale (a, x)) = resolutionBase x := by
  have hx : x ∈ range (OpenGluing.left resolutionTransition) ∪
      range (OpenGluing.right resolutionTransition) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> simp

/-- The homotopy equivalence is induced by the original base projection. -/
@[simp]
theorem resolutionProjectiveLineHomotopyEquiv_apply (x : Resolution) :
    resolutionProjectiveLineHomotopyEquiv x = resolutionBase x :=
  resolutionBase_scale 0 x

end Smoothability.Kummer
