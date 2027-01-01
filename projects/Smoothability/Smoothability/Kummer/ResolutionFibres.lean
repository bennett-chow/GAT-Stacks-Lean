/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionMap

/-! # The exceptional fibre and uniqueness over the punctured quadratic cone -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

@[simp]
theorem resolutionMapLeft_eq_vertex_iff (z : ℂ × ℂ) :
    resolutionMapLeft z = coneVertex ↔ z.1 = 0 := by
  constructor
  · exact fun h => congrArg (fun w : QuadricCone => w.1.1) h
  · intro h
    apply Subtype.ext
    simp [resolutionMapLeft, coneVertex, h]

@[simp]
theorem resolutionMapRight_eq_vertex_iff (z : ℂ × ℂ) :
    resolutionMapRight z = coneVertex ↔ z.1 = 0 := by
  constructor
  · exact fun h => congrArg (fun w : QuadricCone => w.1.2.2) h
  · intro h
    apply Subtype.ext
    simp [resolutionMapRight, coneVertex, h]

/-- The exceptional fibre is exactly the two zero-fibre axes with the original
inverse-coordinate gluing, rather than a freely chosen exceptional set. -/
theorem resolutionMap_eq_vertex_iff (x : Resolution) :
    resolutionMap x = coneVertex ↔
      (∃ t : ℂ, x = OpenGluing.left resolutionTransition (0, t)) ∨
      (∃ t : ℂ, x = OpenGluing.right resolutionTransition (0, t)) := by
  have hx : x ∈ range (OpenGluing.left resolutionTransition) ∪
      range (OpenGluing.right resolutionTransition) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  constructor
  · intro h
    rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [resolutionMap_left, resolutionMapLeft_eq_vertex_iff] at h
      exact Or.inl ⟨z.2, congrArg (OpenGluing.left resolutionTransition) (Prod.ext h rfl)⟩
    · rw [resolutionMap_right, resolutionMapRight_eq_vertex_iff] at h
      exact Or.inr ⟨z.2, congrArg (OpenGluing.right resolutionTransition) (Prod.ext h rfl)⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> simp

private theorem resolutionMapLeft_injective_of_fst_ne_zero (z w : ℂ × ℂ)
    (hz : z.1 ≠ 0) (h : resolutionMapLeft z = resolutionMapLeft w) : z = w := by
  have h1 := congrArg (fun q : QuadricCone => q.1.1) h
  have h2 := congrArg (fun q : QuadricCone => q.1.2.1) h
  change z.1 = w.1 at h1
  change z.1 * z.2 = w.1 * w.2 at h2
  rw [← h1] at h2
  exact Prod.ext h1 (mul_left_cancel₀ hz h2)

private theorem resolutionMapRight_injective_of_fst_ne_zero (z w : ℂ × ℂ)
    (hz : z.1 ≠ 0) (h : resolutionMapRight z = resolutionMapRight w) : z = w := by
  have h1 := congrArg (fun q : QuadricCone => q.1.2.2) h
  have h2 := congrArg (fun q : QuadricCone => q.1.2.1) h
  change z.1 = w.1 at h1
  change z.1 * z.2 = w.1 * w.2 at h2
  rw [← h1] at h2
  exact Prod.ext h1 (mul_left_cancel₀ hz h2)

private theorem left_eq_right_of_resolutionMap_eq (z w : ℂ × ℂ)
    (hz : z.1 ≠ 0) (hw : w.1 ≠ 0)
    (h : resolutionMapLeft z = resolutionMapRight w) :
    OpenGluing.left resolutionTransition z = OpenGluing.right resolutionTransition w := by
  have h2 := congrArg (fun q : QuadricCone => q.1.2.1) h
  have h3 := congrArg (fun q : QuadricCone => q.1.2.2) h
  change z.1 * z.2 = w.1 * w.2 at h2
  change z.1 * z.2 ^ 2 = w.1 at h3
  have ht : z.2 ≠ 0 := by
    intro ht
    exact hw (by simpa only [ht, zero_pow (by decide : 2 ≠ 0), mul_zero] using h3.symm)
  apply (OpenGluing.left_eq_right_iff resolutionTransition z w).mpr
  refine ⟨⟨z, ht⟩, rfl, ?_⟩
  change (z.1 * z.2 ^ 2, z.2⁻¹) = w
  refine Prod.ext h3 ?_
  rw [← h3, pow_two, mul_assoc] at h2
  have hbase : z.2 * w.2 = 1 := by
    have hcancel := mul_left_cancel₀ hz h2
    apply mul_left_cancel₀ ht
    calc
      z.2 * (z.2 * w.2) = z.2 := by simpa only [mul_assoc] using hcancel.symm
      _ = z.2 * 1 := (mul_one _).symm
  exact inv_eq_of_mul_eq_one_right hbase

/-- The actual resolution map is injective over every point other than the vertex. -/
theorem resolutionMap_injective_away_vertex {x y : Resolution}
    (hx : resolutionMap x ≠ coneVertex) (h : resolutionMap x = resolutionMap y) : x = y := by
  have hy : resolutionMap y ≠ coneVertex := h ▸ hx
  have hcover (p : Resolution) : p ∈ range (OpenGluing.left resolutionTransition) ∪
      range (OpenGluing.right resolutionTransition) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  rcases hcover x with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;>
    rcases hcover y with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [resolutionMap_left, resolutionMap_left] at h
    simp only [ne_eq, resolutionMap_left, resolutionMapLeft_eq_vertex_iff] at hx
    exact congrArg (OpenGluing.left resolutionTransition)
      (resolutionMapLeft_injective_of_fst_ne_zero z w hx h)
  · rw [resolutionMap_left, resolutionMap_right] at h
    simp only [ne_eq, resolutionMap_left, resolutionMapLeft_eq_vertex_iff] at hx
    simp only [ne_eq, resolutionMap_right, resolutionMapRight_eq_vertex_iff] at hy
    exact left_eq_right_of_resolutionMap_eq z w hx hy h
  · rw [resolutionMap_right, resolutionMap_left] at h
    simp only [ne_eq, resolutionMap_right, resolutionMapRight_eq_vertex_iff] at hx
    simp only [ne_eq, resolutionMap_left, resolutionMapLeft_eq_vertex_iff] at hy
    exact (left_eq_right_of_resolutionMap_eq w z hy hx h.symm).symm
  · rw [resolutionMap_right, resolutionMap_right] at h
    simp only [ne_eq, resolutionMap_right, resolutionMapRight_eq_vertex_iff] at hx
    exact congrArg (OpenGluing.right resolutionTransition)
      (resolutionMapRight_injective_of_fst_ne_zero z w hx h)

end Smoothability.Kummer
