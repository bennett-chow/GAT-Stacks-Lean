/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.AntipodalNorm
public import Smoothability.Kummer.ResolutionRetraction
public import Smoothability.Kummer.LocalSquareRoot

/-! # Fibre contraction preserves the actual bounded resolution -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- Fibre scaling acts linearly on all three invariant quadratic coordinates. -/
theorem resolutionMap_scale (a : ℂ) (x : Resolution) :
    (resolutionMap (resolutionScale (a, x))).1 = a • (resolutionMap x).1 := by
  have hx : x ∈ range (OpenGluing.left resolutionTransition) ∪
      range (OpenGluing.right resolutionTransition) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · simp only [resolutionScale_left, resolutionMap_left]
    change (a * z.1, a * z.1 * z.2, a * z.1 * z.2 ^ 2) =
      (a * z.1, a * (z.1 * z.2), a * (z.1 * z.2 ^ 2))
    simp only [mul_assoc]
  · simp only [resolutionScale_right, resolutionMap_right]
    change (a * z.1 * z.2 ^ 2, a * z.1 * z.2, a * z.1) =
      (a * (z.1 * z.2 ^ 2), a * (z.1 * z.2), a * z.1)
    simp only [mul_assoc]

private theorem quadraticMap_smul (a : ℂ) (z : ℂ × ℂ) :
    (quadraticMap (a • z)).1 = a ^ 2 • (quadraticMap z).1 := by
  change ((a * z.1) ^ 2, (a * z.1) * (a * z.2), (a * z.2) ^ 2) =
    (a ^ 2 * z.1 ^ 2, a ^ 2 * (z.1 * z.2), a ^ 2 * z.2 ^ 2)
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- Scaling the fibre by a square scales the quotient radius by the norm of its root. -/
theorem antipodalNorm_resolutionScale_square (a : ℂ) (x : Resolution) :
    antipodalNorm (antipodalResolutionMap (resolutionScale (a ^ 2, x))) =
      ‖a‖ * antipodalNorm (antipodalResolutionMap x) := by
  obtain ⟨z, hz⟩ := Quotient.mk_surjective (antipodalResolutionMap x)
  have hmap : (Quotient.mk _ (a • z) : AntipodalQuotient) =
      antipodalResolutionMap (resolutionScale (a ^ 2, x)) := by
    apply antipodalQuotientHomeomorph.injective
    rw [antipodalQuotientHomeomorph_mk, antipodalQuotientHomeomorph_resolutionMap]
    apply Subtype.ext
    rw [quadraticMap_smul, resolutionMap_scale]
    congr 1
    exact congrArg Subtype.val (by
      simpa only [antipodalQuotientHomeomorph_mk,
        antipodalQuotientHomeomorph_resolutionMap] using congrArg antipodalQuotientHomeomorph hz)
  rw [← hmap, ← hz, antipodalNorm_mk, antipodalNorm_mk, norm_smul]

/-- Every fibre scalar of norm at most one weakly decreases the actual quotient radius. -/
theorem antipodalNorm_resolutionScale_le (a : ℂ) (ha : ‖a‖ ≤ 1) (x : Resolution) :
    antipodalNorm (antipodalResolutionMap (resolutionScale (a, x))) ≤
      antipodalNorm (antipodalResolutionMap x) := by
  let b := Complex.sqrt a
  have hb : b ^ 2 = a := complex_sqrt_sq a
  have hnorm : ‖b‖ ≤ 1 := by
    have hsq : ‖b‖ ^ 2 = ‖a‖ := by simpa only [norm_pow] using congrArg norm hb
    nlinarith [norm_nonneg b]
  rw [← hb, antipodalNorm_resolutionScale_square]
  exact mul_le_of_le_one_left (antipodalNorm_nonneg _) hnorm

end Smoothability.Kummer
