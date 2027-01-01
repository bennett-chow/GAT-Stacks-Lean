/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# A transverse disk at an edge

For any positive total angle the polar map is a quotient map onto the closed unit disk.
The circle at radius zero is the only nontrivial fiber.

Check with Lean 4.35.0-rc3 at Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

open Topology Real

namespace RicciFlow.Topology.ConeDisk

-- BEGIN READER polar_disk
/-- Rescaling the angular coordinate and identifying the directions at radius zero
gives the closed disk with its usual topology. -/
theorem polar_disk (β : ℝ) (hβ : 0 < β) :
    ∃ q : unitInterval × AddCircle β → {z : ℂ // ‖z‖ ≤ 1},
      IsQuotientMap q ∧
      (∀ (r : unitInterval) (θ : ℝ), (q (r, θ)).val =
        ((r : ℝ) : ℂ) * (Circle.exp (2 * π / β * θ) : ℂ)) ∧
      ∀ (r s : unitInterval) (u v : AddCircle β),
        q (r, u) = q (s, v) ↔ r = s ∧ (r = 0 ∨ u = v) := by
  let _ : Fact (0 < β) := ⟨hβ⟩
  let e := AddCircle.homeomorphCircle hβ.ne'
  let f := fun p : unitInterval × AddCircle β => ((p.1 : ℝ) : ℂ) * (e p.2 : ℂ)
  have hf (p : unitInterval × AddCircle β) : ‖f p‖ = (p.1 : ℝ) := by
    simp only [f, norm_mul, Complex.norm_of_nonneg p.1.property.1, Circle.norm_coe, mul_one]
  let q : unitInterval × AddCircle β → {z : ℂ // ‖z‖ ≤ 1} :=
    fun p => ⟨f p, (hf p).le.trans p.1.property.2⟩
  have hc : Continuous q := by
    have he : Continuous fun t : AddCircle β => (e t : ℂ) :=
      continuous_subtype_val.comp e.continuous
    exact ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (he.comp continuous_snd)).subtype_mk _
  have hs : Function.Surjective q := by
    intro z
    refine ⟨(⟨‖z.val‖, norm_nonneg _, z.property⟩, e.symm (Circle.exp z.val.arg)), ?_⟩
    apply Subtype.ext
    change (‖z.val‖ : ℂ) * (e (e.symm (Circle.exp z.val.arg)) : ℂ) = z.val
    rw [e.apply_symm_apply, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨q, hc.isClosedMap.isQuotientMap hc hs, ?_, ?_⟩
  · intro r θ
    change ((r : ℝ) : ℂ) * (AddCircle.homeomorphCircle hβ.ne' (θ : AddCircle β) : ℂ) = _
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  · intro r s u v
    constructor
    · intro h
      have h' : f (r, u) = f (s, v) := congrArg Subtype.val h
      have hrs : r = s := Subtype.ext ((hf (r, u)).symm.trans
        ((congrArg norm h').trans (hf (s, v))))
      subst s
      refine ⟨rfl, or_iff_not_imp_left.mpr fun hr => ?_⟩
      have hn : (r : ℝ) ≠ 0 := fun hzero => hr (Subtype.ext hzero)
      have hz : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
      exact e.injective (Subtype.ext (mul_left_cancel₀ hz h'))
    · rintro ⟨rfl, h | rfl⟩
      · subst r
        apply Subtype.ext
        simp [q, f]
      · rfl
-- END READER polar_disk

-- BEGIN READER sector_rays
/-- After correcting the period of k equal sectors, every j-th ray has the
direction of the j-th k-th root of unity, independently of the sector angle. -/
theorem sector_rays (k : ℕ) (hk : 0 < k) (α : ℝ) (hα : 0 < α) (j : ℕ) :
    AddCircle.toCircle ((j * α : ℝ) : AddCircle ((k : ℝ) * α)) =
      Circle.exp (2 * π * j / k) := by
  rw [AddCircle.toCircle_apply_mk]
  congr 1
  have h : (k : ℝ) ≠ 0 := by positivity
  field_simp
-- END READER sector_rays

end RicciFlow.Topology.ConeDisk
