/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralCharacter
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralCenter

/-! # A concrete involution reversing the cubic character of the Hurwitz units

The coordinate map `(a,b,c,d) ↦ (a,c,b,-d)` is the Hamilton-algebra swap
isomorphism. Over the reals it is conjugation by `(i+j)/sqrt(2)`.
-/

open scoped Quaternion

namespace BinaryTetrahedral

local instance : DecidableEq ℍ[ℚ] := (Quaternion.equivProd ℚ).decidableEq

private def swapStarHom : ℍ[ℚ] →⋆* ℍ[ℚ] where
  toMonoidHom := (QuaternionAlgebra.swapEquiv (-1) (-1) : ℍ[ℚ] ≃ₐ[ℚ] ℍ[ℚ]).toMonoidHom
  map_star' q := by ext <;> simp [QuaternionAlgebra.swapEquiv]

private def unitReversal : unitary ℍ[ℚ] →* unitary ℍ[ℚ] :=
  (Unitary.map swapStarHom).toMonoidHom

private theorem reversal_closed (g : Group) : unitReversal g.val ∈ subgroup := by
  have h : ∀ i : Fin 24, ∃ j : Fin 24, unitReversal (unit i) = unit j := by decide +kernel
  obtain ⟨i, hi⟩ := g.property
  obtain ⟨j, hj⟩ := h i
  exact ⟨j, by rw [← hi]; exact hj.symm⟩

private def reversalMap : Group →* Group where
  toFun g := ⟨unitReversal g.val, reversal_closed g⟩
  map_one' := Subtype.ext (map_one unitReversal)
  map_mul' g h := Subtype.ext (map_mul unitReversal g.val h.val)

private theorem reversalMap_involutive : Function.Involutive reversalMap := by
  intro g
  apply Subtype.ext
  apply Subtype.ext
  change QuaternionAlgebra.swapEquiv (-1) (-1)
    (QuaternionAlgebra.swapEquiv (-1) (-1) (g.val : ℍ[ℚ])) = _
  exact (QuaternionAlgebra.swapEquiv (-1) (-1) : ℍ[ℚ] ≃ₐ[ℚ] ℍ[ℚ]).left_inv _

/-- The computable Hurwitz-unit automorphism swapping `i,j` and negating `k`. -/
def characterReversal : Group ≃* Group where
  toFun := reversalMap
  invFun := reversalMap
  left_inv := reversalMap_involutive
  right_inv := reversalMap_involutive
  map_mul' := map_mul reversalMap

/-- The automorphism acts on the original rational coordinates. -/
theorem characterReversal_coe (g : Group) :
    ((characterReversal g).val : ℍ[ℚ]) =
      ⟨(g.val : ℍ[ℚ]).re, (g.val : ℍ[ℚ]).imJ,
        (g.val : ℍ[ℚ]).imI, -(g.val : ℍ[ℚ]).imK⟩ := rfl

/-- Applying the concrete reversal twice fixes the actual group element. -/
theorem characterReversal_involutive (g : Group) : characterReversal (characterReversal g) = g :=
  reversalMap_involutive g

/-- The reversal exchanges the two nonzero fibers of the fixed cubic character. -/
theorem cubicCharacter_characterReversal (g : Group) :
    cubicCharacter (characterReversal g) = (cubicCharacter g)⁻¹ := by
  have h : ∀ g : Group, cubicCharacter (characterReversal g) = (cubicCharacter g)⁻¹ := by
    decide +kernel
  exact h g

/-- The negative identity is fixed by the concrete automorphism. -/
theorem characterReversal_centralSign : characterReversal centralSign = centralSign := by
  decide +kernel

/-- Real realization preserves the explicit coordinate permutation and sign. -/
theorem representation_characterReversal (g : Group) :
    (representation (characterReversal g) : ℍ) =
      ⟨(representation g : ℍ).re, (representation g : ℍ).imJ,
        (representation g : ℍ).imI, -(representation g : ℍ).imK⟩ := by
  rw [representation_coe, characterReversal_coe, representation_coe]
  ext <;> simp

end BinaryTetrahedral
