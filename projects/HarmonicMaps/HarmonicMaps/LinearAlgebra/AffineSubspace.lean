/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Homotheties preserve linear direction planes

A nonzero scalar homothety about the origin maps the affine subspace attached
to a linear submodule onto itself. This shared algebraic fact is used by both
the annular localization and the full-carrier refinement.
-/

section
namespace Submodule

/-- A nonzero homothety about zero preserves the affine subspace of a submodule. -/
theorem toAffineSubspace_map_homothety_zero
    {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (P : Submodule 𝕜 E) {r : 𝕜} (hr : r ≠ 0) :
    P.toAffineSubspace.map (AffineMap.homothety (0 : E) r) = P.toAffineSubspace := by
  apply SetLike.coe_injective
  change (AffineMap.homothety (0 : E) r) '' (P : Set E) = (P : Set E)
  ext x
  simp only [Set.mem_image, AffineMap.homothety_apply, vsub_eq_sub, sub_zero,
    vadd_eq_add, add_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact P.smul_mem r hy
  · intro hx
    refine ⟨r⁻¹ • x, P.smul_mem r⁻¹ hx, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

end Submodule

end
