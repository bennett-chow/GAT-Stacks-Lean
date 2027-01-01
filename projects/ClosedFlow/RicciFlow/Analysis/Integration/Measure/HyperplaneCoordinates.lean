/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Orthogonal coordinates for a nonzero linear defining function -/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Integration.Measure

/-- A nonzero scalar functional is a positive multiple of the first coordinate
in an actual linear Euclidean isometry. The factor is exactly its operator norm. -/
theorem exists_orthogonal_coordinates_for_functional {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ∀ x, L x = ‖L‖ * (Q x) 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let u : E := ‖L‖⁻¹ • (InnerProductSpace.toDual ℝ E).symm L
  have hpos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      (InnerProductSpace.toDual ℝ E).symm.norm_map, inv_mul_cancel₀ hpos.ne']
  let v : Fin (n + 1) → E := fun _ => u
  have hv : Orthonormal ℝ (({0} : Set (Fin (n + 1))).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := mem_singleton_iff.mp i.property
    have hj : j.val = 0 := mem_singleton_iff.mp j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    simp [Set.domRestrict, v, hu]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [E])
  have hb0 : b 0 = u := hb 0 (by simp)
  refine ⟨b.repr, ?_⟩
  intro x
  rw [OrthonormalBasis.repr_apply_apply, hb0]
  dsimp only [u]
  rw [inner_smul_left, InnerProductSpace.toDual_symm_apply]
  simp only [starRingEnd_apply, star_trivial]
  field_simp

end RicciFlow.Analysis.Integration.Measure
