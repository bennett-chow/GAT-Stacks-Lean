/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.RealAdapters

/-! # Intrinsic matrix defects under exact reparametrization of an action -/

namespace IndexTheory.SphericalCotangentDefect

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- Reindexing the same matrices by a group equivalence preserves the intrinsic
defect. No orientation change is made. -/
theorem cotangentDefect_comp_equiv {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (ρ : H →* (E4 ≃ₗᵢ[ℝ] E4)) (e : G ≃* H) :
    cotangentDefect (ρ.comp e.toMonoidHom) = cotangentDefect ρ := by
  unfold cotangentDefect
  rw [Fintype.card_congr e.toEquiv]
  congr 2
  rw [Finset.sum_erase_eq_sub (by simp), Finset.sum_erase_eq_sub (by simp)]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_one]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)

end IndexTheory.SphericalCotangentDefect
