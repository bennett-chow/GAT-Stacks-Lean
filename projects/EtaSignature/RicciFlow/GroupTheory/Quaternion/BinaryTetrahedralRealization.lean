/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedral
import RicciFlow.Algebra.Quaternion.RationalRealization

/-! # The actual binary tetrahedral representation by real unit quaternions -/

open scoped Quaternion

namespace BinaryTetrahedral

/-- The actual real quaternion representation of the 24 Hurwitz units. -/
noncomputable def representation : Group →* unitary ℍ :=
  Quaternion.unitaryRationalRealization.comp subgroup.subtype

/-- This is a faithful realization of the finite computational group. -/
theorem representation_injective : Function.Injective representation :=
  Quaternion.unitaryRationalRealization_injective.comp Subtype.val_injective

/-- Each actual quaternion is the coordinatewise real cast of its rational value. -/
theorem representation_coe (g : Group) :
    (representation g : ℍ) =
      ⟨((g.val : ℍ[ℚ]).re : ℝ), ((g.val : ℍ[ℚ]).imI : ℝ),
        ((g.val : ℍ[ℚ]).imJ : ℝ), ((g.val : ℍ[ℚ]).imK : ℝ)⟩ := rfl

/-- The image consists exactly of the 24 listed real Hurwitz units. -/
theorem mem_range_representation_iff (u : unitary ℍ) :
    u ∈ Set.range representation ↔
      ∃ i : Fin 24, (u : ℍ) = Quaternion.rationalRealization (coordinates i) := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨i, hi⟩ := (mem_subgroup_iff g.val).mp g.property
    refine ⟨i, ?_⟩
    change Quaternion.rationalRealization (g.val : ℍ[ℚ]) = _
    rw [hi]
  · rintro ⟨i, hi⟩
    refine ⟨⟨unit i, ⟨i, rfl⟩⟩, ?_⟩
    exact Subtype.ext hi.symm

end BinaryTetrahedral
