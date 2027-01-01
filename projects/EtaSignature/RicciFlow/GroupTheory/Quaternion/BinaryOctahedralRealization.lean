/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedral
import RicciFlow.Algebra.Quaternion.ScalarMap
import RicciFlow.Algebra.QuadraticAlgebra.Realization
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Quaternion

/-! # The actual binary octahedral representation by real unit quaternions -/

open scoped Quaternion

namespace BinaryOctahedral

private noncomputable def coefficientHom : QuadraticAlgebra ℚ 2 0 →+* ℝ :=
  QuadraticAlgebra.realSqrtHom 2 (by norm_num)

private theorem coefficientHom_injective : Function.Injective coefficientHom := by
  let : Fact (¬ IsSquare (2 : ℚ)) := ⟨by
    rw [← irrational_sqrt_ratCast_iff_of_nonneg (by norm_num)]
    simpa only [Rat.cast_ofNat, Nat.cast_ofNat] using
      (Nat.Prime.irrational_sqrt (show Nat.Prime 2 by decide))⟩
  exact QuadraticAlgebra.realSqrtHom_injective 2 _

/-- The actual real quaternion representation of the 48 octahedral units. -/
noncomputable def representation : Group →* unitary ℍ :=
  (Quaternion.unitaryScalarMap coefficientHom).comp subgroup.subtype

/-- This is a faithful realization of the finite computational group. -/
theorem representation_injective : Function.Injective representation :=
  (Quaternion.unitaryScalarMap_injective coefficientHom coefficientHom_injective).comp
    Subtype.val_injective

/-- The actual representation is the prescribed coordinatewise real realization. -/
theorem representation_coe (g : Group) :
    (representation g : ℍ) = Quaternion.scalarMap
      (QuadraticAlgebra.realSqrtHom 2 (by norm_num))
      (g.val : ℍ[QuadraticAlgebra ℚ 2 0]) := rfl

/-- The image consists exactly of the 48 listed real octahedral units. -/
theorem mem_range_representation_iff (u : unitary ℍ) :
    u ∈ Set.range representation ↔
      ∃ i : Fin 48, (u : ℍ) = Quaternion.scalarMap
        (QuadraticAlgebra.realSqrtHom 2 (by norm_num)) (coordinates i) := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨i, hi⟩ := (mem_subgroup_iff g.val).mp g.property
    refine ⟨i, ?_⟩
    change Quaternion.scalarMap (QuadraticAlgebra.realSqrtHom 2 (by norm_num))
      (g.val : ℍ[QuadraticAlgebra ℚ 2 0]) = _
    rw [hi]
  · rintro ⟨i, hi⟩
    refine ⟨⟨unit i, ⟨i, rfl⟩⟩, ?_⟩
    exact Subtype.ext hi.symm

end BinaryOctahedral
