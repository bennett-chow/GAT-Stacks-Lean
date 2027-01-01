/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A basis with prescribed top wedge

The determinant in any basis gives a coordinate on the top exterior power.
Scale the first basis vector by the coordinate of the prescribed element.
-/

namespace MMPCheck.Projective

/-- Choose the differential basis so its wedge is the given nonzero top form. -/
theorem top_frame {K F : Type*} [Field K] [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] {n : ℕ} (hd : Module.finrank K F = n + 2)
    (ω : ⋀[K]^(n + 2) F) (hω : ω ≠ 0) :
    ∃ Q : Module.Basis (Fin (n + 2)) K F, exteriorPower.ιMulti K (n + 2) Q = ω := by
  let B := Module.finBasisOfFinrankEq K F hd
  let D : (⋀[K]^(n + 2) F) →ₗ[K] K := exteriorPower.alternatingMapLinearEquiv B.det
  have hcoord (v : Fin (n + 2) → F) : D (exteriorPower.ιMulti K (n + 2) v) = B.det v :=
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti B.det v
  have hdim : Module.finrank K (⋀[K]^(n + 2) F) = Module.finrank K K := by
    rw [exteriorPower.finrank_eq, hd, Nat.choose_self, Module.finrank_self]
  have hinj : Function.Injective D := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
    intro c
    refine ⟨c • exteriorPower.ιMulti K (n + 2) B, ?_⟩
    rw [map_smul, hcoord, B.det_self, smul_eq_mul, mul_one]
  have hn : D ω ≠ 0 := (map_ne_zero_iff D hinj).mpr hω
  let w := fun i : Fin (n + 2) => if i = 0 then D ω else 1
  have hw (i : Fin (n + 2)) : IsUnit (w i) := by
    unfold w
    split
    · exact isUnit_iff_ne_zero.mpr hn
    exact isUnit_one
  refine ⟨B.isUnitSMul hw, hinj ?_⟩
  rw [hcoord, B.det_isUnitSMul hw]
  simp [w]

end MMPCheck.Projective
