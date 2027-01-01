/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Lie.Character
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Codimension-one decompositions of solvable Lie algebras

A nontrivial solvable Lie algebra has a nonzero character. Its kernel is an
actual ideal, and a normalized complementary vector exhibits the algebra as
a semidirect sum with the scalar line. These are algebraic constructions;
no integrating Lie group or integration of automorphisms is assumed here.
-/

noncomputable section

namespace LieAlgebra
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A nontrivial solvable Lie algebra admits a normalized nonzero character.
Finite dimension and characteristic zero are not needed for this step. -/
theorem exists_character_apply_eq_one [IsSolvable L] [Nontrivial L] :
    ∃ (χ : LieCharacter K L) (z : L), χ z = 1 := by
  obtain ⟨f, hf, hD⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (p := (derivedSeries K L 1).toSubmodule)
    (by
      apply lt_top_iff_ne_top.mpr
      intro ht
      apply (derivedSeries_lt_top_of_solvable K L).ne
      ext x
      change x ∈ (derivedSeries K L 1).toSubmodule ↔ x ∈ (⊤ : LieIdeal K L)
      rw [ht]
      simp) inferInstance
  have hkill (x y : L) : f ⁅x, y⁆ = 0 := by
    have hxy : ⁅x, y⁆ ∈ (derivedSeries K L 1).toSubmodule :=
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
    have hm : f ⁅x, y⁆ ∈ (⊥ : Submodule K K) := hD ▸ Submodule.mem_map_of_mem hxy
    exact hm
  let χ : LieCharacter K L :=
    { f with
      map_lie' := by
        intro x y
        change f ⁅x, y⁆ = f x * f y - f y * f x
        rw [hkill, mul_comm, sub_self] }
  obtain ⟨z, hz⟩ := LinearMap.surjective hf 1
  exact ⟨χ, z, hz⟩

/-- The restricted adjoint of an arbitrary element acts as a derivation of an
actual ideal. The vector need not belong to the ideal. -/
def idealAdjointDerivation (J : LieIdeal K L) (z : L) : LieDerivation K J J where
  __ := LieModule.toEnd K L J z
  leibniz' x y := by
    apply Subtype.ext
    change ⁅z, ⁅x.val, y.val⁆⁆ = ⁅x.val, ⁅z, y.val⁆⁆ - ⁅y.val, ⁅z, x.val⁆⁆
    rw [leibniz_lie, ← lie_skew y.val ⁅z, x.val⁆, sub_neg_eq_add, add_comm]

@[simp] theorem idealAdjointDerivation_apply (J : LieIdeal K L) (z : L) (x : J) :
    (idealAdjointDerivation J z x).val = ⁅z, x.val⁆ := rfl

/-- A single derivation defines an action of the abelian scalar Lie algebra. -/
def scalarDerivationAction {M : Type*} [LieRing M] [LieAlgebra K M]
    (D : LieDerivation K M M) : K →ₗ⁅K⁆ LieDerivation K M M where
  __ := LinearMap.toSpanSingleton K _ D
  map_lie' := by
    intro s t
    change (s * t - t * s) • D = ⁅s • D, t • D⁆
    simp only [mul_comm, sub_self, zero_smul, smul_lie, lie_smul, lie_self, smul_zero]

@[simp] theorem scalarDerivationAction_apply {M : Type*} [LieRing M] [LieAlgebra K M]
    (D : LieDerivation K M M) (t : K) : scalarDerivationAction D t = t • D := rfl

/-- The character kernel together with a normalized complementary vector gives
an explicit semidirect-sum presentation of the original Lie algebra. -/
def characterSemidirectEquiv (χ : LieCharacter K L) (z : L) (hz : χ z = 1) :
    (χ.ker ⋊⁅scalarDerivationAction (idealAdjointDerivation χ.ker z)⁆ K) ≃ₗ⁅K⁆ L where
  toFun p := p.left.val + p.right • z
  invFun x := ⟨⟨x - χ x • z, by simp [LieHom.mem_ker, hz]⟩, χ x⟩
  left_inv p := by
    have hp : χ p.left.val = 0 := p.left.property
    apply LieAlgebra.SemiDirectSum.ext
    · apply Subtype.ext
      simp only [map_add, map_smul, hz, smul_eq_mul, mul_one, hp,
        zero_add, add_sub_cancel_right]
    · simp only [map_add, map_smul, hz, smul_eq_mul, mul_one,
        hp, zero_add]
  right_inv x := sub_add_cancel x (χ x • z)
  map_add' p q := by
    change p.left.val + q.left.val + (p.right + q.right) • z = _
    rw [add_smul]
    abel
  map_smul' t p := by
    change t • p.left.val + (t * p.right) • z = t • (p.left.val + p.right • z)
    rw [smul_add, mul_smul]
  map_lie' := by
    intro p q
    change ⁅p.left.val, q.left.val⁆ + p.right • ⁅z, q.left.val⁆ -
      q.right • ⁅z, p.left.val⁆ + ⁅p.right, q.right⁆ • z =
      ⁅p.left.val + p.right • z, q.left.val + q.right • z⁆
    simp only [Ring.lie_def, mul_comm, sub_self, zero_smul, add_zero, add_lie, lie_add,
      smul_lie, lie_smul, lie_self, smul_zero, add_zero]
    rw [← lie_skew z p.left.val, smul_neg]
    abel

@[simp] theorem characterSemidirectEquiv_apply (χ : LieCharacter K L) (z : L) (hz : χ z = 1)
    (p : χ.ker ⋊⁅scalarDerivationAction (idealAdjointDerivation χ.ker z)⁆ K) :
    characterSemidirectEquiv χ z hz p = p.left.val + p.right • z := rfl

/-- The kernel in the semidirect decomposition has exactly one less dimension. -/
theorem finrank_ker_character_add_one [FiniteDimensional K L]
    (χ : LieCharacter K L) {z : L} (hz : χ z = 1) :
    Module.finrank K χ.ker + 1 = Module.finrank K L := by
  have hχ : χ.toLinearMap ≠ 0 := by
    intro h
    have he := congrArg (fun f : L →ₗ[K] K => f z) h
    exact one_ne_zero (hz.symm.trans he)
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hχ

/-- On a nilpotent Lie algebra, the adjoint derivation restricted to any ideal
is nilpotent as an actual linear endomorphism. -/
theorem isNilpotent_idealAdjointDerivation [LieRing.IsNilpotent L]
    (J : LieIdeal K L) (z : L) :
    _root_.IsNilpotent (idealAdjointDerivation J z).toLinearMap := by
  have : LieModule.IsNilpotent L (⊤ : LieSubmodule K L L) :=
    (LieModule.isNilpotent_of_top_iff' (R := K)).mpr inferInstance
  have : LieModule.IsNilpotent L J :=
    LieModule.isNilpotent_of_le K L L J ⊤ le_top
  exact LieModule.isNilpotent_toEnd_of_isNilpotent K L J z

/-- A nontrivial finite-dimensional nilpotent Lie algebra has a codimension-one
character kernel and a nilpotent restricted adjoint for its complementary line.
The explicit isomorphism is `characterSemidirectEquiv χ z hz`. -/
theorem exists_nilpotent_codimensionOne [FiniteDimensional K L]
    [LieRing.IsNilpotent L] [Nontrivial L] :
    ∃ (χ : LieCharacter K L) (z : L), χ z = 1 ∧
      Module.finrank K χ.ker + 1 = Module.finrank K L ∧
      _root_.IsNilpotent (idealAdjointDerivation χ.ker z).toLinearMap := by
  obtain ⟨χ, z, hz⟩ := exists_character_apply_eq_one (K := K) (L := L)
  exact ⟨χ, z, hz, finrank_ker_character_add_one χ hz,
    isNilpotent_idealAdjointDerivation χ.ker z⟩

end LieAlgebra
