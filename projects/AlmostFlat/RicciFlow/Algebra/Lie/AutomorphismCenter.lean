/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Lie.Abelian

/-! # Central vectors from automorphisms commuting with adjoints

A surjective Lie homomorphism commuting with every adjoint differs from the
identity by a map into the Lie center. It suffices to check commutation on a Lie
generating set. This elementary fact lets a nonidentity central automorphism of
a nilpotent matrix group produce a nonzero Lie center, without taking a logarithm
of that automorphism.
-/

namespace LieAlgebra
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
attribute [local instance] LieRing.ofAssociativeRing

/-- Commutation with adjoints extends from generators to their Lie span. -/
theorem commute_ad_of_mem_lieSpan (f : Module.End R L) {A : Set L}
    (hA : ∀ x ∈ A, Commute f (ad R L x)) {x : L}
    (hx : x ∈ LieSubalgebra.lieSpan R L A) : Commute f (ad R L x) := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx => exact hA x hx
  | zero => simpa only [map_zero] using Commute.zero_right f
  | add x y hx hy ihx ihy => simpa only [map_add] using ihx.add_right ihy
  | smul r x hx ih => simpa only [map_smul] using ih.smul_right r
  | lie x y hx hy ihx ihy =>
    rw [LieHom.map_lie, Ring.lie_def]
    exact (ihx.mul_right ihy).sub_right (ihy.mul_right ihx)

/-- A surjective Lie homomorphism commuting with all adjoints differs from the
identity by a map into the center. -/
theorem sub_mem_center_of_surjective_lieHom_commute_ad (f : L →ₗ⁅R⁆ L)
    (hf : Function.Surjective f) (hc : ∀ x, Commute f.toLinearMap (ad R L x)) (x : L) :
    f x - x ∈ center R L := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  obtain ⟨z, rfl⟩ := hf y
  have hcomm : f ⁅x, z⁆ = ⁅x, f z⁆ := congrArg (fun a : Module.End R L => a z) (hc x).eq
  have hz : ⁅f x - x, f z⁆ = 0 := by
    rw [sub_lie, ← f.map_lie, hcomm, sub_self]
  rw [← lie_skew (f z) (f x - x), hz, neg_zero]

/-- A nonidentity automorphism commuting with adjoints of Lie generators forces
the Lie center to be nonzero. Neither dimension nor nilpotence is assumed. -/
theorem center_ne_bot_of_lieEquiv_ne_one_of_commute_ad_generators
    (e : L ≃ₗ⁅R⁆ L) (he : e ≠ 1) {A : Set L}
    (hgen : LieSubalgebra.lieSpan R L A = ⊤)
    (hA : ∀ x ∈ A, Commute e.toLinearEquiv.toLinearMap (ad R L x)) : center R L ≠ ⊥ := by
  intro hcenter
  apply he
  ext x
  have hc (y : L) : Commute e.toLieHom.toLinearMap (ad R L y) :=
    commute_ad_of_mem_lieSpan e.toLieHom.toLinearMap hA (hgen ▸ LieSubalgebra.mem_top y)
  have hm := sub_mem_center_of_surjective_lieHom_commute_ad e.toLieHom e.surjective hc x
  rw [hcenter, LieSubmodule.mem_bot] at hm
  exact sub_eq_zero.mp hm
end LieAlgebra
