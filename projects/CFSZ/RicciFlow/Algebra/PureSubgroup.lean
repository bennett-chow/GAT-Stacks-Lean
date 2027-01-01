/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Group.Prod

/-!
# Purity and splitting for finitely generated abelian quotients

The corrected CFSZ argument uses every positive modulus, rather than only prime moduli.
This file isolates its algebraic splitting step from the homological producer of purity.
-/

open scoped DirectSum

namespace AddSubgroup

variable {A : Type*} [AddCommGroup A]

/-- Divisibility in the ambient group lifts inside the subgroup, for every positive modulus. -/
def IsPure (K : AddSubgroup A) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a : A, n • a ∈ K → ∃ k : K, n • (k : A) = n • a

end AddSubgroup

namespace AddMonoidHom

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A torsion element has a lift with the same annihilating modulus when the kernel is pure. -/
theorem exists_lift_nsmul_eq_zero (f : A →+ B) (hf : Function.Surjective f)
    (hpure : f.ker.IsPure) (n : ℕ) (b : B) (hb : n • b = 0) :
    ∃ a : A, f a = b ∧ n • a = 0 := by
  obtain ⟨a, ha⟩ := hf b
  by_cases hn : n = 0
  · exact ⟨a, ha, by simp [hn]⟩
  have hna : n • a ∈ f.ker := by simp [ha, hb]
  obtain ⟨k, hk⟩ := hpure n (Nat.pos_of_ne_zero hn) a hna
  refine ⟨a - k, ?_, ?_⟩
  · rw [map_sub, show f k = 0 from k.property, sub_zero, ha]
  · rw [nsmul_sub, hk, sub_self]

/-- Lift a homomorphism out of any finite cyclic group through a pure-kernel surjection. -/
theorem exists_zmod_lift_of_pure_kernel (f : A →+ B) (hf : Function.Surjective f)
    (hpure : f.ker.IsPure) (n : ℕ) (g : ZMod n →+ B) :
    ∃ h : ZMod n →+ A, f.comp h = g := by
  have hg : n • g 1 = 0 := by rw [← map_nsmul]; simp
  obtain ⟨a, ha, hna⟩ := f.exists_lift_nsmul_eq_zero hf hpure n (g 1) hg
  let h := ZMod.lift n ⟨zmultiplesHom A a, by simpa using hna⟩
  refine ⟨h, ?_⟩
  ext x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  change f (h (z : ZMod n)) = g (z : ZMod n)
  rw [show h (z : ZMod n) = z • a from ZMod.lift_coe n _ z]
  rw [map_zsmul, ha]
  simpa using (map_zsmul g z (1 : ZMod n)).symm

/-- Every surjection with pure kernel onto a finitely generated abelian group splits. -/
theorem exists_rightInverse_of_pure_kernel [AddGroup.FG B]
    (f : A →+ B) (hf : Function.Surjective f) (hpure : f.ker.IsPure) :
    ∃ s : B →+ A, f.comp s = AddMonoidHom.id B := by
  classical
  obtain ⟨r, ι, hι, p, _hp, e, ⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod B
  let F := Fin r →₀ ℤ
  let T := ⨁ i : ι, ZMod (p i ^ e i)
  let gF : F →+ B := E.symm.toAddMonoidHom.comp (AddMonoidHom.inl F T)
  let gT : T →+ B := E.symm.toAddMonoidHom.comp (AddMonoidHom.inr F T)
  choose a ha using fun j : Fin r => hf (gF (Finsupp.single j 1))
  let sF : F →+ A := (Finsupp.linearCombination ℤ a).toAddMonoidHom
  have hsF : f.comp sF = gF := by
    apply Finsupp.addHom_ext
    intro j z
    change f (Finsupp.linearCombination ℤ a (Finsupp.single j z)) = gF _
    rw [Finsupp.linearCombination_single, map_zsmul, ha]
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
      (map_zsmul gF z (Finsupp.single j 1)).symm
  have ht : ∀ i : ι, ∃ h : ZMod (p i ^ e i) →+ A,
      f.comp h = gT.comp (DirectSum.of (fun j => ZMod (p j ^ e j)) i) := by
    intro i
    exact f.exists_zmod_lift_of_pure_kernel hf hpure _ _
  choose s hs using ht
  let sT : T →+ A := DirectSum.toAddMonoid s
  have hsT : f.comp sT = gT := by
    apply DirectSum.addHom_ext
    intro i z
    simpa only [comp_apply, sT, DirectSum.toAddMonoid_of] using congrArg (fun h => h z) (hs i)
  refine ⟨(sF.coprod sT).comp E.toAddMonoidHom, ?_⟩
  ext b
  change f (sF (E b).1 + sT (E b).2) = b
  rw [map_add, ← comp_apply f sF, hsF, ← comp_apply f sT, hsT]
  change E.symm ((E b).1, 0) + E.symm (0, (E b).2) = b
  rw [← map_add]
  simp

end AddMonoidHom
