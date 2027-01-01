/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! # QuotientGroup constructions for finite effective actions -/

namespace QuotientGroup

/-- Summing a function pulled back from a finite quotient counts every coset
exactly as many times as the cardinality of the kernel subgroup. -/
theorem sum_quotient {G A : Type*} [Group G] [AddCommMonoid A]
    [Fintype G] (K : Subgroup G) [K.Normal] [Fintype (G ⧸ K)] [Fintype K]
    (f : G ⧸ K → A) :
    ∑ g : G, f (QuotientGroup.mk' K g) = Fintype.card K • ∑ q : G ⧸ K, f q := by
  classical
  have hfiber (q : G ⧸ K) :
      Fintype.card {g : G // QuotientGroup.mk' K g = q} = Fintype.card K := by
    let e : {g : G // QuotientGroup.mk' K g = q} ≃
        (QuotientGroup.mk' K) ⁻¹' {q} :=
      Equiv.subtypeEquivRight fun _ => by simp
    exact Fintype.card_congr (e.trans
      ((MonoidHom.fiberEquivKerOfSurjective (QuotientGroup.mk'_surjective K) q).trans
        (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).toEquiv))
  rw [← Fintype.sum_fiberwise' (QuotientGroup.mk' K) f]
  simp_rw [Finset.sum_const, Finset.card_univ, hfiber]
  exact Finset.smul_sum.symm

end QuotientGroup
