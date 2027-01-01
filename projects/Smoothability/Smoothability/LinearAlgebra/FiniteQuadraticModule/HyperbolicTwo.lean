/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.RankTwo.Basic
import Mathlib.Tactic.FinCases

/-!
# Isotropic subgroups of the four-element hyperbolic quadratic module

The dyadic hyperbolic module of exponent two has precisely three isotropic
subgroups: zero and its two coordinate axes. Its Lagrangians are exactly the
two axes. We use Tau Ceti's actual `ℚ/ℤ`-valued quadratic module, in the half-norm
convention, rather than replacing the discriminant quadratic map by a pairing.
-/

public section

namespace TauCeti.FiniteQuadraticModule

private theorem isotropic_axes_classification (H : AddSubgroup (ZMod 2 × ZMod 2))
    (hp : ∀ x ∈ H, x.1 * x.2 = 0) :
    H = ⊥ ∨ H = (⊤ : AddSubgroup (ZMod 2)).prod ⊥ ∨
      H = (⊥ : AddSubgroup (ZMod 2)).prod ⊤ := by
  have hn11 : (1, 1) ∉ H := by
    intro h
    have := hp (1, 1) h
    norm_num at this
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  by_cases h10 : (1, 0) ∈ H
  · have hn01 : (0, 1) ∉ H := by
      intro h01
      exact hn11 (by simpa using H.add_mem h10 h01)
    right; left
    ext ⟨a, b⟩
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
      simp [h10, hn01, hn11, ← Prod.zero_eq_mk, AddSubgroup.mem_prod]
  by_cases h01 : (0, 1) ∈ H
  · right; right
    ext ⟨a, b⟩
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
      simp [h10, h01, hn11, ← Prod.zero_eq_mk, AddSubgroup.mem_prod]
  · left
    ext ⟨a, b⟩
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
      simp [h10, h01, hn11, ← Prod.zero_eq_mk]

/-- The isotropic subgroups of the exponent-two hyperbolic quadratic module
are exactly zero and the two coordinate axes. -/
theorem isIsotropic_dyadicU_one_iff (H : AddSubgroup (dyadicU 1)) :
    (dyadicU 1).IsIsotropic H ↔ H = ⊥ ∨
      H = (⊤ : AddSubgroup (ZMod 2)).prod ⊥ ∨
      H = (⊥ : AddSubgroup (ZMod 2)).prod ⊤ := by
  constructor
  · intro hH
    exact isotropic_axes_classification H fun x hx => by
      have h := (isIsotropic_def _).mp hH x hx
      simpa only [dyadicU_quadratic, ZMod.toRatAddCircle_eq_zero] using h
  · rintro (rfl | rfl | rfl)
    · exact isIsotropic_bot _
    · exact (isLagrangian_dyadicU_top_prod_bot 1).isIsotropic _
    · apply (isIsotropic_def _).mpr
      intro x hx
      have hx0 : x.1 = 0 := (AddSubgroup.mem_prod.mp hx).1
      erw [dyadicU_quadratic, ZMod.toRatAddCircle_eq_zero]
      exact mul_eq_zero_of_left hx0 _

/-- The only quadratic Lagrangians are the two isotropic axes. The diagonal
order-two subgroup is excluded by its nonzero half-norm. -/
theorem isLagrangian_dyadicU_one_iff (H : AddSubgroup (dyadicU 1)) :
    (dyadicU 1).IsLagrangian H ↔
      H = (⊤ : AddSubgroup (ZMod 2)).prod ⊥ ∨
      H = (⊥ : AddSubgroup (ZMod 2)).prod ⊤ := by
  constructor
  · intro hH
    rcases (isIsotropic_dyadicU_one_iff H).mp (hH.isIsotropic _) with h | h | h
    · subst H
      have hc := FiniteBilinearModule.IsLagrangian.card_sq _
        (hH.toFiniteBilinearModule _) (isNondegenerate_dyadicU 1)
      have hc4 : Nat.card (dyadicU 1) = 4 := by
        change Nat.card (ZMod 2 × ZMod 2) = 4
        norm_num
      simp only [Nat.card_unique, one_pow, hc4] at hc
      norm_num at hc
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact isLagrangian_dyadicU_top_prod_bot 1
    · have hi := (isIsotropic_dyadicU_one_iff
        ((⊥ : AddSubgroup (ZMod 2)).prod ⊤)).mpr (Or.inr (Or.inr rfl))
      apply hi.isLagrangian_of_card_sq_eq _ (isNondegenerate_dyadicU 1)
      change Nat.card ((⊥ : AddSubgroup (ZMod 2)).prod (⊤ : AddSubgroup (ZMod 2))) ^ 2 =
        Nat.card (ZMod 2 × ZMod 2)
      rw [Nat.card_congr (AddSubgroup.prodEquiv (⊥ : AddSubgroup (ZMod 2))
        (⊤ : AddSubgroup (ZMod 2))).toEquiv]
      norm_num

end TauCeti.FiniteQuadraticModule
