/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Noetherian

/-! # A Weil divisor from prescribed prime coefficients

The coefficients can be nonzero only on the support of a given algebraic
cycle and a finite family of additional points. This is locally finite,
even without compactness of the scheme.
-/

open AlgebraicGeometry

namespace MMPCheck.Projective

variable {M : Scheme.{0}}

/-- A Weil divisor has zero coefficient away from the codimension-one points. -/
theorem weil_off_prime {D : AlgebraicCycle M ℤ} (h : D.IsWeilDivisor) {x : M}
    (hx : Order.coheight x ≠ 1) : D x = 0 := by
  by_contra hn
  exact hx (h.coheight_eq_one hn)

/-- Extend the prescribed prime coefficients by zero in all other codimensions. -/
theorem prime_cycle [IsIntegral M] [IsLocallyNoetherian M] (v : M → ℤ)
    (P : AlgebraicCycle M ℤ) {δ : Type*} [Finite δ] (z : δ → M)
    (hs : ∀ y : M, Order.coheight y = 1 → y ∉ Set.range z → P y = 0 → v y = 0) :
    ∃! D : AlgebraicCycle M ℤ, D.IsWeilDivisor ∧
      ∀ y : M, Order.coheight y = 1 → D y = v y := by
  classical
  let f := fun y : M => if Order.coheight y = 1 then v y else 0
  have hoff (x : M) (hx : Order.coheight x ≠ 1) : f x = 0 := ite_eq_right hx
  let D : AlgebraicCycle M ℤ := ⟨f, Set.subset_univ _, fun x hx => by
    obtain ⟨U, hU, hfin⟩ := P.supportLocallyFiniteWithinDomain x hx
    refine ⟨U, hU, (hfin.union (Set.finite_range z)).subset ?_⟩
    rintro y ⟨hy, hn⟩
    by_cases hz : y ∈ Set.range z
    · exact Or.inr hz
    refine Or.inl ⟨hy, ?_⟩
    intro hp
    apply hn
    by_cases h : Order.coheight y = 1
    · exact (ite_eq_left h).trans (hs y h hz hp)
    exact hoff y h⟩
  have hD : D.IsWeilDivisor := by
    intro y hy
    change Order.coheight y = 1
    by_contra hn
    exact hy (hoff y hn)
  have hval (y : M) (hy : Order.coheight y = 1) : D y = v y := ite_eq_left hy
  refine ⟨D, ⟨hD, hval⟩, ?_⟩
  intro E hE
  ext y
  by_cases hy : Order.coheight y = 1
  · exact (hE.2 y hy).trans (hval y hy).symm
  exact (weil_off_prime hE.1 hy).trans (weil_off_prime hD hy).symm

end MMPCheck.Projective
