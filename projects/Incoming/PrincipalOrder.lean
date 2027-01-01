/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of rational top forms in the Chow–Lu incoming proof.
-/
import CanonicalOrder
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! # A principal change of rational volume at a prime divisor

The order of the canonical divisor is the negative minimum of the orders
of the nonzero minors. Multiplying the rational form by a divides every
minor by a. Translate the set of orders only after proving that it is
nonempty and bounded below.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace MMPCheck.Projective

variable {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] {ι : Type*}

private lemma ord_one_at (x : M) (hx : Order.coheight x = 1) :
    Scheme.ord (1 : M.functionField) x = 0 :=
  (Scheme.ord_eq_iff hx one_ne_zero).mpr (map_one _)

/-- A Cartier equation for the ℓ-th power acquires ℓ times the order of a. -/
theorem ord_principal_multiple (x : M) (hx : Order.coheight x = 1)
    {a d : M.functionField} (ha : a ≠ 0) (hd : d ≠ 0) (ℓ : ℕ) :
    Scheme.ord (a ^ ℓ * d) x = (ℓ : ℤ) * Scheme.ord a x + Scheme.ord d x := by
  rw [Scheme.ord_mul (pow_ne_zero ℓ ha) hd]
  congr 1
  induction ℓ with
  | zero => simp [ord_one_at x hx]
  | succ ℓ ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero ℓ ha) ha, ih, Nat.cast_succ, add_mul, one_mul]

/-- At a prime divisor, a nonzero principal lattice suffices to compute the
change of canonical order. The specified generator need not itself be a minor. -/
theorem canonical_order_principal (x : M) (hx : Order.coheight x = 1)
    (δ : (ι → M.presheaf.stalk x) → M.functionField)
    {g : M.functionField} (hg : g ≠ 0)
    (span : Submodule.span (M.presheaf.stalk x) (Set.range δ) =
      Submodule.span (M.presheaf.stalk x) {g})
    {a : M.functionField} (ha : a ≠ 0) :
    canonicalOrderAt x (fun u => a⁻¹ * δ u) =
      Scheme.ord a x + canonicalOrderAt x δ := by
  let R := M.presheaf.stalk x
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
  let S : Set ℤ := {n | ∃ u, δ u ≠ 0 ∧ Scheme.ord (δ u) x = n}
  have ne : S.Nonempty := by
    by_contra hempty
    have hbot : Submodule.span R (Set.range δ) = ⊥ := by
      apply Submodule.span_eq_bot.mpr
      rintro _ ⟨u, rfl⟩
      by_contra hu
      exact hempty ⟨_, u, hu, rfl⟩
    have hmem : g ∈ Submodule.span R (Set.range δ) := by
      rw [span]
      exact Submodule.subset_span (Set.mem_singleton g)
    rw [hbot] at hmem
    exact hg (by simpa using hmem)
  have bd : BddBelow S := by
    refine ⟨Scheme.ord g x, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hu' : δ u ∈ Submodule.span R {g} := by
      rw [← span]
      exact Submodule.subset_span (Set.mem_range_self u)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu'
    have hn : c ≠ 0 := by
      rintro rfl
      exact hu (hc.symm.trans (zero_smul _ _))
    apply (Scheme.ord_le_ord_iff hx hx hg hu).mpr
    rw [← hc]
    exact Ring.ordFrac_le_smul (R := R) c (by simpa using hn) g
  let τ := OrderIso.addLeft (Scheme.ord a⁻¹ x)
  have image : {n : ℤ | ∃ u, a⁻¹ * δ u ≠ 0 ∧ Scheme.ord (a⁻¹ * δ u) x = n} =
      τ '' S := by
    ext n
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h := right_ne_zero_of_mul hu
      exact ⟨_, ⟨u, h, rfl⟩, (Scheme.ord_mul (inv_ne_zero ha) h).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, mul_ne_zero (inv_ne_zero ha) hu, Scheme.ord_mul (inv_ne_zero ha) hu⟩
  have hsum : Scheme.ord a⁻¹ x + Scheme.ord a x = 0 := by
    rw [← Scheme.ord_mul (inv_ne_zero ha) ha, inv_mul_cancel₀ ha, ord_one_at x hx]
  unfold canonicalOrderAt
  rw [image, ← τ.map_csInf' ne bd]
  change -(Scheme.ord a⁻¹ x + sInf S) = Scheme.ord a x + -sInf S
  rw [neg_add, eq_neg_of_add_eq_zero_left hsum, neg_neg]

end MMPCheck.Projective
end
