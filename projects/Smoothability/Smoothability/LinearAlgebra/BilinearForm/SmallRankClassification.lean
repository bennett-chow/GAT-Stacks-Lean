/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.SmallRank
public import Smoothability.LinearAlgebra.BilinearForm.IntegralNormalForms

/-!
# Integral classification in rank at most four

Even symmetric perfect pairings are hyperbolic sums; odd ones have unit diagonal
bases. Every splitting and every coordinate equivalence stays over the integers.
-/

public section

namespace LinearMap.BilinForm

universe u

private theorem even_small_rank_aux (n : ℕ) :
    ∀ {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
      (B : LinearMap.BilinForm ℤ M) (_hB : B.IsSymm) [B.IsPerfPair],
      (∀ x : M, Even (B x x)) → Module.finrank ℤ M = n → n ≤ 4 →
      B.IsIntegrallyHyperbolic := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ B hB _ heven hr h4
    by_cases hn : n = 0
    · let : Subsingleton M := (Module.finrank_zero_iff (R := ℤ)).mp (hr.trans hn)
      exact isIntegrallyHyperbolic_of_subsingleton B
    have hpos : 0 < Module.finrank ℤ M := by omega
    obtain ⟨x, hx, hxx⟩ := B.exists_ne_zero_self_zero_or_unit hB hpos (by omega)
    have hx0 : B x x = 0 := by
      rcases hxx with h | h | h
      · exact h
      · have he := heven x
        norm_num [h] at he
      · have he := heven x
        norm_num [h] at he
    obtain ⟨_, e, _, he, _, hee⟩ := B.exists_primitive_isotropic_factor hx hx0
    obtain ⟨f, hef, hff⟩ := hB.exists_hyperbolic_partner_of_isPrimitive he hee heven
    let S := Submodule.span ℤ ({e, f} : Set M)
    let T := B.orthogonal S
    let C := B.restrict T
    let : Module.Free ℤ T := Submodule.free_of_isPrincipalIdealRing T
    let : Module.Finite ℤ T := inferInstance
    let : C.IsPerfPair := B.isPerfPair_orthogonal_of_isCompl hB S
      (hB.isCompl_span_pair_of_isotropic hee hef)
    have hCeven : ∀ y : T, Even (C y y) := fun y => heven y
    have hCs : C.IsSymm := hB.restrict T
    have hTrank : Module.finrank ℤ T + 2 = n :=
      (hB.finrank_orthogonal_span_pair_add_two hee hef).trans hr
    have hC := ih (Module.finrank ℤ T) (by omega) C hCs hCeven rfl (by omega)
    exact hC.plane_prod.of_isometry (hB.integralHyperbolicSplittingIsometry e f hee hff hef)

/-- Every even symmetric perfect integral form of rank at most four is a hyperbolic sum. -/
theorem isIntegrallyHyperbolic_of_even_rank_le_four
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) [B.IsPerfPair]
    (heven : ∀ x : M, Even (B x x)) (h4 : Module.finrank ℤ M ≤ 4) :
    B.IsIntegrallyHyperbolic :=
  even_small_rank_aux (Module.finrank ℤ M) B hB heven rfl h4

/-- In small rank an odd perfect form has a unit vector, regardless of its signature. -/
theorem exists_unit_self_of_odd_rank_le_four
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) [B.IsPerfPair]
    (hodd : ∃ x : M, Odd (B x x)) (h4 : Module.finrank ℤ M ≤ 4) :
    ∃ x : M, IsUnit (B x x) := by
  have hpos : 0 < Module.finrank ℤ M := by
    by_contra h
    let : Subsingleton M := (Module.finrank_zero_iff (R := ℤ)).mp (by omega)
    obtain ⟨x, hx⟩ := hodd
    rw [show x = 0 from Subsingleton.elim _ _] at hx
    simp at hx
  obtain ⟨x, hx, hxx⟩ := B.exists_ne_zero_self_zero_or_unit hB hpos h4
  rcases hxx with h | h | h
  · obtain ⟨_, e, _, he, _, hee⟩ := B.exists_primitive_isotropic_factor hx h
    obtain ⟨v, _, hv, _, _, _⟩ := hB.exists_orthogonal_unit_pair_of_isotropic he hee hodd
    exact ⟨v, hv ▸ isUnit_one⟩
  · exact ⟨x, h ▸ isUnit_one⟩
  · exact ⟨x, h ▸ isUnit_neg_one⟩

private theorem odd_small_rank_aux (n : ℕ) :
    ∀ {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
      (B : LinearMap.BilinForm ℤ M) (_hB : B.IsSymm) [B.IsPerfPair],
      (∃ x : M, Odd (B x x)) → Module.finrank ℤ M = n → n ≤ 4 →
      B.HasUnitDiagonalization := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ B hB _ hodd hr h4
    obtain ⟨x, hx⟩ := B.exists_unit_self_of_odd_rank_le_four hB hodd (by omega)
    let T := B.orthogonal (ℤ ∙ x)
    let C := B.restrict T
    let : Module.Free ℤ T := Submodule.free_of_isPrincipalIdealRing T
    let : Module.Finite ℤ T := inferInstance
    let : C.IsPerfPair := hB.isPerfPair_unitComplement x hx
    have hCs : C.IsSymm := hB.restrict T
    have hTrank : Module.finrank ℤ T + 1 = n :=
      (hB.finrank_unitComplement_add_one x hx).trans hr
    have hdiag : ((integralLine (B x x)).prod C).HasUnitDiagonalization := by
      by_cases hCeven : ∀ y : T, Even (C y y)
      · have hC := C.isIntegrallyHyperbolic_of_even_rank_le_four hCs hCeven (by omega)
        exact hC.line_prod_of_rank_le_three (by omega) _ hx
      · have hCodd : ∃ y : T, Odd (C y y) := by
          push Not at hCeven
          obtain ⟨y, hy⟩ := hCeven
          exact ⟨y, Int.not_even_iff_odd.mp hy⟩
        exact (ih (Module.finrank ℤ T) (by omega) C hCs hCodd rfl (by omega)).line_prod _ hx
    exact hdiag.of_isometry (hB.integralUnitSplittingIsometry x hx)

/-- Every odd symmetric perfect integral form of rank at most four has an integral unit diagonal. -/
theorem hasUnitDiagonalization_of_odd_rank_le_four
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) [B.IsPerfPair]
    (hodd : ∃ x : M, Odd (B x x)) (h4 : Module.finrank ℤ M ≤ 4) :
    B.HasUnitDiagonalization :=
  odd_small_rank_aux (Module.finrank ℤ M) B hB hodd rfl h4

/-- The complete small-rank alternative: an integral unit diagonal, or at most two
hyperbolic planes. The empty hyperbolic sum covers rank zero. -/
theorem integral_classification_of_rank_le_four
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) [B.IsPerfPair]
    (h4 : Module.finrank ℤ M ≤ 4) :
    B.HasUnitDiagonalization ∨
      ∃ n : ℕ, n ≤ 2 ∧ Nonempty ((integralHyperbolic n).IsometryEquiv B) := by
  by_cases heven : ∀ x : M, Even (B x x)
  · obtain ⟨n, ⟨e⟩⟩ := B.isIntegrallyHyperbolic_of_even_rank_le_four hB heven h4
    have hr : 2 * n = Module.finrank ℤ M := by
      simpa only [finrank_integralHyperbolic] using e.toLinearEquiv.finrank_eq
    exact Or.inr ⟨n, by omega, ⟨e⟩⟩
  · have hodd : ∃ x : M, Odd (B x x) := by
      push Not at heven
      obtain ⟨x, hx⟩ := heven
      exact ⟨x, Int.not_even_iff_odd.mp hx⟩
    exact Or.inl (B.hasUnitDiagonalization_of_odd_rank_le_four hB hodd h4)

/-- In rank at most four, even perfect integral forms have rank zero, two, or four. -/
theorem finrank_eq_zero_or_two_or_four_of_even
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) [B.IsPerfPair]
    (heven : ∀ x : M, Even (B x x)) (h4 : Module.finrank ℤ M ≤ 4) :
    Module.finrank ℤ M = 0 ∨ Module.finrank ℤ M = 2 ∨ Module.finrank ℤ M = 4 := by
  obtain ⟨n, ⟨e⟩⟩ := B.isIntegrallyHyperbolic_of_even_rank_le_four hB heven h4
  have hr : 2 * n = Module.finrank ℤ M := by
    simpa only [finrank_integralHyperbolic] using e.toLinearEquiv.finrank_eq
  omega

end LinearMap.BilinForm
