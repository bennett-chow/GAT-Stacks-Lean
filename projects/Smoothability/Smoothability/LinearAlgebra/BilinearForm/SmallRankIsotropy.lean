/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.SmallRankClassification

/-! # Primitive isotropy for indefinite perfect integral forms of small rank -/

public section

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M]

/-- A unit diagonal which takes both signs has a primitive isotropic vector. -/
theorem HasUnitDiagonalization.exists_primitive_isotropic
    {B : LinearMap.BilinForm ℤ M} (hB : B.HasUnitDiagonalization)
    (hpos : ∃ x : M, 0 < B x x) (hneg : ∃ x : M, B x x < 0) :
    ∃ e : M, TauCeti.IsPrimitive e ∧ B e e = 0 := by
  classical
  obtain ⟨n, d, hd, ⟨e⟩⟩ := hB
  have hp : ∃ i, d i = 1 := by
    by_contra! h
    obtain ⟨x, hx⟩ := hpos
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
    have hy : 0 < integralDiagonal d y y := by
      simpa only [IsometryEquiv.coe_toLinearEquiv, e.map_app] using hx
    have hn : integralDiagonal d y y ≤ 0 := by
      rw [integralDiagonal_apply]
      apply Finset.sum_nonpos
      intro i _
      have hi : d i = -1 := (Int.isUnit_iff.mp (hd i)).resolve_left (h i)
      rw [hi]
      nlinarith [sq_nonneg (y i)]
    omega
  have hn : ∃ j, d j = -1 := by
    by_contra! h
    obtain ⟨x, hx⟩ := hneg
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
    have hy : integralDiagonal d y y < 0 := by
      simpa only [IsometryEquiv.coe_toLinearEquiv, e.map_app] using hx
    have hp : 0 ≤ integralDiagonal d y y := by
      rw [integralDiagonal_apply]
      apply Finset.sum_nonneg
      intro i _
      have hi : d i = 1 := (Int.isUnit_iff.mp (hd i)).resolve_right (h i)
      rw [hi]
      nlinarith [sq_nonneg (y i)]
    omega
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hn
  have hij : i ≠ j := by intro h; subst j; omega
  let v : Fin n → ℤ := Pi.single i 1 + Pi.single j 1
  have hv : TauCeti.IsPrimitive v := by
    apply TauCeti.isPrimitive_def.mpr
    exact ⟨LinearMap.proj i, by simp [v, hij]⟩
  refine ⟨e v, ?_, ?_⟩
  · change TauCeti.IsPrimitive (e.toLinearEquiv v)
    exact e.toLinearEquiv.isPrimitive_iff.mpr hv
  · rw [e.map_app, integralDiagonal_apply]
    calc
      _ = ∑ k : Fin n, ((if k = i then d i else 0) +
          (if k = j then d j else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hki : k = i
        · subst k
          simp [v, hij]
        by_cases hkj : k = j
        · subst k
          simp [v, Ne.symm hij]
        simp [v, hki, hkj]
      _ = 0 := by simp [Finset.sum_add_distrib, hi, hj]

/-- An indefinite symmetric perfect integral form of rank at most four has a primitive
isotropic vector. Indefiniteness is expressed intrinsically by the two represented signs. -/
theorem exists_primitive_isotropic_of_rank_le_four
    [Module.Free ℤ M] [Module.Finite ℤ M]
    (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) [B.IsPerfPair]
    (hpos : ∃ x : M, 0 < B x x) (hneg : ∃ x : M, B x x < 0)
    (h4 : Module.finrank ℤ M ≤ 4) :
    ∃ e : M, TauCeti.IsPrimitive e ∧ B e e = 0 := by
  by_cases heven : ∀ x : M, Even (B x x)
  · have hd : 0 < Module.finrank ℤ M := by
      by_contra h
      let : Subsingleton M := (Module.finrank_zero_iff (R := ℤ)).mp (by omega)
      obtain ⟨x, hx⟩ := hpos
      rw [show x = 0 from Subsingleton.elim _ _] at hx
      simp at hx
    obtain ⟨x, hx, hxx⟩ := B.exists_ne_zero_self_zero_or_unit hB hd h4
    have hx0 : B x x = 0 := by
      rcases hxx with h | h | h
      · exact h
      · have hh := heven x
        norm_num [h] at hh
      · have hh := heven x
        norm_num [h] at hh
    obtain ⟨_, e, _, he, _, hee⟩ := B.exists_primitive_isotropic_factor hx hx0
    exact ⟨e, he, hee⟩
  · have hodd : ∃ x : M, Odd (B x x) := by
      push Not at heven
      obtain ⟨x, hx⟩ := heven
      exact ⟨x, Int.not_even_iff_odd.mp hx⟩
    exact (B.hasUnitDiagonalization_of_odd_rank_le_four hB hodd h4).exists_primitive_isotropic
      hpos hneg

end LinearMap.BilinForm
