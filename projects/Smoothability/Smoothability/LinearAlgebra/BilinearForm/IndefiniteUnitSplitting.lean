/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.IntegralSplitting

/-! # Splitting one unit line while retaining an odd indefinite complement -/

public section

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M]

/-- A nonzero symmetric perfect integral module contains a vector of nonzero norm. -/
theorem exists_self_ne_zero_of_nontrivial [Nontrivial M]
    (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) [B.IsPerfPair] :
    ∃ x : M, B x x ≠ 0 := by
  by_contra! h
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  apply hx
  apply LinearMap.IsPerfPair.separatingLeft (p := B) inferInstance x
  intro y
  have hh := h (x + y)
  simp only [map_add, LinearMap.add_apply, h x, h y, hB.eq y x] at hh
  omega

/-- Given an orthogonal positive and negative unit pair in rank at least three,
one of the two unit lines can be split off while its complement stays odd and
indefinite. This is the rank-decreasing step used in odd indefinite classification. -/
theorem IsSymm.exists_unit_with_odd_indefinite_complement
    [Module.Free ℤ M] [Module.Finite ℤ M]
    {B : LinearMap.BilinForm ℤ M} (hB : B.IsSymm) [B.IsPerfPair]
    {u v : M} (hu : B u u = 1) (hv : B v v = -1) (huv : B u v = 0)
    (h3 : 3 ≤ Module.finrank ℤ M) :
    ∃ x : M, IsUnit (B x x) ∧
      (∃ y : B.orthogonal (ℤ ∙ x), 0 < B y y) ∧
      (∃ y : B.orthogonal (ℤ ∙ x), B y y < 0) ∧
      (∃ y : B.orthogonal (ℤ ∙ x), Odd (B y y)) := by
  have huU : IsUnit (B u u) := hu ▸ isUnit_one
  let T := B.orthogonal (ℤ ∙ u)
  let C := B.restrict T
  let : Module.Free ℤ T := Submodule.free_of_isPrincipalIdealRing T
  let : Module.Finite ℤ T := inferInstance
  let : C.IsPerfPair := hB.isPerfPair_unitComplement u huU
  have hCs : C.IsSymm := hB.restrict T
  have hvmem : v ∈ T := by simpa [T, orthogonal] using huv
  let v' : T := ⟨v, hvmem⟩
  have hv' : C v' v' = -1 := hv
  have hvU : IsUnit (C v' v') := hv' ▸ isUnit_neg_one
  let S := C.orthogonal (ℤ ∙ v')
  let D := C.restrict S
  let : Module.Free ℤ S := Submodule.free_of_isPrincipalIdealRing S
  let : Module.Finite ℤ S := inferInstance
  let : D.IsPerfPair := hCs.isPerfPair_unitComplement v' hvU
  have hSr : Module.finrank ℤ S + 2 = Module.finrank ℤ M := by
    have h1 := hB.finrank_unitComplement_add_one u huU
    have h2 := hCs.finrank_unitComplement_add_one v' hvU
    dsimp only [S, T] at h1 h2 ⊢
    omega
  let : Nontrivial S := Module.nontrivial_of_finrank_pos (R := ℤ) (by omega)
  obtain ⟨z, hz⟩ := D.exists_self_ne_zero_of_nontrivial (hCs.restrict S)
  have hvz : B v (z : T) = 0 := by simpa [S, orthogonal, C, v'] using z.property
  rcases lt_or_gt_of_ne hz with hzneg | hzpos
  · refine ⟨v, hv ▸ isUnit_neg_one, ⟨⟨u, ?_⟩, by simp [hu]⟩,
      ⟨⟨(z : T), ?_⟩, hzneg⟩, ⟨⟨u, ?_⟩, by simp [hu]⟩⟩
    · simpa [orthogonal, hB.eq v u] using huv
    · simpa [orthogonal] using hvz
    · simpa [orthogonal, hB.eq v u] using huv
  · exact ⟨u, huU, ⟨z, hzpos⟩, ⟨v', by change B v v < 0; simp [hv]⟩,
      ⟨v', by change Odd (B v v); simp [hv]⟩⟩

end LinearMap.BilinForm
