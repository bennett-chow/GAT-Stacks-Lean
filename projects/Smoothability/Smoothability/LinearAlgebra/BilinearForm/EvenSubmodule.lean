/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.GramSplitting
public import TauCeti.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Int.Parity

/-!
# The intrinsic even submodule of an integral symmetric form

Norm parity is additive. Its kernel defines the even submodule without a basis,
and every integral isometry restricts to an isometry of these submodules. This
is the intrinsic structure needed to transport even cores in classification.
-/

public section

namespace LinearMap.BilinForm

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Norm modulo two as an additive character of an integral symmetric form. -/
def normParity (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) : M →+ ZMod 2 where
  toFun x := (B x x : ZMod 2)
  map_zero' := by simp
  map_add' x y := by
    rw [hB.apply_add_self]
    push_cast
    simp only [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]

@[simp]
theorem normParity_apply (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) (x : M) :
    B.normParity hB x = (B x x : ZMod 2) := by
  rfl

/-- The canonical submodule consisting of vectors of even norm. -/
def evenSubmodule (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) : Submodule ℤ M :=
  (B.normParity hB).toIntLinearMap.ker

@[simp]
theorem mem_evenSubmodule_iff (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) (x : M) :
    x ∈ B.evenSubmodule hB ↔ Even (B x x) := by
  simp only [evenSubmodule, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap,
    normParity_apply, ZMod.intCast_eq_zero_iff_even]

/-- Every doubled vector belongs to the intrinsic even submodule. -/
theorem two_smul_mem_evenSubmodule (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) (x : M) :
    (2 : ℤ) • x ∈ B.evenSubmodule hB := by
  rw [mem_evenSubmodule_iff]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact even_two_mul _

/-- The even submodule is the whole module exactly when the form is even. -/
theorem evenSubmodule_eq_top_iff (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) :
    B.evenSubmodule hB = ⊤ ↔ ∀ x : M, Even (B x x) := by
  simp only [Submodule.eq_top_iff', mem_evenSubmodule_iff]

/-- Symmetry is preserved by an orthogonal product. -/
theorem IsSymm.prod {R A D : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid D] [Module R D]
    {B : LinearMap.BilinForm R A} {C : LinearMap.BilinForm R D}
    (hB : B.IsSymm) (hC : C.IsSymm) : (B.prod C).IsSymm :=
  ⟨fun x y => by simp only [prod_apply, hB.eq x.1 y.1, hC.eq x.2 y.2]⟩

/-- Adjoining an even form leaves all parity information in the other factor. -/
theorem evenSubmodule_prod_of_even {B : LinearMap.BilinForm ℤ M}
    {C : LinearMap.BilinForm ℤ N} (hB : B.IsSymm) (hC : C.IsSymm)
    (heven : ∀ x : M, Even (B x x)) :
    (B.prod C).evenSubmodule (hB.prod hC) = (⊤ : Submodule ℤ M).prod (C.evenSubmodule hC) := by
  ext x
  simp only [mem_evenSubmodule_iff, prod_apply, Submodule.mem_prod,
    Submodule.mem_top, true_and]
  simp only [Int.even_add, heven x.1, true_iff]

/-- If the first factor is even, the restriction to the even submodule is the
product of that factor with the even restriction of the second factor. -/
def evenProdRestrictionIsometry {B : LinearMap.BilinForm ℤ M}
    {C : LinearMap.BilinForm ℤ N} (hB : B.IsSymm) (hC : C.IsSymm)
    (heven : ∀ x : M, Even (B x x)) :
    (B.prod (C.restrict (C.evenSubmodule hC))).IsometryEquiv
      ((B.prod C).restrict ((B.prod C).evenSubmodule (hB.prod hC))) where
  toLinearEquiv :=
    { toFun := fun x => ⟨(x.1, (x.2 : N)), by
        rw [mem_evenSubmodule_iff, prod_apply]
        exact (heven x.1).add ((C.mem_evenSubmodule_iff hC x.2).mp x.2.property)⟩
      invFun := fun y => ((y : M × N).1, ⟨(y : M × N).2, by
        apply (C.mem_evenSubmodule_iff hC _).mpr
        have hy := ((B.prod C).mem_evenSubmodule_iff (hB.prod hC) y).mp y.property
        simpa only [prod_apply, Int.even_add, heven (y : M × N).1, true_iff] using hy⟩)
      left_inv x := by rfl
      right_inv y := by rfl
      map_add' x y := by rfl
      map_smul' a x := by rfl }
  map_app' x y := by
    simp only [restrict_apply, LinearMap.domRestrict_apply, prod_apply]

@[simp]
theorem evenProdRestrictionIsometry_apply {B : LinearMap.BilinForm ℤ M}
    {C : LinearMap.BilinForm ℤ N} (hB : B.IsSymm) (hC : C.IsSymm)
    (heven : ∀ x : M, Even (B x x)) (x : M × C.evenSubmodule hC) :
    (evenProdRestrictionIsometry hB hC heven x : M × N) = (x.1, (x.2 : N)) := by
  rfl

/-- An integral isometry restricts to an isometry of the intrinsic even submodules. -/
noncomputable def IsometryEquiv.evenSubmoduleIsometry {B : LinearMap.BilinForm ℤ M}
    {C : LinearMap.BilinForm ℤ N} (f : B.IsometryEquiv C) (hB : B.IsSymm) (hC : C.IsSymm) :
    (B.restrict (B.evenSubmodule hB)).IsometryEquiv (C.restrict (C.evenSubmodule hC)) where
  toLinearEquiv :=
    { toFun := fun x => ⟨f x, (C.mem_evenSubmodule_iff hC _).mpr (by
        rw [f.map_app]
        exact (B.mem_evenSubmodule_iff hB x).mp x.property)⟩
      invFun := fun y => ⟨f.symm y, (B.mem_evenSubmodule_iff hB _).mpr (by
        rw [f.symm.map_app]
        exact (C.mem_evenSubmodule_iff hC y).mp y.property)⟩
      left_inv x := Subtype.ext (f.toLinearEquiv.symm_apply_apply x)
      right_inv y := Subtype.ext (f.toLinearEquiv.apply_symm_apply y)
      map_add' x y := Subtype.ext (map_add f (x : M) (y : M))
      map_smul' a x := Subtype.ext (map_smul f a (x : M)) }
  map_app' x y := f.map_app y x

@[simp]
theorem IsometryEquiv.evenSubmoduleIsometry_apply {B : LinearMap.BilinForm ℤ M}
    {C : LinearMap.BilinForm ℤ N} (f : B.IsometryEquiv C) (hB : B.IsSymm) (hC : C.IsSymm)
    (x : B.evenSubmodule hB) : (f.evenSubmoduleIsometry hB hC x : N) = f x := by
  rfl

end LinearMap.BilinForm
