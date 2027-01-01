/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.EvenSubmodule
import Mathlib.Tactic.Ring

/-!
# The even core of the odd split plane

The even vectors in `⟨1⟩ ⊥ ⟨-1⟩` are exactly the pairs with equal parity.
The vectors `(1,1)` and `(1,-1)` are an integral basis of this submodule,
with Gram matrix `2H`. The inverse basis change divides by two only on this
parity kernel, where both numerators are proved even.
-/

public section

namespace Smoothability.EvenCore

open LinearMap.BilinForm

/-- The odd unimodular split plane, on its actual integral carrier. -/
def oddPlane : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.BilinForm.prod (LinearMap.mul ℤ ℤ) (-LinearMap.mul ℤ ℤ)

@[simp]
theorem oddPlane_apply (x y : ℤ × ℤ) : oddPlane x y = x.1 * y.1 - x.2 * y.2 := by
  simp [oddPlane, sub_eq_add_neg]

/-- The hyperbolic form on a pair of integral coordinates. -/
def hyperbolicPlane : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.BilinForm.linMulLin (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) +
    LinearMap.BilinForm.linMulLin (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)

@[simp]
theorem hyperbolicPlane_apply (x y : ℤ × ℤ) :
    hyperbolicPlane x y = x.1 * y.2 + x.2 * y.1 := by
  rfl

theorem oddPlane_isSymm : oddPlane.IsSymm := ⟨fun x y => by simp [mul_comm]⟩

theorem hyperbolicPlane_isSymm : hyperbolicPlane.IsSymm :=
  ⟨fun x y => by simp [mul_comm, add_comm]⟩

/-- Membership in the intrinsic even core is equality of the two coordinate
parities, equivalently evenness of their difference. -/
theorem mem_oddPlane_evenSubmodule_iff (x : ℤ × ℤ) :
    x ∈ oddPlane.evenSubmodule oddPlane_isSymm ↔ Even (x.1 - x.2) := by
  simp only [mem_evenSubmodule_iff, oddPlane_apply, Int.even_sub, Int.even_mul, or_self]

/-- The actual integral even core has Gram form `2H`. -/
def evenCoreIsometry :
    ((2 : ℤ) • hyperbolicPlane).IsometryEquiv
      (oddPlane.restrict (oddPlane.evenSubmodule oddPlane_isSymm)) where
  toLinearEquiv :=
    { toFun := fun x => ⟨(x.1 + x.2, x.1 - x.2),
        (mem_oddPlane_evenSubmodule_iff _).mpr ⟨x.2, by ring⟩⟩
      invFun := fun y => (((y : ℤ × ℤ).1 + (y : ℤ × ℤ).2) / 2,
        ((y : ℤ × ℤ).1 - (y : ℤ × ℤ).2) / 2)
      left_inv x := by
        apply Prod.ext <;> dsimp <;> omega
      right_inv y := by
        have hy := (mem_oddPlane_evenSubmodule_iff y).mp y.property
        obtain ⟨k, hk⟩ := hy
        apply Subtype.ext
        apply Prod.ext <;> dsimp at * <;> omega
      map_add' x y := by
        apply Subtype.ext
        apply Prod.ext <;> dsimp <;> ring
      map_smul' a x := by
        apply Subtype.ext
        apply Prod.ext <;> simp <;> ring }
  map_app' x y := by
    change oddPlane (x.1 + x.2, x.1 - x.2) (y.1 + y.2, y.1 - y.2) = _
    simp [hyperbolicPlane_apply]
    ring

@[simp]
theorem evenCoreIsometry_apply (x : ℤ × ℤ) :
    (evenCoreIsometry x : ℤ × ℤ) = (x.1 + x.2, x.1 - x.2) := by
  rfl

@[simp]
theorem evenCoreIsometry_symm_apply (y : oddPlane.evenSubmodule oddPlane_isSymm) :
    evenCoreIsometry.symm y = (((y : ℤ × ℤ).1 + (y : ℤ × ℤ).2) / 2,
      ((y : ℤ × ℤ).1 - (y : ℤ × ℤ).2) / 2) := by
  rfl

variable {M : Type*} [AddCommGroup M]

/-- For every even form `B`, the intrinsic even core of `B ⊥ ⟨1,-1⟩` is
integrally isometric to `B ⊥ 2H`. No unimodularity or rank assumption is needed. -/
def evenCoreWithEvenIsometry (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm)
    (heven : ∀ x : M, Even (B x x)) :
    (B.prod ((2 : ℤ) • hyperbolicPlane)).IsometryEquiv
      ((B.prod oddPlane).restrict ((B.prod oddPlane).evenSubmodule (hB.prod oddPlane_isSymm))) :=
  ((IsometryEquiv.refl B).prodCongr evenCoreIsometry).trans
    (evenProdRestrictionIsometry hB oddPlane_isSymm heven)

@[simp]
theorem evenCoreWithEvenIsometry_apply (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm)
    (heven : ∀ x : M, Even (B x x)) (x : M × (ℤ × ℤ)) :
    (evenCoreWithEvenIsometry B hB heven x : M × (ℤ × ℤ)) =
      (x.1, x.2.1 + x.2.2, x.2.1 - x.2.2) := by
  simp [evenCoreWithEvenIsometry]

end Smoothability.EvenCore
