/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegerFunctionalDivision
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.ZMod.Basic

/-! # Perfect pairings after actual reduction modulo two

The reduction map must be surjective with kernel twice the entire integral module. The
conclusion is therefore about all classes, not a chosen finite-index family.
-/

public section
noncomputable section

namespace Smoothability

variable {M N : Type*} [AddCommGroup M] [hM : Module ℤ M]
  [AddCommGroup N] [Module (ZMod 2) N]

/-- A perfect integral pairing remains separated after a genuine reduction modulo two. -/
theorem modTwoReduction_separatingLeft
    (B : LinearMap.BilinForm ℤ M) (b : LinearMap.BilinForm (ZMod 2) N)
    (r : M →+ N) (hr : Function.Surjective r)
    (hker : ∀ x, r x = 0 ↔ ∃ y, x = (2 : ℤ) • y)
    (hpair : ∀ x y, b (r x) (r y) = (B x y : ZMod 2)) [B.IsPerfPair] :
    b.SeparatingLeft := by
  intro a ha
  obtain ⟨x, rfl⟩ := hr a
  have hd (y : M) : (2 : ℤ) ∣ B x y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [← hpair, ha]
  obtain ⟨f, hf⟩ := integerFunctional_divisible 2 (B x) hd
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_left B).surjective f
  apply (hker x).mpr
  refine ⟨y, (LinearMap.IsPerfPair.bijective_left B).injective ?_⟩
  rw [map_zsmul, hy]
  exact hf

/-- Every functional on the whole mod-two module is represented by pairing, provided the
integral module is projective and its pairing is perfect. -/
theorem modTwoReduction_surjective [Module.Projective ℤ M]
    (B : LinearMap.BilinForm ℤ M) (b : LinearMap.BilinForm (ZMod 2) N)
    (r : M →+ N) (hr : Function.Surjective r)
    (hpair : ∀ x y, b (r x) (r y) = (B x y : ZMod 2)) [B.IsPerfPair] :
    Function.Surjective b := by
  cases (AddCommGroup.uniqueIntModule (M := M)).uniq hM
  intro f
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (Int.castAddHom (ZMod 2)).toIntLinearMap (f.toAddMonoidHom.comp r).toIntLinearMap
    (ZMod.intCast_surjective (n := 2))
  obtain ⟨x, hx⟩ := (LinearMap.IsPerfPair.bijective_left B).surjective g
  refine ⟨r x, ?_⟩
  ext a
  obtain ⟨y, rfl⟩ := hr a
  rw [hpair, hx]
  exact LinearMap.congr_fun hg y

end Smoothability
