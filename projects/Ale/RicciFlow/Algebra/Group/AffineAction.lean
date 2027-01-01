/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Index

/-! # The affine action and its translation kernel

The semidirect product acts by `(a, φ) • x = a * φ(x)`. A subgroup of this
ambient group need not split. The chosen projection to `H` defines a normal
kernel identified with the subgroup in the distinguished copy of `N`.
If `ρ` is injective (in particular for `H = MulAut N` and `ρ = id`), this
kernel consists exactly of all elements acting as pure translations, and its
index is the size of the actual linear image. For general `ρ`, these are the
kernel and image of the chosen `H`-projection.
-/

namespace SemidirectProduct
variable {N H : Type*} [Group N] [Group H] {ρ : H →* MulAut N}

/-- The natural affine action of a semidirect product on its translation group. -/
instance affineMulAction : MulAction (N ⋊[ρ] H) N where
  smul a x := a.left * ρ a.right x
  one_smul x := by
    change (1 : N) * ρ 1 x = x
    simp
  mul_smul a b x := by
    change (a.left * ρ a.right b.left) * ρ (a.right * b.right) x =
      a.left * ρ a.right (b.left * ρ b.right x)
    simp [map_mul, mul_assoc]

@[simp]
theorem affine_smul_def (a : N ⋊[ρ] H) (x : N) : a • x = a.left * ρ a.right x := rfl

/-- The kernel of the chosen `H`-projection inside a semidirect-product subgroup. -/
abbrev translationKernel (Γ : Subgroup (N ⋊[ρ] H)) : Subgroup Γ :=
  (rightHom.comp Γ.subtype).ker

/-- The intersection with the distinguished pure-translation copy of `N`. -/
abbrev translationSubgroup (Γ : Subgroup (N ⋊[ρ] H)) : Subgroup N :=
  Γ.comap inl

theorem mem_translationKernel (Γ : Subgroup (N ⋊[ρ] H)) (a : Γ) :
    a ∈ translationKernel Γ ↔ (a : N ⋊[ρ] H).right = 1 := Iff.rfl

/-- The kernel's action really is left translation. -/
theorem translationKernel_smul (Γ : Subgroup (N ⋊[ρ] H)) (a : translationKernel Γ) (x : N) :
    a • x = ((a : Γ) : N ⋊[ρ] H).left * x := by
  change ((a : Γ) : N ⋊[ρ] H).left * ρ ((a : Γ) : N ⋊[ρ] H).right x = _
  rw [(mem_translationKernel Γ a).mp a.property, map_one, MulAut.one_apply]

/-- The kernel is canonically isomorphic to the subgroup of pure translations.
This identifies the group of a prospective nilmanifold cover without a splitting. -/
def translationKernelEquiv (Γ : Subgroup (N ⋊[ρ] H)) :
    translationKernel Γ ≃* translationSubgroup Γ where
  toFun a := ⟨((a : Γ) : N ⋊[ρ] H).left, by
    have heq : inl ((a : Γ) : N ⋊[ρ] H).left = ((a : Γ) : N ⋊[ρ] H) := by
      ext
      · rfl
      · exact ((mem_translationKernel Γ a).mp a.property).symm
    change inl ((a : Γ) : N ⋊[ρ] H).left ∈ Γ
    rw [heq]
    exact (a : Γ).property⟩
  invFun a := ⟨⟨inl (a : N), a.property⟩, by simp⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    ext
    · rfl
    · exact ((mem_translationKernel Γ a).mp a.property).symm
  right_inv a := rfl
  map_mul' a b := by
    apply Subtype.ext
    change ((a : Γ) : N ⋊[ρ] H).left * ρ ((a : Γ) : N ⋊[ρ] H).right
      ((b : Γ) : N ⋊[ρ] H).left =
      ((a : Γ) : N ⋊[ρ] H).left * ((b : Γ) : N ⋊[ρ] H).left
    rw [(mem_translationKernel Γ a).mp a.property, map_one, MulAut.one_apply]

/-- The canonical kernel isomorphism intertwines the actual actions. -/
theorem translationKernelEquiv_smul (Γ : Subgroup (N ⋊[ρ] H))
    (a : translationKernel Γ) (x : N) :
    translationKernelEquiv Γ a • x = a • x :=
  (translationKernel_smul Γ a x).symm

/-- Kernel orbits are exactly the orbits of the actual translation subgroup. -/
theorem translationKernel_orbitRel_iff (Γ : Subgroup (N ⋊[ρ] H)) (x y : N) :
    MulAction.orbitRel (translationKernel Γ) N x y ↔
      MulAction.orbitRel (translationSubgroup Γ) N x y := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨translationKernelEquiv Γ a, (translationKernelEquiv_smul Γ a y).trans ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨(translationKernelEquiv Γ).symm a, ?_⟩
    exact (translationKernelEquiv_smul Γ ((translationKernelEquiv Γ).symm a) y).symm.trans
      (by simpa only [MulEquiv.apply_symm_apply] using ha)

/-- The chosen translation index is exactly the size of the `H`-projection image. -/
theorem translationKernel_index (Γ : Subgroup (N ⋊[ρ] H)) :
    (translationKernel Γ).index = Nat.card (rightHom.comp Γ.subtype).range :=
  Subgroup.index_ker _

/-- Finite ambient holonomy bounds the translation index, without any split extension. -/
theorem translationKernel_index_le [Finite H] (Γ : Subgroup (N ⋊[ρ] H)) :
    (translationKernel Γ).index ≤ Nat.card H := by
  rw [translationKernel_index]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- For a faithful ambient linear action, the kernel consists of every element
whose actual action is a pure translation. -/
theorem mem_translationKernel_iff_translation (hρ : Function.Injective ρ)
    (Γ : Subgroup (N ⋊[ρ] H)) (γ : Γ) :
    γ ∈ translationKernel Γ ↔ ∃ a : N, ∀ x : N, γ • x = a * x := by
  constructor
  · intro hγ
    exact ⟨(γ : N ⋊[ρ] H).left, fun x => translationKernel_smul Γ ⟨γ, hγ⟩ x⟩
  · rintro ⟨a, ha⟩
    have hleft : (γ : N ⋊[ρ] H).left = a := by
      have h := ha 1
      change (γ : N ⋊[ρ] H).left * ρ (γ : N ⋊[ρ] H).right 1 = a * 1 at h
      simpa only [map_one, mul_one] using h
    have hlin : ρ (γ : N ⋊[ρ] H).right = 1 := by
      ext x
      apply mul_left_cancel (a := (γ : N ⋊[ρ] H).left)
      change (γ : N ⋊[ρ] H).left * ρ (γ : N ⋊[ρ] H).right x =
        (γ : N ⋊[ρ] H).left * x
      exact (ha x).trans (congrArg (fun b => b * x) hleft.symm)
    exact hρ (hlin.trans (map_one ρ).symm)

/-- Under faithfulness, the translation index equals the size of the genuine
automorphism image, not merely the chosen projection image. -/
theorem translationKernel_index_eq_linearImage (hρ : Function.Injective ρ)
    (Γ : Subgroup (N ⋊[ρ] H)) :
    (translationKernel Γ).index = Nat.card (ρ.comp (rightHom.comp Γ.subtype)).range := by
  rw [← Subgroup.index_ker, MonoidHom.ker_comp_of_injective _ _ hρ]

end SemidirectProduct
