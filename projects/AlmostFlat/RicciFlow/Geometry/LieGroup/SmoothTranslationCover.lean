/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.TranslationCover

/-! # The smooth translation cover of a smoothly presented affine quotient

The genuine translation quotient, finite quotient-group deck action and exact
holonomy degree are retained under a smooth presentation of the base. The
representative formula uses that presentation, with no claim of agreement
with an earlier C1 developing map.
-/

noncomputable section
open Manifold SemidirectProduct MulAction
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [LocallyCompactSpace G]
  {A : Type*} [Group A] {ρ : A →* MulAut G} (Γ : Subgroup (G ⋊[ρ] A))
  [ProperlyDiscontinuousSMul Γ G] [ContinuousConstSMul Γ G] [IsCancelSMul Γ G]
  [ContMDiffConstSMul I ∞ Γ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

private local instance : ContinuousConstSMul (translationKernel Γ) G :=
  ⟨fun a => continuous_const_smul (a : Γ)⟩
private local instance : ContMDiffConstSMul I ∞ (translationKernel Γ) G :=
  ⟨fun a => contMDiff_const_smul (I := I) (n := ∞) (a : Γ)⟩
private local instance : ContMDiffConstSMul I ∞ (translationSubgroup Γ) G :=
  ⟨fun a => contMDiff_mul_left (I := I) (n := ∞) (a := (a : G))⟩
private local instance : ContinuousConstSMul (translationSubgroup Γ) G where
  continuous_const_smul a := by
    have heq : (fun x : G => a • x) =
        (fun x => ((translationKernelEquiv Γ).symm a : Γ) • x) := by
      funext x
      change a • x = (translationKernelEquiv Γ).symm a • x
      simpa only [MulEquiv.apply_symm_apply] using
        translationKernelEquiv_smul Γ ((translationKernelEquiv Γ).symm a) x
    rw [heq]
    exact continuous_const_smul ((translationKernelEquiv Γ).symm a : Γ)

variable [(translationKernel Γ).FiniteIndex]

/-- A smooth affine presentation gives the actual smooth finite regular
translation cover. Its exact degree is the linear projection image order. -/
theorem exists_smooth_translationCover
    (d : M ≃ₘ⟮J, I⟯ orbitRel.Quotient Γ G) :
    let : MulAction (Γ ⧸ translationKernel Γ)
        (orbitRel.Quotient (translationSubgroup Γ) G) :=
      (translationQuotientDiffeomorph I Γ).symm.toEquiv.mulAction (Γ ⧸ translationKernel Γ)
    ∃ π : orbitRel.Quotient (translationSubgroup Γ) G → M,
      IsLocalDiffeomorph I J ∞ π ∧
      IsQuotientCoveringMap π (Γ ⧸ translationKernel Γ) ∧
      (∀ y, Finite (π ⁻¹' {y}) ∧
        Nat.card (π ⁻¹' {y}) = Nat.card (rightHom.comp Γ.subtype).range) ∧
      ∀ x, π (Quotient.mk (orbitRel (translationSubgroup Γ) G) x) =
        d.symm (Quotient.mk (orbitRel Γ G) x) := by
  let d1 : M ≃ₘ^1⟮J, I⟯ orbitRel.Quotient Γ G :=
    { d.toEquiv with
      contMDiff_toFun := d.contMDiff.of_le (by simp)
      contMDiff_invFun := d.symm.contMDiff.of_le (by simp) }
  let : MulAction (Γ ⧸ translationKernel Γ)
      (orbitRel.Quotient (translationSubgroup Γ) G) :=
    (translationQuotientDiffeomorph I Γ).symm.toEquiv.mulAction (Γ ⧸ translationKernel Γ)
  refine ⟨translationCoverToDiffeomorph I Γ d1, ?_,
    isQuotientCoveringMap_translationCoverToDiffeomorph I Γ d1,
    fun y => ⟨finite_fiber_translationCoverToDiffeomorph I Γ d1 y,
      card_fiber_translationCoverToDiffeomorph I Γ d1 y⟩, fun _ => rfl⟩
  intro x
  exact ((translationQuotientDiffeomorph I Γ).symm.isLocalDiffeomorph x).comp J (P := M)
    ((isLocalDiffeomorph_translationCover I Γ _).comp J (P := M)
      (d.symm.isLocalDiffeomorph _))

end LieGroup
