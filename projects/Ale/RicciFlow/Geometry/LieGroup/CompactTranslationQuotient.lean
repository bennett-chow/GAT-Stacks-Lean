/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AffineCover
import RicciFlow.Topology.Manifold.CompactNormalQuotient

/-! # Compact translation quotients force finite affine holonomy

The canonical diffeomorphism between kernel and pure-translation orbits turns
the actual compact translation quotient into a compact normal intermediate
quotient. Its local-diffeomorphism fibers force genuine finite index and
finite linear image, without a split extension or a preexisting index bound.
-/

noncomputable section
open Manifold SemidirectProduct MulAction
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [Group N] [LieGroup I ∞ N]
  [T2Space N] [LocallyCompactSpace N]
  {A : Type*} [Group A] {ρ : A →* MulAut N} (Γ : Subgroup (N ⋊[ρ] A))
  [ProperlyDiscontinuousSMul Γ N] [ContinuousConstSMul Γ N] [IsCancelSMul Γ N]
  [ContMDiffConstSMul I ∞ Γ N]
  [CompactSpace (orbitRel.Quotient (translationSubgroup Γ) N)]

private local instance : ContinuousConstSMul (translationKernel Γ) N :=
  ⟨fun a => continuous_const_smul (a : Γ)⟩
private local instance : ContMDiffConstSMul I ∞ (translationKernel Γ) N :=
  ⟨fun a => contMDiff_const_smul (I := I) (n := ∞) (a : Γ)⟩
private local instance : ContMDiffConstSMul I ∞ (translationSubgroup Γ) N :=
  ⟨fun a => contMDiff_mul_left (I := I) (n := ∞) (a := (a : N))⟩
private local instance : ContinuousConstSMul (translationSubgroup Γ) N where
  continuous_const_smul a := by
    have heq : (fun x : N => a • x) =
        (fun x => ((translationKernelEquiv Γ).symm a : Γ) • x) := by
      funext x
      change a • x = (translationKernelEquiv Γ).symm a • x
      simpa only [MulEquiv.apply_symm_apply] using
        translationKernelEquiv_smul Γ ((translationKernelEquiv Γ).symm a) x
    rw [heq]
    exact continuous_const_smul ((translationKernelEquiv Γ).symm a : Γ)

include I in
/-- Compactness of the actual pure-translation quotient forces finite
translation index in the original affine subgroup. -/
theorem finiteIndex_translationKernel_of_compact : (translationKernel Γ).FiniteIndex := by
  let : CompactSpace (orbitRel.Quotient (translationKernel Γ) N) :=
    (translationQuotientDiffeomorph I Γ).symm.toHomeomorph.compactSpace
  exact finiteIndex_of_compact_normalOrbitQuotient I (X := N) (translationKernel Γ)

include I in
/-- The chosen linear projection image is genuinely finite when the actual
translation quotient is compact. For the canonical affine action it is the
full linear holonomy group. -/
theorem finite_holonomy_of_compact_translationQuotient :
    Finite (rightHom.comp Γ.subtype).range := by
  let := finiteIndex_translationKernel_of_compact I Γ
  exact Finite.of_equiv (Γ ⧸ translationKernel Γ)
    (QuotientGroup.quotientKerEquivRange (rightHom.comp Γ.subtype)).toEquiv

end LieGroup
