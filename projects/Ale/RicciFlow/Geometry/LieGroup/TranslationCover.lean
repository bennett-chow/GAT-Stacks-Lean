/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AffineCover
import RicciFlow.Topology.Covering.Homeomorph
import RicciFlow.Geometry.Manifold.LocalDiffeomorphRegularity

/-! # The actual pure-translation cover of a presented manifold

The source is the canonical smooth quotient by the discrete pure-translation
subgroup. The map to a C¹-presented affine quotient is an actual C¹ local
diffeomorphism and finite regular cover, with the conjugated quotient-group
deck action and exact linear-holonomy degree.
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

variable (d : M ≃ₘ^1⟮J, I⟯ orbitRel.Quotient Γ G)

/-- The actual map from pure-translation orbits to the presented manifold. -/
def translationCoverToDiffeomorph : orbitRel.Quotient (translationSubgroup Γ) G → M :=
  d.symm ∘ orbitQuotientToAmbient (X := G) (translationKernel Γ) ∘
    (translationQuotientDiffeomorph I Γ).symm

/-- The cover sends the orbit of `x` to the point represented by the same `x`. -/
theorem translationCoverToDiffeomorph_mk (x : G) :
    translationCoverToDiffeomorph I Γ d (Quotient.mk (orbitRel (translationSubgroup Γ) G) x) =
      d.symm (Quotient.mk (orbitRel Γ G) x) := rfl

/-- The actual pure-translation cover is C¹ with actual C¹ local inverses. -/
theorem isLocalDiffeomorph_translationCoverToDiffeomorph :
    IsLocalDiffeomorph I J 1 (translationCoverToDiffeomorph I Γ d) := by
  intro x
  exact (((translationQuotientDiffeomorph I Γ).symm.isLocalDiffeomorph x).of_le
    (m := 1) (by simp)).comp J (P := M)
    (((isLocalDiffeomorph_translationCover I Γ _).of_le (m := 1) (by simp)).comp J (P := M)
      (d.symm.isLocalDiffeomorph _))

variable [(translationKernel Γ).FiniteIndex]

/-- The finite quotient group acts by the genuine conjugated deck action,
and the actual pure-translation cover is its quotient covering map. -/
theorem isQuotientCoveringMap_translationCoverToDiffeomorph :
    let : MulAction (Γ ⧸ translationKernel Γ)
        (orbitRel.Quotient (translationSubgroup Γ) G) :=
      (translationQuotientDiffeomorph I Γ).symm.toEquiv.mulAction (Γ ⧸ translationKernel Γ)
    IsQuotientCoveringMap (translationCoverToDiffeomorph I Γ d) (Γ ⧸ translationKernel Γ) := by
  let : MulAction (Γ ⧸ translationKernel Γ)
      (orbitRel.Quotient (translationSubgroup Γ) G) :=
    (translationQuotientDiffeomorph I Γ).symm.toEquiv.mulAction (Γ ⧸ translationKernel Γ)
  exact ((isQuotientCoveringMap_translationCover Γ).comp_homeomorph
    (translationQuotientDiffeomorph I Γ).symm.toHomeomorph).homeomorph_comp d.symm.toHomeomorph

/-- Every fiber of the actual pure-translation cover is finite. -/
theorem finite_fiber_translationCoverToDiffeomorph (y : M) :
    Finite ((translationCoverToDiffeomorph I Γ d) ⁻¹' {y}) := by
  let : MulAction (Γ ⧸ translationKernel Γ)
      (orbitRel.Quotient (translationSubgroup Γ) G) :=
    (translationQuotientDiffeomorph I Γ).symm.toEquiv.mulAction (Γ ⧸ translationKernel Γ)
  have hc := isQuotientCoveringMap_translationCoverToDiffeomorph I Γ d
  obtain ⟨x, hx⟩ := hc.surjective y
  exact Finite.of_equiv _ (hc.fiberEquivGroup ⟨x, hx⟩).symm

/-- Its exact degree is the cardinality of the original affine subgroup's
linear projection image. -/
theorem card_fiber_translationCoverToDiffeomorph (y : M) :
    Nat.card ((translationCoverToDiffeomorph I Γ d) ⁻¹' {y}) =
      Nat.card (rightHom.comp Γ.subtype).range := by
  let : MulAction (Γ ⧸ translationKernel Γ)
      (orbitRel.Quotient (translationSubgroup Γ) G) :=
    (translationQuotientDiffeomorph I Γ).symm.toEquiv.mulAction (Γ ⧸ translationKernel Γ)
  have hc := isQuotientCoveringMap_translationCoverToDiffeomorph I Γ d
  obtain ⟨x, hx⟩ := hc.surjective y
  exact (Nat.card_congr (hc.fiberEquivGroup ⟨x, hx⟩)).trans
    ((translationKernel Γ).index_eq_card.symm.trans (translationKernel_index Γ))

end LieGroup
