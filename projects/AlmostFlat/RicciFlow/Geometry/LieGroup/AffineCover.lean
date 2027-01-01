/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.GroupAction.AffineSubgroup
import RicciFlow.Topology.Manifold.NormalOrbitQuotient
import RicciFlow.Topology.Manifold.OrbitCongruence
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! # The smooth translation cover of an actual affine quotient

The normal translation kernel gives the actual smooth regular cover. Its source
is canonically diffeomorphic to the quotient by the discrete pure-translation
subgroup. Finite translation index gives compactness and the exact degree.
These statements do not require a splitting of the affine subgroup. For general
`ρ` the cover uses the chosen `A`-projection kernel; if `ρ` is faithful, including
the canonical affine group with `A = MulAut G` and `ρ = id`, this is exactly the
full translation kernel and the projection image is the actual linear holonomy.

For a simply connected nilpotent Lie group this is the nilmanifold cover needed
by Gromov--Ruh; the general covering construction itself needs neither hypothesis.
-/

noncomputable section
open scoped Manifold ContDiff
open SemidirectProduct MulAction Manifold

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [LocallyCompactSpace G]
  {A : Type*} [Group A] {ρ : A →* MulAut G} (Γ : Subgroup (G ⋊[ρ] A))
  [ProperlyDiscontinuousSMul Γ G] [ContinuousConstSMul Γ G] [IsCancelSMul Γ G]
  [ContMDiffConstSMul I ∞ Γ G]

private local instance : ContinuousConstSMul (translationKernel Γ) G :=
  ⟨fun a => continuous_const_smul (a : Γ)⟩

private local instance : ContMDiffConstSMul I ∞ (translationKernel Γ) G :=
  ⟨fun a => contMDiff_const_smul (I := I) (n := ∞) (a : Γ)⟩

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

private local instance : ContMDiffConstSMul I ∞ (translationSubgroup Γ) G :=
  ⟨fun a => contMDiff_mul_left (I := I) (n := ∞) (a := (a : G))⟩

/-- Kernel orbits and the actual discrete-translation quotient are canonically
diffeomorphic, using their existing quotient manifold structures. -/
def translationQuotientDiffeomorph :
    orbitRel.Quotient (translationKernel Γ) G ≃ₘ⟮I, I⟯
      orbitRel.Quotient (translationSubgroup Γ) G :=
  orbitQuotientDiffeomorph I (translationKernel_orbitRel_iff Γ)

@[simp]
theorem translationQuotientDiffeomorph_mk (x : G) :
    translationQuotientDiffeomorph I Γ (Quotient.mk'' x) = Quotient.mk'' x := rfl

/-- The actual translation-kernel projection is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_translationCover :
    IsLocalDiffeomorph I I ∞ (orbitQuotientToAmbient (X := G) (translationKernel Γ)) :=
  isLocalDiffeomorph_orbitQuotientToAmbient I (translationKernel Γ)

variable [(translationKernel Γ).FiniteIndex]

/-- The translation cover is regular, with its actual finite quotient-group action. -/
theorem isQuotientCoveringMap_translationCover :
    IsQuotientCoveringMap
      (orbitQuotientToAmbient (X := G) (translationKernel Γ)) (Γ ⧸ translationKernel Γ) :=
  isQuotientCoveringMap_orbitQuotientToAmbient (translationKernel Γ)

/-- The actual covering degree is the cardinality of the chosen `A`-projection image. -/
theorem card_fiber_translationCover (y : orbitRel.Quotient Γ G) :
    Nat.card ((orbitQuotientToAmbient (X := G) (translationKernel Γ)) ⁻¹' {y}) =
      Nat.card (rightHom.comp Γ.subtype).range := by
  rw [card_fiber_orbitQuotientToAmbient, translationKernel_index]

omit [T2Space G] [LocallyCompactSpace G] [ProperlyDiscontinuousSMul Γ G] [IsCancelSMul Γ G] in
/-- Compact affine quotients give compact actual translation quotients. -/
theorem compactSpace_translationQuotient [CompactSpace (orbitRel.Quotient Γ G)] :
    CompactSpace (orbitRel.Quotient (translationSubgroup Γ) G) := by
  let := compactSpace_normalOrbitQuotient (X := G) (translationKernel Γ)
  let e := Quotient.congrRight (translationKernel_orbitRel_iff Γ)
  have hc : Continuous e :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr continuous_quotient_mk'
  exact Function.Surjective.compactSpace hc e.surjective

end LieGroup
