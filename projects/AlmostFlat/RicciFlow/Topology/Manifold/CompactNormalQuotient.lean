/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.NormalOrbitQuotient
import RicciFlow.Topology.IsLocalHomeomorph.CompactBranches

/-! # Compact normal orbit quotients force finite index

The normal quotient group acts freely inside each fiber of the actual local
diffeomorphism to the ambient orbit quotient. Compactness makes that fiber
finite, so the subgroup has genuine finite index, not merely a natural-number
bound that would also allow the totalized value zero for infinite index.
-/

noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace MulAction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [LocallyCompactSpace X] [Nonempty X]
  {G : Type*} [Group G] [MulAction G X]
  [ContinuousConstSMul G X] [ContMDiffConstSMul I ∞ G X]
  [ProperlyDiscontinuousSMul G X] [IsCancelSMul G X]
  (S : Subgroup G) [S.Normal] [CompactSpace (orbitRel.Quotient S X)]

private local instance : ContinuousConstSMul S X :=
  ⟨fun s => continuous_const_smul (s : G)⟩
private local instance : ContMDiffConstSMul I ∞ S X :=
  ⟨fun s => contMDiff_const_smul (I := I) (n := ∞) (s : G)⟩

include I X in
/-- A compact actual normal-subgroup quotient of a nonempty manifold, for a
free proper smooth action, forces finite index in the original acting group. -/
theorem finiteIndex_of_compact_normalOrbitQuotient : S.FiniteIndex := by
  classical
  let q : orbitRel.Quotient S X := Quotient.mk'' (Classical.choice inferInstance)
  let p := orbitQuotientToAmbient (X := X) S
  have hfinite : (p ⁻¹' {p q}).Finite := by
    simpa only [Set.univ_inter] using
      (isLocalDiffeomorph_orbitQuotientToAmbient I S).isLocalHomeomorph.finite_compact_fiber
        isCompact_univ (p q)
  let _ : Finite (p ⁻¹' {p q}) := hfinite.to_subtype
  let f : G ⧸ S → p ⁻¹' {p q} := fun a =>
    ⟨a • q, orbitQuotientToAmbient_smul S a q⟩
  have hinj : Function.Injective f := by
    intro a b hab
    exact IsCancelSMul.right_cancel a b q (congrArg Subtype.val hab)
  let _ : Finite (G ⧸ S) := Finite.of_injective f hinj
  exact Subgroup.finiteIndex_of_finite_quotient

end MulAction
