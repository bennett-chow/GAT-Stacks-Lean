/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Covering.NormalOrbitQuotient
import DifferentialGeometry.Topology.Manifold.Quotient
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

/-! # Smooth normal intermediate orbit quotients

The actual map between orbit spaces is a local diffeomorphism, and the
quotient group acts smoothly on the intermediate quotient. Combined with the
finite-index topological results, this supplies a smooth finite normal cover.
The local differential statement does not require finite index or normality.
-/

noncomputable section
open scoped Manifold ContDiff

namespace MulAction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [LocallyCompactSpace X]
  {G : Type*} [Group G] [MulAction G X]
  [ContinuousConstSMul G X] [ContMDiffConstSMul I ∞ G X]
  [ProperlyDiscontinuousSMul G X] [IsCancelSMul G X] (S : Subgroup G)

private local instance : ContinuousConstSMul S X :=
  ⟨fun s => continuous_const_smul (s : G)⟩

private local instance : ContMDiffConstSMul I ∞ S X :=
  ⟨fun s => ContMDiffConstSMul.contMDiff_const_smul (I := I) (n := ∞) (s : G)⟩

/-- The canonical intermediate orbit projection is an actual local diffeomorphism. -/
theorem isLocalDiffeomorph_orbitQuotientToAmbient :
    IsLocalDiffeomorph I I ∞ (orbitQuotientToAmbient (X := X) S) := by
  intro q
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp
    (isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (n := ∞) I (G := G) x)
    (isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (n := ∞) I (G := S) x)

variable [S.Normal]

/-- The ambient action descends smoothly to the actual normal-subgroup quotient. -/
instance normalOrbit_contMDiffConstSMul :
    ContMDiffConstSMul I ∞ G (orbitRel.Quotient S X) where
  contMDiff_const_smul g := by
    apply (isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) I (G := S)).contMDiff_of_comp_of_surjective Quotient.mk_surjective
    exact (isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) I (G := S)).contMDiff.comp
        (ContMDiffConstSMul.contMDiff_const_smul g)

/-- The actual deck action of the quotient group is smooth. -/
instance quotientNormalOrbit_contMDiffConstSMul :
    ContMDiffConstSMul I ∞ (G ⧸ S) (orbitRel.Quotient S X) where
  contMDiff_const_smul g := by
    induction g using Quotient.inductionOn with | h g =>
    exact ContMDiffConstSMul.contMDiff_const_smul g

end MulAction
