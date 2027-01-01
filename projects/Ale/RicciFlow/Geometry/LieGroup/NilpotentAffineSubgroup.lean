/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AffineSubgroup
import RicciFlow.Geometry.LieGroup.NilpotentTangent

/-! # The almost-flat converse from the given nilpotent affine presentation

The usual abstract group-nilpotence hypothesis suffices. The actual subgroup's
finite translation index constructs its finite linear image in the existing
converse. The actual quotient and any supplied diffeomorphism are retained.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry SemidirectProduct
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [LocallyCompactSpace G] [ConnectedSpace G]
  [Group.IsNilpotent G]
  {A : Type*} [Group A] {ρ : A →* MulAut G} (Γ : Subgroup (G ⋊[ρ] A))
  [ProperlyDiscontinuousSMul Γ G] [ContinuousConstSMul Γ G] [IsCancelSMul Γ G]
  [ContMDiffConstSMul I ∞ Γ G] [(translationKernel Γ).FiniteIndex]
  [CompactSpace (MulAction.orbitRel.Quotient Γ G)]

/-- The classical converse from an actual affine subgroup of a nilpotent
Lie group with finite translation index, on the given quotient itself. -/
theorem exists_almostFlatBound_affineSubgroup_of_isNilpotent {ε : ℝ} (hε : 0 < ε) :
    ∃ metric : SmoothRiemannianMetric I (MulAction.orbitRel.Quotient Γ G),
      metric.AlmostFlatBound ε := by
  let _ := tangent_isNilpotent_of_isNilpotent (I := I) (G := G)
  exact exists_almostFlatBound_affineSubgroup Γ hε

/-- A manifold with the supplied nilpotent affine presentation admits
arbitrarily almost-flat metrics pulled back through that same diffeomorphism. -/
theorem exists_almostFlatBound_of_diffeomorph_affineSubgroup_of_isNilpotent
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
    (Φ : M ≃ₘ⟮J, I⟯ MulAction.orbitRel.Quotient Γ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ metric : SmoothRiemannianMetric J M, metric.AlmostFlatBound ε := by
  obtain ⟨metric, hmetric⟩ :=
    exists_almostFlatBound_affineSubgroup_of_isNilpotent (I := I) Γ hε
  exact ⟨Diffeomorph.pullbackMetricCross metric Φ, hmetric.pullback Φ⟩

end LieGroup
