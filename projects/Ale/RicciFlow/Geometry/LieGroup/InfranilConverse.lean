/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InfranilPresentation
import RicciFlow.Geometry.LieGroup.NilpotentAffineSubgroup

/-! # Almost-flat metrics from one fixed infranil presentation

The chosen presentation supplies every positive tolerance. Its finite
holonomy gives finite translation index, and its given diffeomorphism
transfers the metrics from the same actual affine quotient.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry SemidirectProduct
open scoped Manifold ContDiff
namespace LieGroup.InfranilPresentation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [Group N] [LieGroup I ∞ N]
  [T2Space N] [LocallyCompactSpace N] [SimplyConnectedSpace N] [Group.IsNilpotent N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  [T2Space M] [CompactSpace M]

/-- One actual infranil presentation gives an almost-flat metric for every
positive tolerance on the specified original smooth manifold. -/
theorem exists_almostFlat_metrics (P : InfranilPresentation I N J M) :
    ∀ ε : ℝ, 0 < ε → ∃ g : SmoothRiemannianMetric J M, g.AlmostFlatBound ε := by
  let _ : ContinuousConstSMul P.affineGroup N :=
    ContMDiffConstSMul.continuousConstSMul (I := I) ∞
  let _ : (translationKernel P.affineGroup).FiniteIndex :=
    Subgroup.finiteIndex_ker (rightHom.comp P.affineGroup.subtype)
  let _ : CompactSpace (MulAction.orbitRel.Quotient P.affineGroup N) :=
    P.diffeomorph.toHomeomorph.symm.compactSpace
  intro ε hε
  exact exists_almostFlatBound_of_diffeomorph_affineSubgroup_of_isNilpotent
    P.affineGroup P.diffeomorph.symm hε

end LieGroup.InfranilPresentation
