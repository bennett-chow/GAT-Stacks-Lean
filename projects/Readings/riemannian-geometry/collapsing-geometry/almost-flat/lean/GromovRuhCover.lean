/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.GromovRuhAllDimensions
import RicciFlow.Geometry.LieGroup.InfranilCover

/-! # The dimensionally bounded normal nilmanifold cover

The original almost-flat curvature-diameter hypothesis constructs the actual
infranil presentation and its normal translation cover. The constants are
chosen before the manifold and metric, in every dimension. The source group,
translation subgroup, finite deck action and covering map are all the actual
ones produced by that same presentation.
-/

noncomputable section
open Manifold LieGroup SemidirectProduct MulAction
open scoped Manifold ContDiff
namespace DifferentialGeometry.SmoothRiemannianMetric
universe v u

section PresentationInstances
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [Group N] [LieGroup I ∞ N]
  [T2Space N] [LocallyCompactSpace N] [SimplyConnectedSpace N] [Group.IsNilpotent N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [CompactSpace M]
  (P : InfranilPresentation I N J M)

private local instance : ContinuousConstSMul P.affineGroup N :=
  ContMDiffConstSMul.continuousConstSMul (I := I) ∞
private local instance : ContinuousConstSMul (translationKernel P.affineGroup) N :=
  ⟨fun a => continuous_const_smul (a : P.affineGroup)⟩
private local instance : ContMDiffConstSMul I ∞ (translationKernel P.affineGroup) N :=
  ⟨fun a => contMDiff_const_smul (I := I) (n := ∞) (a : P.affineGroup)⟩
private local instance : ContMDiffConstSMul I ∞ (translationSubgroup P.affineGroup) N :=
  ⟨fun a => contMDiff_mul_left (I := I) (n := ∞) (a := (a : N))⟩
private local instance : ContinuousConstSMul (translationSubgroup P.affineGroup) N :=
  ContMDiffConstSMul.continuousConstSMul (I := I) ∞

/-- Gromov--Ruh's bounded normal-cover conclusion in every dimension.
Only the actual closed connected almost-flat manifold is supplied. The
constructed connected compact nilmanifold has a smooth finite normal cover
map of degree at most the dimensional bound, with its exact holonomy degree
and original presentation retained. -/
theorem exists_gromovRuh_normalCover_constants (n : ℕ) :
    ∃ ε > 0, ∃ w : ℕ, 1 ≤ w ∧
      ∀ (H : Type v) [TopologicalSpace H]
        (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [I.Boundaryless]
        (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (g : SmoothRiemannianMetric I M), g.AlmostFlatBound ε →
        ∃ N : SimplyConnectedNilpotentGroup.{0},
          Module.finrank ℝ N.Model = n ∧
            ∃ P : InfranilPresentation N.model N.Group I M,
              (translationKernel P.affineGroup).index ≤ w ∧
              let : MulAction (P.affineGroup ⧸ translationKernel P.affineGroup)
                  (orbitRel.Quotient (translationSubgroup P.affineGroup) N.Group) :=
                (translationQuotientDiffeomorph N.model P.affineGroup).symm.toEquiv.mulAction
                  (P.affineGroup ⧸ translationKernel P.affineGroup)
              DiscreteTopology (translationSubgroup P.affineGroup) ∧
                ConnectedSpace (orbitRel.Quotient (translationSubgroup P.affineGroup) N.Group) ∧
                CompactSpace (orbitRel.Quotient (translationSubgroup P.affineGroup) N.Group) ∧
                IsManifold N.model ∞
                  (orbitRel.Quotient (translationSubgroup P.affineGroup) N.Group) ∧
                Finite (P.affineGroup ⧸ translationKernel P.affineGroup) ∧
                Nat.card (P.affineGroup ⧸ translationKernel P.affineGroup) = P.holonomyOrder ∧
                Nat.card (P.affineGroup ⧸ translationKernel P.affineGroup) ≤ w ∧
                ContMDiffConstSMul N.model ∞
                  (P.affineGroup ⧸ translationKernel P.affineGroup)
                  (orbitRel.Quotient (translationSubgroup P.affineGroup) N.Group) ∧
                ∃ π : orbitRel.Quotient (translationSubgroup P.affineGroup) N.Group → M,
                  IsLocalDiffeomorph N.model I ∞ π ∧
                  IsQuotientCoveringMap π (P.affineGroup ⧸ translationKernel P.affineGroup) ∧
                  (∀ y, Finite (π ⁻¹' {y}) ∧ Nat.card (π ⁻¹' {y}) = P.holonomyOrder ∧
                    Nat.card (π ⁻¹' {y}) ≤ w) ∧
                  ∀ x, π (Quotient.mk (orbitRel (translationSubgroup P.affineGroup) N.Group) x) =
                    P.diffeomorph (Quotient.mk (orbitRel P.affineGroup N.Group) x) := by
  obtain ⟨ε, hε, w, hw, hclassify⟩ := exists_gromovRuh_constants_all_dimensions n
  refine ⟨ε, hε, w, hw, ?_⟩
  intro H instH I instIB M instM instChart instMan instT2 instComp instConn g hflat
  obtain ⟨N, hdim, P, hindex⟩ := hclassify H I M g hflat
  exact ⟨N, hdim, P, hindex, P.exists_bounded_normal_nilmanifold_cover hindex⟩

end PresentationInstances
end DifferentialGeometry.SmoothRiemannianMetric
