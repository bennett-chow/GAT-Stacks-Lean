/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ProductCurvatureRank
import RicciFlow.VolumeDichotomy.RankOneLocalPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import DifferentialGeometry.Topology.Manifold.ConnectedComponent
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Restriction

/-! # Hamilton rank comparison on a component of a local three-dimensional solution -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Restricting a genuine metric to an open set preserves its curvature rank. -/
theorem nativeMetricCurvatureRank_restrictOpen (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (U : TopologicalSpace.Opens M) (x : U) :
    nativeMetricCurvatureRank (g.restrictOpen U) x = nativeMetricCurvatureRank g x.val := by
  have hh := curvature_rank_localPullMetric g (Subtype.val : U → M)
    (isLocalDiffeomorph_subtype_val _) hdim hdim x
  rw [localPullMetric_subtype_val] at hh
  exact hh

/-- No connectedness is required of the initial chart domain. Its actual
open component carries the restricted solution and hence Hamilton's comparisons
at two distinct times and between two points of the later slice. -/
theorem factorSolution_rank_comparison_on_component
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) (x : M) {s t : ℝ} (hst : s < t)
    (hreg : Icc s t ⊆ D.regular)
    (hcone : ∀ r ∈ Icc s t, ∀ z : M, metricAlgebraicCurvatureTensorAt (S.family.metric r) z ∈
      algebraicCurvatureOperatorNonnegativeCone) :
    ∀ y ∈ connectedComponent x,
      nativeMetricCurvatureRank (S.family.metric s) x ≤
        nativeMetricCurvatureRank (S.family.metric t) y ∧
      nativeMetricCurvatureRank (S.family.metric t) x =
        nativeMetricCurvatureRank (S.family.metric t) y := by
  let U := connectedComponentOpen (I := I) x
  let : SigmaCompactSpace U := (isClosed_connectedComponent (x := x)).sigmaCompactSpace
  let : ConnectedSpace U := connectedComponentOpen_connectedSpace (I := I) x
  let T := solutionOnRestrictOpen (I := I) S U
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) U := by simpa using (inferInstance : IsManifold I ∞ U)
  have hT : IsSolutionOn T := isSolutionOn_restrictOpen S hS U
  have hc (r : ℝ) (hr : r ∈ Icc s t) (z : U) :
      metricAlgebraicCurvatureTensorAt (T.family.metric r) z ∈
        algebraicCurvatureOperatorNonnegativeCone :=
    (metricAlgebraicCurvatureTensorAt_restrictOpen_mem_curvatureOperatorNonnegativeCone_iff
      (S.family.metric r) U z).mpr (hcone r hr z)
  have h₁ := curvatureOperatorImageAt_finrank_le_at_later_time T hT hdim hst hreg hc
  have h₂ := curvatureOperatorImageAt_finrank_eq_at_later_time T hT hdim hst hreg hc
  intro y hy
  let x' : U := ⟨x,mem_connectedComponent⟩
  let y' : U := ⟨y,hy⟩
  have h₃ : nativeMetricCurvatureRank ((S.family.metric s).restrictOpen U) x' ≤
      nativeMetricCurvatureRank ((S.family.metric t).restrictOpen U) y' := h₁ x' y'
  have h₄ : nativeMetricCurvatureRank ((S.family.metric t).restrictOpen U) x' =
      nativeMetricCurvatureRank ((S.family.metric t).restrictOpen U) y' := h₂ x' y'
  simpa only [nativeMetricCurvatureRank_restrictOpen _ hdim] using And.intro h₃ h₄

end RicciFlow.VolumeDichotomy
