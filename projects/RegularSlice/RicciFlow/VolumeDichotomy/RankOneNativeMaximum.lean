/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineNativeSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureRank
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureKernel

/-! # Genuine local Hamilton rank and parallel-kernel conclusions

These are applications of the proved pinned three-dimensional tensor maximum
principle to actual native Ricci-flow charts. No completeness or global
curvature bound is assumed, and no new literature statement is introduced.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- The rank of the actual curvature operator, as the dimension of its image. -/
def nativeMetricCurvatureRank (g : SmoothRiemannianMetric I M) (x : M) : ℕ :=
  Module.finrank ℝ (curvatureOperatorImageAt g x (metricAlgebraicCurvatureTensorAt g x))

/-- Actual native local Ricci flow spreads curvature rank forward in time. -/
theorem nativeWorldline_curvature_rank_le
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hdim : Module.finrank ℝ E = 3)
    {a b s t : ℝ} (hab : a < b) (houter : Icc a b ⊆ T)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s < t)
    (hcone : ∀ r ∈ Icc s t, ∀ x,
      metricAlgebraicCurvatureTensorAt (g r) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ x y, nativeMetricCurvatureRank (g s) x ≤ nativeMetricCurvatureRank (g t) y := by
  let S := nativeWorldlineClosedSolution g a b hab.le
  have hS := nativeWorldlineClosedSolution_isSolutionOn hg hab houter
  have hreg : Icc s t ⊆ (RealTimeInterval.closed a b hab.le).regular := by
    intro r hr
    exact ⟨hs.1.trans_le hr.1,hr.2.trans_lt ht.2⟩
  exact curvatureOperatorImageAt_finrank_le_at_later_time S hS hdim hst hreg hcone

/-- Rank is spatially constant at each strictly later time in a genuine native
chart, even when that chart metric is incomplete. -/
theorem nativeWorldline_curvature_rank_eq
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hdim : Module.finrank ℝ E = 3)
    {a b s t : ℝ} (hab : a < b) (houter : Icc a b ⊆ T)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s < t)
    (hcone : ∀ r ∈ Icc s t, ∀ x,
      metricAlgebraicCurvatureTensorAt (g r) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ x y, nativeMetricCurvatureRank (g t) x = nativeMetricCurvatureRank (g t) y := by
  let S := nativeWorldlineClosedSolution g a b hab.le
  have hS := nativeWorldlineClosedSolution_isSolutionOn hg hab houter
  have hreg : Icc s t ⊆ (RealTimeInterval.closed a b hab.le).regular := by
    intro r hr
    exact ⟨hs.1.trans_le hr.1,hr.2.trans_lt ht.2⟩
  exact curvatureOperatorImageAt_finrank_eq_at_later_time S hS hdim hst hreg hcone

/-- The actual curvature-operator kernel is parallel at a strictly later time
in a genuine native local flow. -/
theorem nativeWorldline_curvature_kernel_parallel
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hdim : Module.finrank ℝ E = 3)
    {a b s t : ℝ} (hab : a < b) (houter : Icc a b ⊆ T)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s < t)
    (hcone : ∀ r ∈ Icc s t, ∀ x,
      metricAlgebraicCurvatureTensorAt (g r) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    IsParallelContinuousAlternatingSubmoduleFamily (g t)
      (fun x => curvatureOperatorKernelAt (g t) x (metricAlgebraicCurvatureTensorAt (g t) x)) := by
  let S := nativeWorldlineClosedSolution g a b hab.le
  have hS := nativeWorldlineClosedSolution_isSolutionOn hg hab houter
  have hreg : Icc s t ⊆ (RealTimeInterval.closed a b hab.le).regular := by
    intro r hr
    exact ⟨hs.1.trans_le hr.1,hr.2.trans_lt ht.2⟩
  exact curvatureOperatorKernelAt_parallel_at_later_time S hS hdim hst hreg hcone

end RicciFlow.VolumeDichotomy
