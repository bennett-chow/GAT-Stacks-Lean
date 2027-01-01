/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.RicciFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity

/-! # Genuine native Ricci-flow charts as pinned geometric solutions

This bridge uses actual local smooth extensions and the actual Ricci equation.
It adds no completeness, curvature bound or global-flow assumption.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The genuine solution whose metric is the native chart metric on a closed
slab. All further geometric fields are the canonical metric-derived fields. -/
def nativeWorldlineClosedSolution (g : ℝ → SmoothRiemannianMetric I M)
    (a b : ℝ) (hab : a ≤ b) : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab) :=
  { base := { metric := g } }

/-- Actual native Ricci-flow smoothness and evolution supply every regularity
field of the pinned `IsSolutionOn` contract. -/
theorem nativeWorldlineClosedSolution_isSolutionOn
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ T) :
    IsSolutionOn (nativeWorldlineClosedSolution g a b hab.le) := by
  apply isSolutionOn_of_joint_metric (RealTimeInterval.closed a b hab.le)
    (uniqueDiffOn_Icc hab) g
    ((hg.locallySmooth a (hsub (left_mem_Icc.mpr hab.le))
      b (hsub (right_mem_Icc.mpr hab.le)) hab.le).contMDiffOn)
  intro t ht x v w
  exact (hg.equation t (hsub ((RealTimeInterval.closed a b hab.le).regular_subset ht))
    x v w).mono hsub

end RicciFlow.VolumeDichotomy
