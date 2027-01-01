import Continuation.SignatureMetricJets.Leibniz
import Continuation.SignatureOriginalCurvature.MetricSymmetries

/-! Original metric curvature pair symmetry and the symmetric radial curvature contraction. -/
noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

theorem riemannOp_inner_pair_symm
    (g : SmoothRiemannianMetric I M) (x : M) (v w Z W : TangentSpace I x) :
    g.inner x (riemannOp (LeviCivita g) x v w Z) W =
      g.inner x (riemannOp (LeviCivita g) x Z W v) w := by
  simpa only [metricRm04At_inner] using metricRm04At_swap_pairs g x v w Z W

theorem riemannOp_diag_symm
    (g : SmoothRiemannianMetric I M) (x : M) (v X Y : TangentSpace I x) :
    g.inner x (riemannOp (LeviCivita g) x X v v) Y =
      g.inner x X (riemannOp (LeviCivita g) x Y v v) := by
  have hpair := riemannOp_inner_pair_symm g x X v v Y
  have hfirst := metricRm04At_antisymm_first g x v Y X v
  have hlast := metricRm04At_antisymm_last g x Y v X v
  simp only [metricRm04At_inner] at hfirst hlast
  have hsymm := g.symm x (riemannOp (LeviCivita g) x Y v v) X
  linarith

end DifferentialGeometry.Geometry.Curvature
