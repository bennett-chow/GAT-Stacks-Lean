/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.LocalBallClosure
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularTensorVariational

/-! The actual defining annular tests vanish on the inner closed ball. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Integral.L2 Analysis.Parabolic.TensorSpectral Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

/-- The defining actual smooth annular tests vanish on the full inner closed
ball, a consequence of metric geometry and continuity. -/
theorem annular_tensor_test_zero_inner_closed_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {S : SmoothCcTensorH1 g 0 0} (hS : S ∈ annularTensorTests g o) :
    EqOn (TensorRSField.scalar0 S.toCcTensor.toSection) (fun _ => 0)
      (riemannianClosedBallOf g o 1) := by
  exact hS.2.of_subset_closure
    (TensorRSField.scalar0_smooth S.toCcTensor.toSection).continuous.continuousOn
    continuousOn_const (by
      intro x hx
      change riemannianEDistOf g o x ≤ ENNReal.ofReal 1
      exact (show riemannianEDistOf g o x < ENNReal.ofReal 1 from hx).le)
    (riemannianClosedBallOf_subset_closure_of_compact g o
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
      (hg.closedEBall_isCompact o 2))
end DifferentialGeometry
