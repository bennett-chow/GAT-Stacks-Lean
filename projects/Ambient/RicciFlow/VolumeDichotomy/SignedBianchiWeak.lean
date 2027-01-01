/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiBlocks
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.WeightedDivergence

/-! # Compact testing of the actual centered lower block

This transfers the derivative in div C0 to the test covector and compact
weight, without any bound on a derivative of C0. The weight can include the
Gaussian factor; its further radial cancellation is a separate geometric step.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Integral.Measure MeasureTheory
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Elliptic
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]

/-- Genuine compact weak identity for the actual centered lower curvature
block. Only compact support of the test weight is needed; C0 need not have
compact support. In particular the right side contains no derivative of C0. -/
theorem bianchi_centered_lower_compact_testing
    (g : SmoothRiemannianMetric I M)
    (ν n X : SmoothTangentField (I := I) (M := M)) (w b χ : C^∞⟮I, M; ℝ⟯)
    (hχ : HasCompactSupport (χ : M → ℝ)) :
    let T := partialEval0SField (metricTensorField g) X
    let C := bianchiCenteredLowerTensor g ν n w b
    let dχT := fun x => (covGradBundleEquiv (I := I) (M := M) 0 1 x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => T y) x)))
      (unitZeroSec (I := I) x)
    (∫ x, χ x * inner0S g x 1 (covDiv0SField g C x) (T x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -(∫ x, χ x * inner0S g x 2 (metricNabla0S g T x) (C x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      (∫ x, inner0S g x 2 (dχT x) (C x) ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
  exact integral_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport
      g 1 χ hχ (partialEval0SField (metricTensorField g) X)
      (bianchiCenteredLowerTensor g ν n w b)

end RicciFlow.VolumeDichotomy
