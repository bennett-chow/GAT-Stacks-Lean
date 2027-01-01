/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGaussian

/-! # Independence of the local axial orientation -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem axial_cov_neg (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M) :
    metricCov g (fun y => (-n) y) x = -metricCov g (fun y => n y) x := by
  have h : metricCov g ((-1 : ℝ) • (fun y => n y)) x =
      (-1 : ℝ) • metricCov g (fun y => n y) x :=
    (metricCov g).isCovariantDerivativeOnUniv.smul_const (-1 : ℝ)
      (σ := fun y => n y) n.mdifferentiableAt
  have hn : (fun y => (-n) y) = (-1 : ℝ) • (fun y => n y) := by
    funext y
    change -(n y) = (-1 : ℝ) • n y
    simp only [neg_one_smul]
  rw [hn]
  simpa only [neg_one_smul] using h

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- H changes sign when the local eigenvector orientation is reversed. -/
theorem axialDivergence_neg (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M) :
    axialDivergence g (-n) x = -axialDivergence g n x := by
  change LinearMap.trace ℝ (TangentSpace I x)
    (metricCov g (fun y => (-n) y) x).toLinearMap = _
  rw [axial_cov_neg]
  simp [axialDivergence, divergence]

omit [SigmaCompactSpace M] in
/-- The acceleration q=∇_n n is independent of the axial orientation. -/
theorem axial_acceleration_neg (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M) :
    projectedEvolutionFieldDerivative g (-n) (-n) x =
      projectedEvolutionFieldDerivative g n n x := by
  change metricCov g (fun y => (-n) y) x (-n x) =
    metricCov g (fun y => n y) x (n x)
  rw [axial_cov_neg]
  simp

omit [SigmaCompactSpace M] in
/-- The entire vector field used in Gaussian testing descends to the
unoriented axial line. -/
theorem axialYanoFlux_neg (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) :
    axialYanoFlux g (-n) = axialYanoFlux g n := by
  ext x
  change projectedEvolutionFieldDerivative g (-n) (-n) x -
    axialDivergence g (-n) x • (-n x) = _
  rw [axial_acceleration_neg, axialDivergence_neg]
  simp [axialYanoFlux, smoothSmul]

end RicciFlow.VolumeDichotomy
