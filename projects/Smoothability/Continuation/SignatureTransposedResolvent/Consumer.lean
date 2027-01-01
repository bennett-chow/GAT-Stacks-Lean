import Continuation.SignatureTransposedResolvent.All

/-! Vanishing of the native rough resolvent annihilates all original smooth scalar tests. -/
noncomputable section
open Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff RealInnerProductSpace

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (f : TensorL2 0 2 g)
    (hf : tensorResolventL2 g 0 2 f = 0) (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) :
    ⟪f, SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g 2 (tensor0SFieldSmulByFun ∞ ψ hψ B))⟫ =
      0 := by
  rw [← tensorResolventL2_inner_scalar_test g f ψ hψ B, hf, inner_zero_left]
